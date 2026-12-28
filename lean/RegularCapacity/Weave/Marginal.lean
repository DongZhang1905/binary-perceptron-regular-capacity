import RegularCapacity.Weave.Realization
import RegularCapacity.Mesh.Mixing
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Marginals under a uniform finite seed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns
open Pulse (Batch Trial Test)
open ScalarClock
open Slide (avg)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} {P : Path} {a ε s t : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem unit_interval (n : ℕ) : Slide.fraction n ∈ Icc (0:ℝ) 1 :=
  ⟨(Slide.fraction_pos n).le, (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)⟩

theorem average_step (hn : 0 < n) (x : Fin (n+1) → ℝ) :
    avg x = Mesh.blend (Slide.fraction n) (avg (fun i : Fin n => x i.succ)) (x 0) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [avg,Fin.sum_univ_succ,avg,Mesh.blend,Slide.fraction,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

def mix : ∀ {n : ℕ}, 0 < n → (Fin n → Law) → Law
  | 0, h, _ => False.elim (by omega)
  | 1, _, X => X 0
  | n+2, _, X => (mix (Nat.succ_pos n) (fun i => X i.succ)).mix (X 0) (unit_interval (n+1))

theorem mix_eval (hn : 0 < n) (X : Fin n → Law) (hφ : Continuous φ) :
    (mix hn X).eval φ = avg (fun i => (X i).eval φ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [mix,avg]
    | succ n =>
      rw [mix,Law.mix_eval _ _ _ hφ,ih,average_step (Nat.succ_pos n)]
      rfl

theorem bounded (T : Trial μ) (t : ℝ) : ∀ᵐ ω ∂μ, T.state t ω ∈ Icc (-1:ℝ) 1 := by
  let I := RegularCapacity.Positive.natural T.valid
  have ht : ∀ᵐ ω ∂μ, T.X ω ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [T.sign] with ω hw
    rcases hw with h|h
    · rw [h];norm_num
    rw [show T.X ω = 1 from h];norm_num
  have hi := (Lp.memLp (T.X)).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hl := condExp_mono (m := I.sigma t) (integrable_const (-1:ℝ)) hi (ht.mono fun _ h => h.1)
  have hu := condExp_mono (m := I.sigma t) hi (integrable_const (1:ℝ)) (ht.mono fun _ h => h.2)
  rw [condExp_const (I.le t)] at hl hu
  filter_upwards [I.prediction t T.X,hl,hu] with ω hw ha hb
  change (I.past μ).predict t T.X ω ∈ _
  rw [hw]
  exact ⟨ha,hb⟩

def marginal (T : Trial μ) (t : ℝ) : Law where
  μ := μ.map (T.state t)
  probability := ⟨by simp [Measure.map_apply (Lp.stronglyMeasurable _).measurable]⟩
  support := (ae_map_iff (Lp.stronglyMeasurable _).aemeasurable measurableSet_Icc).mpr (bounded T t)

theorem marginal_mp (T : Trial μ) (t : ℝ) :
    MeasurePreserving (⇑(T.state t)) μ (marginal T t).μ :=
  ⟨(Lp.stronglyMeasurable _).measurable,rfl⟩

def population (S : Batch μ) (t : ℝ) :=
  mix S.nonempty (fun i => marginal (S.trial i) t)

theorem population_eval (S : Batch μ) (t : ℝ) (hf : Continuous φ) :
    (population S t).eval φ = S.eval φ t := by
  rw [population,mix_eval _ _ hf]
  apply congrArg avg
  funext i
  exact (Polarization.pull (marginal_mp (S.trial i) t) hf.aestronglyMeasurable).symm

theorem population_moment {S : Batch μ} (hS : S.Standard) (ht : t ∈ Icc (0:ℝ) 1) :
    (population S t).moment = t := by
  rw [Law.moment,population_eval _ _ (show Continuous (fun x : ℝ => x^2) by fun_prop)]
  have he := S.state_mass ht
  simp only [Projection.norm_sq] at he
  exact he.trans (S.unit_iff.mp hS.unit t ht)

end RegularCapacity.Weave
end

/-!
# Weak convergence of all one-time marginals with vanishing one-sided loss
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns
open Pulse (Batch Trial Test)
open ScalarClock
open Slide (avg)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} {P : Path} {a ε s t : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem rescale {C : ℝ} {L : NNReal} (hb : ∀ x y, dist (φ x) (φ y) ≤ C)
    (hl : LipschitzWith L φ) : ∃ D : ℝ, 0 < D ∧ Test (fun x => φ x / D) := by
  let D := |C| + |φ 0| + (L:ℝ) + 1
  have hp : 0 < D := by unfold D; positivity
  refine ⟨D,hp,hl.continuous.div_const _,fun x => ?_,fun x y => ?_⟩
  · have h := hb x 0
    rw [Real.dist_eq] at h
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    unfold D
    linarith only [h,abs_sub_abs_le_abs_sub (φ x) (φ 0),le_abs_self C,L.coe_nonneg]
  have h := hl.dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq] at h
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith [abs_nonneg C,abs_nonneg (φ 0)])
    (abs_nonneg _))

theorem weak {F : ℕ → Law} {M : Law}
    (h : ∀ φ, Test φ → Tendsto (fun n => (F n).eval φ) atTop (𝓝 (M.eval φ))) :
    Tendsto (fun n => (F n).prob) atTop (𝓝 M.prob) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro φ ⟨C,hb⟩ ⟨L,hl⟩
  obtain ⟨D,hD,ht⟩ := rescale hb hl
  have he (N : Law) : N.eval (fun x => φ x / D) * D = N.eval φ := by
    rw [Law.eval,Law.eval,integral_div,div_mul_cancel₀ _ hD.ne']
  have hu := (h _ ht).mul_const D
  simp only [he] at hu
  exact hu

theorem sequence (hp : Full P) :
    ∃ F : ℕ → Batch Canonical.law, (∀ j, (F j).Standard) ∧
      Tendsto (fun j => √(Warp.error P.h (F j).speed)) atTop (𝓝 0) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        Tendsto (fun j => (population (F j) t).prob) atTop (𝓝 (P.state t).prob) := by
  choose F hF he ht using fun n => approximation hp (Slide.fraction_pos n)
  have hf : Tendsto Slide.fraction atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨F,hF,?_,fun t hm => weak (fun φ hφ => ?_)⟩
  · have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
      (fun _ => Warp.error_nonneg _ _) he
    simpa only [Real.sqrt_zero] using hh.sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => dist_nonneg) (fun n => ?_)
  rw [Real.dist_eq,population_eval _ _ hφ.cont]
  exact ht n φ hφ t hm

end RegularCapacity.Weave
end
