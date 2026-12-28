import RegularCapacity.Panel.Fit
import RegularCapacity.Connector.Joint

/-!
# Every full column path is uniformly continuous in bounded Lipschitz tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Panel

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
open Sampling (Uniform tick)
variable {k i j : ℕ} {δ ε s t : ℝ}
variable (hd : Uniform δ k) {u v : ℝ → ℝ}
variable (he : 0 < ε)

open Pulse (Trial Batch)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open Columns
open scoped InnerProductSpace
variable {P : Path} {M N : Law} {φ X Y G : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem mem {X : Ω → ℝ} (hx : MeasurePreserving X μ M.μ) : MemLp X 2 μ := by
  apply (memLp_two_iff_integrable_sq hx.measurable.aestronglyMeasurable).mpr
  exact (hx.integrable_comp (measurable_id.pow_const 2).aestronglyMeasurable).mpr M.sq_integrable

omit [IsProbabilityMeasure μ] in
theorem norm {X : Lp ℝ 2 μ} (hx : MeasurePreserving (⇑X) μ M.μ) : ‖X‖^2 = M.moment := by
  rw [Projection.norm_sq]
  exact Polarization.pull hx (g := fun x => x^2) (measurable_id.pow_const 2).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem observation {X : Lp ℝ 2 μ} {f : Ω → ℝ} (hf : MeasurePreserving f μ M.μ)
    (hx : ⇑X =ᵐ[μ] f) (hc : Continuous φ) : Pulse.observe φ X = M.eval φ :=
  (integral_congr_ae (hx.fun_comp φ)).trans (Polarization.pull hf hc.aestronglyMeasurable)

theorem law_bound {X Y G : Ω → ℝ} (h : Connector.Joint μ X G Y M N) (ht : Pulse.Test φ) :
    |M.eval φ - N.eval φ| ≤ √(N.moment - M.moment) := by
  have hx := mem h.left
  have hy := mem h.output
  let U := hx.toLp X
  let V := hy.toLp Y
  have he : (∫ ω, X ω * Y ω ∂μ) = ∫ ω, X ω ^ 2 ∂μ := by
    have hm : Measurable[Connector.info X] X := Measurable.of_comap_le le_rfl
    have ha := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
      (hx.integrable_mul hy) (hy.integrable (by norm_num))
    have hb : μ[X * Y | Connector.info X] =ᵐ[μ] X * X :=
      ha.trans (EventuallyEq.rfl.mul h.condition)
    have hc := (integral_condExp h.left.measurable.comap_le (f := X * Y) (μ := μ)).symm.trans
      (integral_congr_ae hb)
    simpa only [sq,Pi.mul_apply] using hc
  have hU : ‖U‖^2 = M.moment := by
    erw [Projection.norm_sq,integral_congr_ae (hx.coeFn_toLp.fun_comp (· ^ 2))]
    exact Polarization.pull h.left (g := fun x => x^2)
      (measurable_id.pow_const 2).aestronglyMeasurable
  have hV : ‖V‖^2 = N.moment := by
    erw [Projection.norm_sq,integral_congr_ae (hy.coeFn_toLp.fun_comp (· ^ 2))]
    exact Polarization.pull h.output (g := fun x => x^2)
      (measurable_id.pow_const 2).aestronglyMeasurable
  have hi : ⟪U,V⟫_ℝ = ‖U‖^2 := by
    rw [Response.pairing hx.coeFn_toLp hy.coeFn_toLp,he,Projection.norm_sq]
    exact integral_congr_ae (hx.coeFn_toLp.symm.fun_comp (· ^ 2))
  rw [← observation h.left hx.coeFn_toLp ht.cont,← observation h.output hy.coeFn_toLp ht.cont]
  refine (ht.estimate U V).trans (Real.le_sqrt_of_sq_le ?_)
  rw [norm_sub_sq_real,hi,hU,hV]
  linarith

theorem close (hp : Full P) (hφ : Pulse.Test φ)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |(P.state s).eval φ - (P.state t).eval φ| ≤ √|s-t| := by
  have hh (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x < y) :
      |(P.state x).eval φ - (P.state y).eval φ| ≤ √(y-x) := by
    obtain ⟨_,hρ,hj,_⟩ := Connector.exists_joint hp hx.1 h hy.2
    have he := law_bound hj hφ
    rwa [hp.moment hx,hp.moment hy] at he
  rcases lt_trichotomy s t with h|h|h
  · rw [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact hh _ _ hs ht h
  · simp [h]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le)]
  exact hh _ _ ht hs h

end RegularCapacity.Panel
end

/-!
# Grid laws and a cellwise lower bound on the observable first moment
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Panel

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
open Sampling (Uniform tick)
variable {k i j : ℕ} {δ ε s t : ℝ}
variable (hd : Uniform δ k) {u v : ℝ → ℝ}
variable (he : 0 < ε)

open Pulse (Trial Batch)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open Columns
open scoped InnerProductSpace
variable {P : Path} {M N : Law} {φ X Y G : ℝ → ℝ}
variable {T : Trial μ}

def target (P : Path) : Space :=
  ((memLp_two_iff_integrable_sq P.measurable_h.aestronglyMeasurable).mpr
    (P.integrable_sq 0 1)).toLp _

theorem target_ae (P : Path) : ⇑(target P) =ᵐ[timeMeasure] P.h :=
  MemLp.coeFn_toLp _

structure Tracks (δ : ℝ) (k : ℕ) (P : Path) (T : Trial μ) : Prop where
  law : ∀ i ≤ k, MeasurePreserving (⇑(T.state (edge δ i))) μ (P.state (edge δ i)).μ
  score : ∀ i : Fin k, energy δ (target P) i ≤ energy δ T.speed i

theorem Tracks.state (h : Tracks δ k P T) (hp : Full P) (hu : Uniform δ k)
    (hi : i ≤ k) : T.clock.time (edge δ i) = edge δ i := by
  have ht : edge δ i ∈ Icc (0:ℝ) 1 := hu.range hi
  rw [← T.energy ht,norm (h.law i hi),hp.moment ht]

theorem short (hd : Uniform δ k) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ i : ℕ, i ≤ k ∧ |t - edge δ i| ≤ δ := by
  rcases ht.1.eq_or_lt with h|h
  · exact ⟨0,Nat.zero_le _,by rw [← h,initial,sub_self,abs_zero];exact hd.1.le⟩
  obtain ⟨l,hl⟩ := piece hd ⟨h,ht.2⟩
  refine ⟨l,l.isLt.le,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl.1.le)]
  exact (sub_le_sub hl.2 (le_refl (edge δ l))).trans_eq (length hd _)

def accurate (P : Path) (T : Trial μ) (e : ℝ) : Prop :=
  ∀ φ, Pulse.Test φ → ∀ t ∈ Icc (0:ℝ) 1,
    |Pulse.observe φ (T.state t) - (P.state t).eval φ| ≤ e

theorem approximate (h : Tracks δ k P T) (hp : Full P)
    (hd : Uniform δ k) (he : 0 < ε) :
    ∃ S : Trial μ, (∀ t ∈ Icc (0:ℝ) 1, |S.clock.time t - t| ≤ δ) ∧
      Warp.error (target P) S.speed ≤ ε ∧ accurate P S (√(2*δ) + √δ) := by
  let S := fitTrial hd he (target P) T
  have hv (i : ℕ) (hi : i ≤ k) := h.state hp hd hi
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := almost hd he (target P) T hv ht
  refine ⟨S,hc,fit_error hd he _ _ h.score,?_⟩
  intro φ hφ t ht
  obtain ⟨i,hi,hei⟩ := short hd ht
  have hr : edge δ i ∈ Icc (0:ℝ) 1 := hd.range hi
  have hl : S.state (edge δ i) = T.state (edge δ i) := fit_state hd he _ _ hi
  have hs : S.clock.time (edge δ i) = edge δ i := by
    rw [← S.energy hr,hl,T.energy hr,hv i hi]
  have hh := abs_sub_le (Pulse.observe φ (S.state t)) (Pulse.observe φ (S.state (edge δ i)))
    ((P.state t).eval φ)
  refine hh.trans (add_le_add ((hφ.estimate _ _).trans (Real.le_sqrt_of_sq_le ?_)) ?_)
  · rw [S.distance ht hr,hs]
    refine (abs_sub_le _ t _).trans ?_
    exact (add_le_add (hc _ ht) hei).trans_eq (two_mul _).symm
  rw [hl,observation (h.law i hi) .rfl hφ.cont]
  refine (close hp hφ hr ht).trans (Real.sqrt_le_sqrt ?_)
  rwa [abs_sub_comm]

end RegularCapacity.Panel
end
