import Mathlib.Analysis.Calculus.MeanValue
import RegularCapacity.Vendor.SLT.EfronStein
import RegularCapacity.Poincare.Slice

/-!
# Gaussian Poincaré bound for one coordinate of an array
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tensor

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open scoped Real
variable {n : ℕ} {L : ℝ}

abbrev gaussian (ι : Type*) [Fintype ι] := Measure.pi fun _ : ι => normal

theorem one {u d : ℝ → ℝ} (hv : MemLp u 2 normal)
    (hd : ∀ t, HasDerivAt u (d t) t) (hb : ∀ t, ‖d t‖ ≤ L) :
    variance u normal ≤ ∫ t, d t ^ 2 ∂normal := by
  have he : deriv u = d := funext fun t => (hd t).deriv
  have hm : Measurable d := he ▸ measurable_deriv u
  have hi : MemLp d 2 normal :=
    MemLp.of_bound hm.aestronglyMeasurable L (Eventually.of_forall hb)
  have hk : LipschitzWith L.toNNReal u := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt)
    intro t
    rw [he]
    exact NNReal.coe_le_coe.mp ((hb t).trans (Real.le_coe_toNNReal L))
  have hac : ∀ x y, AbsolutelyContinuousOnInterval u x y :=
    fun _ _ => hk.lipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [zero_add,one_mul,one_pow,Smoothing.energy,he] using
    Poincare.slice (a := 0) (b := 1) hac (by simpa using hv) (by simpa [he] using hi)

abbrev Space (n : ℕ) := Fin n → ℝ

theorem cond_int (i : Fin n) {g : Space n → ℝ} (hg : Measurable g) {C : ℝ}
    (h : ∀ x, ‖g x‖ ≤ C) :
    Integrable (condExpExceptCoord (μs := fun _ => normal) i g) (gaussian (Fin n)) := by
  refine Integrable.of_bound (condExpExceptCoord_stronglyMeasurable i g
    hg.stronglyMeasurable).aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
  unfold condExpExceptCoord
  exact (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun y => h _)).trans
    (by simp)

theorem coord {u d : Space n → ℝ} (i : Fin n) (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ 1)
    (hd : Measurable d) (hk : ∀ x, ‖d x‖ ≤ L)
    (hh : ∀ x, HasDerivAt (fun t => u (Function.update x i t)) (d x) (x i)) :
    (∫ x, (u x - condExpExceptCoord (μs := fun _ => normal) i u x)^2 ∂gaussian (Fin n)) ≤
    ∫ x, d x ^ 2 ∂gaussian (Fin n) := by
  let μ := gaussian (Fin n)
  have hv : MemLp u 2 μ := MemLp.of_bound hu.aestronglyMeasurable 1 (.of_forall hb)
  have hv' := (hv.sub (memLp_condExpExceptCoord i u hv)).integrable_sq
  have hd' : MemLp d 2 μ := MemLp.of_bound hd.aestronglyMeasurable L (.of_forall hk)
  rw [expectation_sq_diff_eq_expectation_condVar u i (hv.integrable one_le_two) hv',
    ← condExpExceptCoord_expectation i (fun x => d x ^ 2) hd'.integrable_sq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (cond_int i (hd.pow_const 2) (C := L^2) (fun x => ?_)) ?_
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk _) _
  apply Eventually.of_forall
  intro x
  let g := fun t => u (Function.update x i t)
  have hg : MemLp g 2 normal := MemLp.of_bound
    (hu.comp (measurable_update x (a := i))).aestronglyMeasurable 1 (.of_forall fun _ => hb _)
  have he (t : ℝ) : HasDerivAt g (d (Function.update x i t)) t := by
    simpa only [g,Function.update_self,Function.update_idem] using hh (Function.update x i t)
  have ht := one hg he (fun _ => hk _)
  rw [variance_eq_integral hg.aemeasurable] at ht
  exact ht

end RegularCapacity.Tensor
end

/-!
# Gaussian Poincaré inequality in any finite number of coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tensor

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open scoped Real
variable {n : ℕ} {L : ℝ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def relabel (e : Fin n ≃ ι) (x : Space n) (i : ι) := x (e.symm i)

omit [DecidableEq ι] in
theorem push (e : Fin n ≃ ι) :
    MeasurePreserving (relabel e) (gaussian (Fin n)) (gaussian ι) := by
  have he : relabel e = ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) := by
    ext x i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [relabel,Equiv.symm_apply_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ => normal) e

omit [Fintype ι] in
theorem change_one (e : Fin n ≃ ι) (x : Space n) (i : Fin n) (t : ℝ) :
    relabel e (Function.update x i t) = relabel e x + (t - x i) • Pi.single (e i) 1 := by
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  by_cases h : k = i
  · subst k
    simp [relabel]
  · simp [relabel,Function.update_of_ne h,Pi.single_eq_of_ne (e.injective.ne h)]

theorem poincare {u : (ι → ℝ) → ℝ} {d : ι → (ι → ℝ) → ℝ}
    (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ 1)
    (hd : ∀ i, Measurable (d i)) (hk : ∀ i x, ‖d i x‖ ≤ L)
    (hh : ∀ x i, HasDerivAt (fun t : ℝ => u (x + t • Pi.single i 1)) (d i x) 0) :
    variance u (gaussian ι) ≤ ∑ i, ∫ x, d i x ^ 2 ∂gaussian ι := by
  let e := (Fintype.equivFin ι).symm
  have he := push e
  have hm := hu.comp he.measurable
  have hv : MemLp (u ∘ relabel e) 2 (gaussian (Fin (Fintype.card ι))) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ => hb _)
  have hvar : variance (u ∘ relabel e) (gaussian _) = variance u (gaussian ι) :=
    ((he.hasLaw.identDistrib (MeasurePreserving.id _).hasLaw).comp hu).variance_eq
  rw [← hvar,← Equiv.sum_comp e (fun i => ∫ x, d i x ^ 2 ∂gaussian ι)]
  refine (efronStein _ hv).trans (Finset.sum_le_sum fun i _ => ?_)
  have hh' (x : Space (Fintype.card ι)) :
      HasDerivAt (fun t => (u ∘ relabel e) (Function.update x i t))
        (d (e i) (relabel e x)) (x i) := by
    have h := hh (relabel e x) (e i)
    rw [← sub_self (x i)] at h
    simpa only [Function.comp_def,change_one,mul_one] using
      h.comp (h := fun t : ℝ => t - x i) (x i) ((hasDerivAt_id' _).sub_const (x i))
  refine (coord i hm (fun _ => hb _) ((hd (e i)).comp he.measurable)
    (fun _ => hk _ _) hh').trans ?_
  exact (he.hasLaw.integral_comp ((hd (e i)).pow_const 2).aestronglyMeasurable).le

end RegularCapacity.Tensor
end
