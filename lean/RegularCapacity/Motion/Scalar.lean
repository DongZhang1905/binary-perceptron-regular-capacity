import BrownianMotion.Gaussian.BrownianMotion

/-!
# Continuous scalar coordinates, symmetry, scaling and finite histories
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Motion

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
  {a b t : ℝ}

def X (t : ℝ) : Ω → ℝ := IsPreBrownianReal.mk B H t.toNNReal

theorem process : IsPreBrownianReal H.mk μ :=
  H.isBrownianReal_mk.toIsPreBrownianReal

theorem measurable (t : ℝ) : Measurable (X H t) :=
  H.measurable_mk t.toNNReal

theorem cont (z : Ω) : Continuous (fun t => X H t z) :=
  (H.continuous_mk z).comp continuous_real_toNNReal

theorem inc_law (ha : 0 ≤ a) (hab : a ≤ b) :
    HasLaw (fun z => X H b z - X H a z) (gaussianReal 0 (b-a).toNNReal) μ := by
  have h := (process H).hasLaw_sub b.toNNReal a.toNNReal
  have he : nndist (b.toNNReal:ℝ) (a.toNNReal:ℝ) = (b-a).toNNReal := by
    rw [nndist_dist,Real.coe_toNNReal _ ha,Real.coe_toNNReal _ (ha.trans hab),Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  erw [he] at h
  exact h

theorem symmetric (ha : 0 ≤ a) (hab : a ≤ b) :
    IdentDistrib (fun z => X H b z - X H a z) (fun z => -(X H b z - X H a z)) μ μ := by
  have hl := inc_law H ha hab
  apply hl.identDistrib
  simpa using gaussianReal_const_mul hl (-1)

theorem scale_law (ha : 0 ≤ a) (hab : a ≤ b) :
    IdentDistrib (fun z => X H b z - X H a z) (fun z => √(b-a)*X H 1 z) μ μ := by
  apply (inc_law H ha hab).identDistrib
  have he : HasLaw (X H 1) (gaussianReal 0 1) μ := by
    simpa only [X,Real.toNNReal_one] using (process H).hasLaw_eval 1
  have h := gaussianReal_const_mul he (√(b-a))
  rw [mul_zero,mul_one,show NNReal.mk (√(b-a)^2) (sq_nonneg _) = (b-a).toNNReal from
    NNReal.eq ((Real.sq_sqrt (sub_nonneg.mpr hab)).trans
      (Real.coe_toNNReal _ (sub_nonneg.mpr hab)).symm)] at h
  exact h

theorem standard (ht : 0 < t) :
    HasLaw (fun z => (√t)⁻¹ * X H t z) (gaussianReal 0 1) μ := by
  have h := gaussianReal_const_mul ((process H).hasLaw_eval t.toNNReal) (√t)⁻¹
  have he : NNReal.mk ((√t)⁻¹ ^ 2) (sq_nonneg _) * t.toNNReal = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_one,Real.coe_toNNReal _ ht.le,
      inv_pow,Real.sq_sqrt ht.le,inv_mul_cancel₀ ht.ne']
  rw [mul_zero,he] at h
  exact h

theorem history (ht : t ≤ b) (s : Finset ℝ) (hs : ∀ u ∈ s, u ≤ t) :
    IndepFun (fun z (u : s) => X H u z) (fun z => X H b z-X H t z) μ := by
  let f := fun (v : Iic t.toNNReal → ℝ) (u : s) =>
    v ⟨u.val.toNNReal,Real.toNNReal_mono (hs u.val u.property)⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hi := ((process H).indepFun_shift t.toNNReal).symm.comp hf
    (measurable_pi_apply (b.toNNReal - t.toNNReal))
  simp only [Function.comp_def,add_tsub_cancel_of_le (Real.toNNReal_mono ht)] at hi
  exact hi

end RegularCapacity.Motion
end
