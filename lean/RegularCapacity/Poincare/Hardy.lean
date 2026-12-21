import RegularCapacity.Poincare.Density

/-!
# A sharp Gaussian bound anchored at the origin
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Poincare

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal energy)
open scoped Real
variable {f d : ℝ → ℝ} {a b r s : ℝ}

theorem ibp (hd : MemLp d 2 normal) (hr : 0 ≤ r) :
    (∫ x in -r..r, pdf x * (x * mass d x)) ≤ ∫ x in -r..r, pdf x * d x ^ 2 := by
  have hz : (0:ℝ) ∈ uIcc (-r) r := by
    rw [uIcc_of_le (neg_le_self hr)]
    exact ⟨neg_nonpos.mpr hr,hr⟩
  have hi := local_sq hd (-r) r
  have hm : AbsolutelyContinuousOnInterval (mass d) (-r) r :=
    hi.absolutelyContinuousOnInterval_intervalIntegral hz
  have he := hm.integral_mul_deriv_eq_deriv_mul smooth.contDiffOn.absolutelyContinuousOnInterval
  have hd' : (∫ x in -r..r, deriv (mass d) x * pdf x) =
      ∫ x in -r..r, pdf x * d x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx
    intro h
    have hx' : deriv (mass d) x = d x ^ 2 := (hx (uIoc_subset_uIcc h) 0 hz).deriv
    rw [hx',mul_comm]
  have hl : (∫ x in -r..r, mass d x * deriv pdf x) =
      -(∫ x in -r..r, pdf x * (x * mass d x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [pdf_deriv]
    ring
  rw [hd',hl] at he
  linarith only [he,mul_nonneg (mass_nonneg d hr) (pos r).le,
    mul_nonpos_of_nonpos_of_nonneg (mass_nonpos d (neg_nonpos.mpr hr)) (pos (-r)).le]

theorem exhaust (hf : Integrable f volume) :
    Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..(n:ℝ), f x) atTop (𝓝 (∫ x, f x)) := by
  let S (n : ℕ) := Ioc (-(n:ℝ)) (n:ℝ)
  have hm : Monotone S := fun n m h => Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr h))
    (Nat.cast_le.mpr h)
  have hs : (⋃ n, S n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  have he := tendsto_setIntegral_of_monotone (fun n => measurableSet_Ioc) hm hf.integrableOn
  rw [hs,setIntegral_univ] at he
  exact he.congr fun n => (intervalIntegral.integral_of_le
    (neg_le_self (Nat.cast_nonneg n : (0:ℝ) ≤ n))).symm

theorem anchored (hd : MemLp d 2 normal) (hf : MemLp f 2 normal)
    (h : ∀ x, f x = ∫ z in (0:ℝ)..x, d z) : energy f ≤ energy d := by
  have hf' := pdf_int ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
  have hd' := pdf_int ((memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd)
  rw [energy,energy,density,density]
  refine le_of_tendsto_of_tendsto (exhaust hf') (exhaust hd') (Eventually.of_forall fun n => ?_)
  apply le_trans _ (ibp hd (Nat.cast_nonneg n))
  refine intervalIntegral.integral_mono_on (neg_le_self (Nat.cast_nonneg n))
    hf'.intervalIntegrable (Continuous.intervalIntegrable
      (smooth.continuous.mul (continuous_id.mul (mass_cont hd))) _ _) ?_
  intro x _
  rw [h x]
  exact mul_le_mul_of_nonneg_left (signed (Sobolev.local_interval hd) (local_sq hd) x) (pos _).le

end RegularCapacity.Poincare
end
