import RegularCapacity.Gaussian.Standard

/-!
# Weighted sums of independent entries with a uniform MGF bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Matrix Spectral
open Smoothing (normal)
open scoped Real
variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n K R ε : ℝ} {d : ℕ}
variable [Fintype ι] [Fintype κ] {A : Ω → Matrix ι κ ℝ}
variable {σ : NNReal} {u c : ℝ}

variable {X : ι → Ω → ℝ}

theorem weighted_sum (hi : iIndepFun X μ) (hg : ∀ i, HasSubgaussianMGF (X i) σ μ)
    {x : ι → ℝ} (hx : energy x ≤ 1) :
    HasSubgaussianMGF (fun ω => ∑ i, x i * X i ω) σ μ := by
  let D : ι → NNReal := fun i => ⟨x i^2,sq_nonneg _⟩
  let C := fun i => D i*σ
  have h := HasSubgaussianMGF.sum_of_iIndepFun (c := C) (s := Finset.univ)
    (hi.comp (fun i y => x i*y) (fun _ => measurable_const.mul measurable_id))
    (fun i _ => (hg i).const_mul _)
  have hn : ((∑ i, C i : NNReal) : ℝ) ≤ σ := by
    rw [NNReal.coe_sum]
    change ∑ i, x i^2 * (σ:ℝ) ≤ σ
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left σ.coe_nonneg hx
  refine ⟨h.integrable_exp_mul,fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) (by norm_num)

theorem absolute [IsFiniteMeasure μ] {Y : Ω → ℝ} (hy : HasSubgaussianMGF Y σ μ)
    (hu : 0 ≤ u) : risk μ (fun ω => |Y ω| ≤ u) ≤ 2*Real.exp (-u^2/(2*(σ:ℝ))) := by
  rw [two_mul]
  have h (X : Ω → ℝ) (hx : HasSubgaussianMGF X σ μ) :
      risk μ (fun ω => X ω ≤ u) ≤ Real.exp (-u^2/(2*(σ:ℝ))) :=
    (measureReal_mono fun _ h => (lt_of_not_ge h).le).trans (hx.measure_ge_le hu)
  refine risk_transfer (risk_and (h Y hy) (h (-Y) hy.neg)) ?_
  exact fun _ ht => abs_le.2 ⟨neg_le.mp ht.2,ht.1⟩

end RegularCapacity.Gaussian
end
