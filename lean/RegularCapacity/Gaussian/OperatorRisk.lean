import RegularCapacity.Gaussian.EntriesMGF

/-!
# Operator risk on the product of two finite Euclidean nets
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

open scoped InnerProductSpace

def bilinear (S : Cover ι) (U : Cover κ) (B : Matrix ι κ ℝ) (u : ℝ) :=
  ∀ y ∈ S.points, ∀ x ∈ U.points, |⟪y,lin B x⟫_ℝ| ≤ u

theorem bilinear_bound {B : Matrix ι κ ℝ} (S : Cover ι) (U : Cover κ)
    (hu : 0 ≤ u) (hb : bilinear S U B u) : Bound B ((2*u)^2) := by
  intro w
  let x : Space κ := WithLp.toLp 2 w
  have h := ((lin B).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (finite_op S U (lin B) hu hb) (norm_nonneg _))
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,norm_sq,norm_sq] at he
  exact he

theorem SubEntries.bilinear [IsProbabilityMeasure μ] (ha : SubEntries μ A n σ)
    {x : Space κ} {y : Space ι} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hn : 0 < n) (hu : 0 ≤ u) :
    risk μ (fun ω => |⟪y,lin (A ω) x⟫_ℝ| ≤ u) ≤ 2*Real.exp (-(n*u^2)/(2*(σ:ℝ))) := by
  have hh := absolute (ha.point hx hy) (show 0 ≤ √n*u by positivity)
  rw [mul_pow,Real.sq_sqrt hn.le] at hh
  refine risk_transfer hh ?_
  intro ω h
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr hn)

theorem SubEntries.finite [IsProbabilityMeasure μ] (ha : SubEntries μ A n σ)
    (hn : 0 < n) (hu : 0 ≤ u) :
    risk μ (fun ω => Bound (A ω) ((2*u)^2)) ≤
      17^(Fintype.card ι+Fintype.card κ) * (2*Real.exp (-(n*u^2)/(2*(σ:ℝ)))) := by
  obtain ⟨S⟩ := cover ι
  obtain ⟨U⟩ := cover κ
  have hh : risk μ (fun ω => Gaussian.bilinear S U (A ω) u) ≤
      S.points.card * (U.points.card * (2*Real.exp (-(n*u^2)/(2*(σ:ℝ))))) :=
    risk_finset S.points fun y hy => risk_finset U.points fun x hx =>
      ha.bilinear (U.inside x hx) (S.inside y hy) hn hu
  refine (risk_transfer hh (fun ω h => bilinear_bound S U hu h)).trans ?_
  rw [← mul_assoc,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul S.size U.size (by positivity) (by positivity))
    (by positivity)

end RegularCapacity.Gaussian
end
