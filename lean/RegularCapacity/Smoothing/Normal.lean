import RegularCapacity.Polarization.Extension

/-!
# Normal scaling and variance on a product space
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Bridge Polarization
variable {x y s t q v : ℝ} {f g U : ℝ → ℝ}

abbrev normal := gaussianReal 0 1

theorem standard : HasLaw (id : ℝ → ℝ) normal normal := ⟨measurable_id.aemeasurable,Measure.map_id⟩

theorem second : ∫ y, y^2 ∂normal = 1 := gauss_square standard

theorem zero : ∫ y, y ∂normal = 0 := integral_id_gaussianReal

theorem square : MemLp (id : ℝ → ℝ) 2 normal := standard.hasGaussianLaw.memLp_two

theorem first : Integrable (id : ℝ → ℝ) normal := square.integrable (by norm_num)

theorem scale {r : NNReal} (h : v^2 = (r:ℝ)) :
    MeasurePreserving (fun x : ℝ => v*x) normal (gaussianReal 0 r) := by
  refine ⟨measurable_const.mul measurable_id,?_⟩
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact NNReal.eq h

theorem normal_scale (r : NNReal) :
    MeasurePreserving (fun x : ℝ => Real.sqrt (r:ℝ) * x) normal (gaussianReal 0 r) :=
  scale (Real.sq_sqrt r.coe_nonneg)

def energy (f : ℝ → ℝ) := ∫ x, f x ^ 2 ∂normal

def shift (U : ℝ → ℝ) (x : ℝ) := U x - x

def displacement (q : ℝ) (U : ℝ → ℝ) (x : ℝ) := shift U (Real.sqrt q*x)

theorem shift_lipschitz (hm : Monotone U) (hl : LipschitzWith 1 U) :
    LipschitzWith 1 (shift U) := by
  have hi (x y : ℝ) (hxy : x ≤ y) : shift U y ≤ shift U x ∧ shift U x-shift U y ≤ y-x := by
    have hh := hl.dist_le_mul y x
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 hxy),abs_of_nonneg (sub_nonneg.2 (hm hxy))] at hh
    unfold shift
    constructor <;> linarith [hm hxy]
  apply lipschitzWith_iff_dist_le_mul.2
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.2 (hi x y h).1),abs_of_nonpos (sub_nonpos.2 h),neg_sub]
    exact (hi x y h).2
  rw [abs_of_nonpos (sub_nonpos.2 (hi y x h).1),abs_of_nonneg (sub_nonneg.2 h),neg_sub]
  exact (hi y x h).2

theorem displacement_lipschitz (hm : Monotone U) (hl : LipschitzWith 1 U) (q : ℝ) :
    LipschitzWith (Real.sqrt q).toNNReal (displacement q U) := by
  apply lipschitzWith_iff_dist_le_mul.2
  intro x y
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have h := (shift_lipschitz hm hl).dist_le_mul (Real.sqrt q*x) (Real.sqrt q*y)
  rwa [NNReal.coe_one,one_mul,Real.dist_eq (Real.sqrt q*x),← mul_sub,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),← Real.dist_eq] at h

end RegularCapacity.Smoothing
end
