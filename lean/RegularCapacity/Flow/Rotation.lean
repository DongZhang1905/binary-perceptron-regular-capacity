import RegularCapacity.Smoothing.Normal

/-!
# Orthogonal mixing of two independent standard normal coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open scoped Real
variable {t a b : ℝ}

def turn (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (a • x + b • y).prod (b • x - a • y)

theorem turn_apply (a b x y : ℝ) : turn a b (x,y) = (a*x+b*y,b*x-a*y) := rfl

theorem undo (h : a^2+b^2 = 1) (z) : turn a b (turn a b z) = z := by
  obtain ⟨x,y⟩ := z
  rw [turn_apply,turn_apply]
  ext <;> dsimp <;> nlinarith only [congrArg (· * x) h,congrArg (· * y) h]

theorem char (L : StrongDual ℝ ℝ) :
    charFunDual normal L = Complex.exp (-(L 1:ℂ)^2 / 2) := by
  have he : charFunDual normal L = charFun normal (L 1) := by
    rw [charFunDual_apply,charFun_apply_real]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have h := L.map_smul x 1
    simp only [smul_eq_mul,mul_one] at h
    simp only [h,Complex.ofReal_mul,mul_comm (x:ℂ)]
  rw [he,Smoothing.normal,charFun_gaussianReal]
  simp [neg_div]

theorem orthogonal (h : a^2+b^2 = 1) :
    MeasurePreserving (turn a b) (normal.prod normal) (normal.prod normal) := by
  refine ⟨(turn a b).continuous.measurable, Measure.ext_of_charFunDual ?_⟩
  ext L
  rw [charFunDual_map,charFunDual_prod,charFunDual_prod,char,char,char,char,
    ← Complex.exp_add,← Complex.exp_add]
  have hf (x y : ℝ) : L (x,y) = x * L (1,0) + y * L (0,1) := by
    rw [show (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have e₁ : L (turn a b (1,0)) = a * L (1,0) + b * L (0,1) := by
    simpa [turn_apply] using hf a b
  have e₂ : L (turn a b (0,1)) = b * L (1,0) + -a * L (0,1) := by
    simpa [turn_apply] using hf b (-a)
  congr 1
  change -(L (turn a b (1,0)) : ℂ)^2/2 + -(L (turn a b (0,1)) : ℂ)^2/2 =
    -(L (1,0) : ℂ)^2/2 + -(L (0,1) : ℂ)^2/2
  rw [e₁,e₂]
  have h' : (a:ℂ)^2 + (b:ℂ)^2 = 1 := by exact_mod_cast h
  push_cast
  linear_combination -((L (1,0) : ℂ)^2+(L (0,1) : ℂ)^2)/2 * h'

end RegularCapacity.Flow
end
