import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Integration by parts for two cumulative clocks

Split the time square into two triangles. A closed half-line for the
martingale energy and an open one for the physical clock assign each
diagonal pair exactly once. Even atoms of the base measure are allowed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f g : ℝ → ℝ}

def before (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in Set.Iio x, f y ∂μ
def through (μ : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in Set.Iic x, f y ∂μ

theorem triangle (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x*through μ g x) μ ∧
    Integrable (fun y => g y*before μ f y) μ ∧
    (∫ x, f x*through μ g x ∂μ) + (∫ y, g y*before μ f y ∂μ) =
      (∫ x, f x ∂μ)*(∫ y, g y ∂μ) := by
  let a : ℝ × ℝ → ℝ := fun z => f z.1*g z.2
  let S : Set (ℝ × ℝ) := {z | z.2 ≤ z.1}
  have hm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have ha : Integrable a (μ.prod μ) := hf.mul_prod hg
  have h₁ := ha.indicator hm
  have h₂ := ha.indicator hm.compl
  have he (x) : (∫ y, S.indicator a (x,y) ∂μ) = f x*through μ g x := by
    rw [through,← integral_const_mul,← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp [S,a,Set.indicator,Set.mem_Iic]
  have he' (y) : (∫ x, Sᶜ.indicator a (x,y) ∂μ) = g y*before μ f y := by
    rw [before,← integral_const_mul,← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp [S,a,Set.indicator,Set.mem_Iio,not_le,mul_comm]
  refine ⟨by simpa only [he] using h₁.integral_prod_left,
    by simpa only [he'] using h₂.integral_prod_right,?_⟩
  simp only [← he,← he']
  rw [← integral_prod _ h₁,← integral_prod_symm _ h₂,← integral_add h₁ h₂]
  have hs : ∀ z, S.indicator a z + Sᶜ.indicator a z = a z := by
    intro z
    by_cases hz : z ∈ S <;> simp [hz]
  simp only [hs]
  rw [integral_prod _ ha]
  simp only [a,integral_const_mul,integral_mul_const]

theorem cumulative (hf : Integrable f μ) (hg : Integrable g μ) (a b : ℝ) :
    let p := fun x => a+before μ f x
    let H := fun x => b+through μ g x
    Integrable (fun x => f x*H x+p x*g x) μ ∧
    (∫ x, f x*H x+p x*g x ∂μ) =
      (a+∫ x, f x ∂μ)*(b+∫ x, g x ∂μ)-a*b := by
  intro p H
  obtain ⟨h₁,h₂,he⟩ := triangle hf hg
  have hb := hf.mul_const b
  have ha := hg.const_mul a
  have h₃ : Integrable (fun x => f x*b+f x*through μ g x) μ := hb.add h₁
  have h₄ : Integrable (fun x => a*g x+g x*before μ f x) μ := ha.add h₂
  have hid : (fun x => f x*H x+p x*g x) = fun x =>
      (f x*b+f x*through μ g x)+(a*g x+g x*before μ f x) := by
    funext x
    unfold H p
    ring
  rw [hid]
  refine ⟨h₃.add h₄,?_⟩
  rw [integral_add h₃ h₄,integral_add hb h₁,integral_add ha h₂,integral_const_mul,
    integral_mul_const]
  linarith

end RegularCapacity.Projection
end
