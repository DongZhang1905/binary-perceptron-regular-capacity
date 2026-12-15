import RegularCapacity.Tightness.Optimal

/-!
# Uniqueness of the minimizing correction at a fixed optimal column path
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tightness

open MeasureTheory Filter Topology Set
open Columns Projection Remaining ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D W : Lp ℝ 2 μ}
variable {a δ θ : ℝ} {P : Columns.Path}

structure Optimum (F : Information Ω) (Z : Lp ℝ 2 μ) (P : Columns.Path) (D : Lp ℝ 2 μ) : Prop where
  full : Full P
  terminal : ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω
  admissible : Within (F.past μ) (threshold F Z) (capacityAt P.h 0) (capacityAt P.h) D

theorem exists_optimum (H : IsPreBrownianReal B μ) (hf : Reveals μ F B)
    (hZ : ⇑Z =ᵐ[μ] B 1) : ∃ P D, Optimum F Z P D := by
  obtain ⟨P,hp,hh⟩ := (greatest H hf hZ).1.2
  obtain ⟨D,ht,hd⟩ := accept_iff.1 hh
  exact ⟨P,D,hp,ht,hd⟩

theorem Optimum.total (h : Optimum F Z P D) (H : IsPreBrownianReal B μ)
    (hf : Reveals μ F B) (hZ : ⇑Z =ᵐ[μ] B 1) :
    threshold F Z * ‖D‖^2 = capacityAt P.h 0 :=
  tight H hf hZ h.full h.terminal h.admissible

theorem Optimum.unique (h : Optimum F Z P D) (h' : Optimum F Z P W)
    (H : IsPreBrownianReal B μ) (hf : Reveals μ F B) (hZ : ⇑Z =ᵐ[μ] B 1) : D = W := by
  let a := threshold F Z
  have ha : 0 < a := (greatest H hf hZ).1.1
  have hm : Optimum F Z P (blend (1/8) D W) :=
    ⟨h.full,preserves (by norm_num) (by norm_num) h.terminal h'.terminal,
      within_convex (F.past μ) ha.le (capacityAt P.h 0) (capacityAt P.h)
        h.admissible h'.admissible (by norm_num) (by norm_num) (by norm_num)⟩
  have he : blend (1/8) D W = (1/2:ℝ) • (D+W) := by
    rw [blend,smul_add]
    norm_num
  have ht := hm.total H hf hZ
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at ht
  have hx : ‖D‖^2 = ‖W‖^2 :=
    mul_left_cancel₀ ha.ne' ((h.total H hf hZ).trans (h'.total H hf hZ).symm)
  have hy : ((1:ℝ)/2*‖D+W‖)^2 = ‖D‖^2 :=
    mul_left_cancel₀ ha.ne' (ht.trans (h.total H hf hZ).symm)
  have hz : ‖D-W‖^2 = 0 := by linarith only [hx,hy,parallelogram_law_with_norm ℝ D W]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

end RegularCapacity.Tightness
end
