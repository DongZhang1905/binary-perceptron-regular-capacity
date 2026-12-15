import RegularCapacity.Tightness.Total

/-!
# Every maximizer spends the entire total variance budget
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tightness

open MeasureTheory Filter Topology Set
open Columns Projection Remaining ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D W : Lp ℝ 2 μ}
variable {a δ θ : ℝ} {P : Columns.Path}

/-- If the total inequality is strict, one can raise the load
without first representing the correction as a stochastic integral. -/
theorem improve (H : IsPreBrownianReal B μ) (hf : Reveals μ F B) (hZ : ⇑Z =ᵐ[μ] B 1)
    (ha : 0 < a) (hp : Full P) (hD : ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω)
    (hh : Within (F.past μ) a (capacityAt P.h 0) (capacityAt P.h) D)
    (h : a*‖D‖^2 < capacityAt P.h 0) :
    ∃ b > a, TestR F Z b := by
  have hu := load_bound (standard H hZ) ha
    (show TestR F Z a from ⟨P,hp,accept_iff.2 ⟨D,hD,hh⟩⟩)
  obtain ⟨δ,hδ,hs,ht⟩ := choose_step h
  have hθ : δ^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by linarith⟩
  obtain ⟨W,hw,hy,hr⟩ := auxiliary H hf hZ hδ
  have hb : a < a*(1+δ^2) := by nlinarith [mul_pos ha (sq_pos_of_pos hδ)]
  refine ⟨_,hb,P.mix examplePath hθ,Full.mix hθ hp example_full,
    accept_iff.2 ⟨blend (δ^2) D W,preserves hθ.1 (by linarith) hD hw,?_,?_⟩⟩
  · apply le_trans _ (P.mix_capacity hθ examplePath 0)
    exact (total_increase ha hδ hs hy ht).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _)))
  · intro r h₁
    rw [residual_blend]
    exact (increase ha.le hu hθ.1 hs (hh.2 r h₁) (residual_limit h₁ (hr r h₁))
      (integral_nonneg fun _ => sq_nonneg _)).trans (P.mix_capacity hθ examplePath r)

/-- Applies to every maximizing pair, with no secondary optimization. -/
theorem tight (H : IsPreBrownianReal B μ) (hf : Reveals μ F B) (hZ : ⇑Z =ᵐ[μ] B 1)
    (hp : Full P) (hD : ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω)
    (hh : Within (F.past μ) (threshold F Z) (capacityAt P.h 0) (capacityAt P.h) D) :
    threshold F Z * ‖D‖^2 = capacityAt P.h 0 := by
  have hm := greatest H hf hZ
  apply hh.1.antisymm
  by_contra! he
  obtain ⟨b,hb,ht⟩ := improve H hf hZ hm.1.1 hp hD hh he
  exact not_le_of_gt hb (hm.2 ⟨hm.1.1.trans hb,ht⟩)

/-- The same equality stated directly for conditional prediction errors. -/
theorem brownian_tight (H : IsPreBrownianReal B μ)
    (hp : Full P) (hD : ∀ᵐ ω ∂μ, 0 ≤ endpoint H ω+D ω)
    (hh : threshold (natural H) (endpoint H) * (∫ ω, D ω^2 ∂μ) ≤ capacityAt P.h 0)
    (hr : ∀ r ∈ Icc (0:ℝ) 1, threshold (natural H) (endpoint H) *
      (∫ ω, (D ω-μ[D | (natural H).sigma r] ω)^2 ∂μ) ≤ capacityAt P.h r) :
    threshold (natural H) (endpoint H) * (∫ ω, D ω^2 ∂μ) = capacityAt P.h 0 := by
  rw [← norm_sq]
  exact tight H (revealed H) (endpoint_ae H) hp hD
    (((natural H).within_iff _ _ _ _).2 ⟨hh,hr⟩)

end RegularCapacity.Tightness
end
