import RegularCapacity.Positive.Attainment

/-!
# A family of corrections with arbitrarily small prediction errors
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tightness

open MeasureTheory Filter Topology Set
open Columns Projection Remaining ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D W : Lp ℝ 2 μ}
variable {a δ θ : ℝ} {P : Columns.Path}

/-- The total norm grows at most like 1/δ. The residual norm at
every time is bounded by 80 δ² times the remaining time. -/
theorem auxiliary (H : IsPreBrownianReal B μ) (hf : Reveals μ F B)
    (hZ : ⇑Z =ᵐ[μ] B 1) (hδ : 0 < δ) :
    ∃ W : Lp ℝ 2 μ, (∀ᵐ ω ∂μ, 0 ≤ Z ω+W ω) ∧ ‖W‖ ≤ 2/δ+5*δ^2 ∧
      ∀ r ∈ Icc (0:ℝ) 1, ‖(F.past μ).residual r W‖^2 ≤ (80*δ^2*(1-r))^2 := by
  have hh : Feasible F Z 1 ((2/δ+5*δ^2)^2) (fun r => (80*δ^2*(1-r))^2) := by
    apply feasible_of_approx zero_lt_one
    intro ε hε
    obtain ⟨n,hn⟩ := (to_zero.eventually_le_const (sq_pos_of_pos hε)).exists
    refine ⟨partialSum H δ n,⟨?_,?_⟩,(last_error H hZ δ n).trans
      ((Real.sqrt_le_iff).mpr ⟨hε.le,hn⟩)⟩
    · rw [one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (total_norm H hδ n) 2
    · intro r hr
      rw [one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (tail_norm H hf hδ n r hr.2) 2
  obtain ⟨W,hw,h⟩ := hh
  have ht := (F.within_iff W 1 ((2/δ+5*δ^2)^2) (fun r => (80*δ^2*(1-r))^2)).2 h
  simp only [Within,one_mul] at ht
  exact ⟨W,hw,(sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ht.1,ht.2⟩

def blend {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : ℝ) (x y : E) :=
  (1-4*θ) • x + (4*θ) • y

omit [IsProbabilityMeasure μ] in
theorem preserves (hθ : 0 ≤ θ) (h₀ : 4*θ ≤ 1)
    (hD : ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω) (hW : ∀ᵐ ω ∂μ, 0 ≤ Z ω+W ω) :
    ∀ᵐ ω ∂μ, 0 ≤ Z ω + blend θ D W ω := by
  filter_upwards [hD,hW,Lp.coeFn_smul (1-4*θ) D,Lp.coeFn_smul (4*θ) W,
    Lp.coeFn_add ((1-4*θ) • D) ((4*θ) • W)] with ω hd hw he hf hg
  rw [blend,hg,Pi.add_apply,he,hf,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [mul_nonneg (sub_nonneg.2 h₀) hd,mul_nonneg (by positivity : 0 ≤ 4*θ) hw]

end RegularCapacity.Tightness
end
