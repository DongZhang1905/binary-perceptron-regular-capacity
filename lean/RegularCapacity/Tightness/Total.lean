import RegularCapacity.Tightness.Slack

/-!
# Preservation of a strict total inequality
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tightness

open MeasureTheory Filter Topology Set


variable {a T δ : ℝ}

theorem choose_step {x : ℝ} (h : a*x^2 < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ^2 ≤ 1/1024000 ∧
      a*(1+δ^2)*(x+8*δ+20*δ^4)^2 ≤ (1-δ^2)^2*T := by
  let f (z : ℝ) := a*(1+z^2)*(x+8*z+20*z^4)^2
  let g (z : ℝ) := (1-z^2)^2*T
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hb : f 0 < g 0 := by simpa [f,g] using h
  have hs : ∀ᶠ z : ℝ in 𝓝 0, f z < g z :=
    (isOpen_lt hf hg).mem_nhds hb
  have hd : ∀ᶠ z : ℝ in 𝓝 0, z^2 < 1/1024000 :=
    (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds (by norm_num)
  obtain ⟨z,hz,ht,hu⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
    ((hd.and hs).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨z,hz,ht.le,hu.le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

theorem total_increase (ha : 0 < a) (hδ : 0 < δ) (hs : δ^2 ≤ 1/1024000)
    (hy : ‖y‖ ≤ 2/δ+5*δ^2)
    (ht : a*(1+δ^2)*(‖x‖+8*δ+20*δ^4)^2 ≤ (1-δ^2)^2*T) :
    a*(1+δ^2)*‖blend (δ^2) x y‖^2 ≤ (1-δ^2)^2*T := by
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (blend_norm (sq_nonneg δ) (by linarith) x y).trans
  have hb := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*δ^2)
  have he : 4*δ^2*(2/δ+5*δ^2) = 8*δ+20*δ^4 := by field_simp; ring
  rw [he] at hb
  linarith only [hb,mul_nonneg (sq_nonneg δ) (norm_nonneg x)]

end RegularCapacity.Tightness
end
