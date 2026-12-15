import RegularCapacity.Tightness.Optimal

/-!
# Orthogonal identities for erasing information on an interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open Projection
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s t : ℝ} (F : Past E)

theorem predict_mem (t : ℝ) (x : E) : F.predict t x ∈ F.space t :=
  (F.space t).starProjection_apply_mem x

theorem predict_norm (t : ℝ) (x : E) : ‖F.predict t x‖ ≤ ‖x‖ :=
  (F.space t).norm_starProjection_apply_le x

theorem energy_decomp (t : ℝ) (x : E) :
    ‖F.residual t x‖^2 + ‖F.predict t x‖^2 = ‖x‖^2 := by
  have h := ((F.space t).mem_orthogonal _).mp (F.orthogonal t x) _ (predict_mem F t x)
  have he : x = F.predict t x + F.residual t x := by unfold Past.residual; abel
  conv_rhs => rw [he,norm_add_sq_real,h]
  ring

theorem tower (h : s ≤ t) (x : E) : F.predict s (F.predict t x) = F.predict s x := by
  have he := F.earlier h x
  simp only [Past.residual,Past.predict,map_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem step_energy (h : s ≤ t) (x : E) :
    ‖F.predict t x - F.predict s x‖^2 = ‖F.residual s x‖^2 - ‖F.residual t x‖^2 := by
  have he := energy_decomp F s (F.predict t x)
  unfold Past.residual at he
  rw [tower F h] at he
  linarith only [he,energy_decomp F s x,energy_decomp F t x]

theorem decreasing (h : s ≤ t) (x : E) : ‖F.residual t x‖^2 ≤ ‖F.residual s x‖^2 := by
  rw [← sub_nonneg,← step_energy F h]
  exact sq_nonneg _

theorem projection_residual (G : Past E) {x : E} {r t : ℝ}
    (h : F.predict t (G.predict r x) ∈ G.space r) :
    ‖F.residual t (G.predict r x)‖ ≤ ‖F.residual t x‖ := by
  let y := G.predict r x
  let w := F.residual t y
  have hm : w ∈ G.space r := (G.space r).sub_mem (predict_mem G r x) h
  have h₁ : ⟪G.residual r x,w⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (((G.space r).mem_orthogonal _).mp (G.orthogonal r x) _ hm)
  have h₂ := ((F.space t).mem_orthogonal _).mp (F.orthogonal t y) _ (predict_mem F t x)
  have he : ⟪F.residual t x,w⟫_ℝ = ‖w‖^2 := by
    change ⟪x-y,w⟫_ℝ = 0 at h₁
    rw [inner_sub_left] at h₁
    change ⟪x-F.predict t x,w⟫_ℝ = _
    rw [inner_sub_left,h₂,sub_zero,sub_eq_zero.mp h₁]
    exact F.residual_inner t y
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (F.residual t x) w)
  rw [he,sq] at hb
  rcases (norm_nonneg w).eq_or_lt with hz|hz
  · exact hz.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_right hb hz

end RegularCapacity.Bridge
end
