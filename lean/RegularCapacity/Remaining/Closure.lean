import RegularCapacity.Remaining.TailPoint
import RegularCapacity.Remaining.Test
import RegularCapacity.Columns.Closure

/-!
# Closedness at positive load for a convergent sequence of column paths

The witness is chosen before fixing a prediction time. Upper
semicontinuity of a single interval at a time suffices.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {X : ℕ → Lp ℝ 2 μ} {D Z : Lp ℝ 2 μ}

theorem TailPoint.nonnegative (h : TailPoint X D)
    (hz : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z ω+X n ω) :
    ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω := by
  obtain ⟨ξ,hξ,he⟩ := deficit_attained (Z+D)
  let S := {x : Lp ℝ 2 μ | -⟪Z+x,ξ⟫_ℝ ≤ 0}
  have hc : IsClosed S := isClosed_le
    (((continuous_const.add continuous_id).inner (𝕜 := ℝ) continuous_const).neg)
    continuous_const
  have hv : Convex ℝ S := by
    intro x hx y hy u v hu hv hs
    have hh : Z+(u • x+v • y) = u • (Z+x)+v • (Z+y) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hs,one_smul]
    simp only [S,mem_ofPred_eq] at hx hy ⊢
    rw [hh,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hx hu,mul_le_mul_of_nonneg_left hy hv]
  have hn : ∀ n, X n ∈ S := by
    intro n
    refine (deficit_bound _ hξ).trans (le_of_eq ?_)
    apply integral_eq_zero_of_ae
    filter_upwards [hz n,Lp.coeFn_add Z (X n)] with ω hω he'
    simp only [Endpoint.negative,he',Pi.add_apply,Pi.zero_apply,max_eq_left (neg_nonpos.mpr hω)]
  have hu := deficit_zero (le_antisymm (he.ge.trans (h S hc hv (Eventually.of_forall hn)))
    (deficit_nonneg _))
  filter_upwards [hu,Lp.coeFn_add Z D] with ω hw hω
  exact hw.trans_eq hω

variable {P : ℕ → Columns.Path} {Q : Columns.Path} {b : ℕ → ℝ} {a : ℝ}
variable {F : Information Ω}

theorem accept_limit (h : Converges P Q) (ha : 0 < a)
    (hb : Tendsto b atTop (𝓝 a)) (hP : ∀ n, Accept F Z (b n) (P n)) :
    Accept F Z a Q := by
  choose X hz hw using fun n => accept_iff.mp (hP n)
  have hu : ∀ᶠ n in atTop, ‖X n‖^2 ≤ 1/(a/2) := by
    filter_upwards [hb.eventually_const_lt (half_lt_self ha)] with n hn
    rw [le_div_iff₀' (half_pos ha)]
    apply (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)).trans
    exact (hw n).1.trans (by simpa using capacity_bound (P n) ⟨le_rfl,zero_le_one⟩)
  obtain ⟨D,hD⟩ := tail_point hu
  refine accept_iff.mpr ⟨D,hD.nonnegative hz,?_,?_⟩
  · apply hD.bound ha hb (h.weak.remaining 0 le_rfl) (fun d => ‖d‖^2)
      (continuous_norm.pow 2) _ (Eventually.of_forall fun n => (hw n).1)
    intro r x hx y hy u v hu hv hs
    change ‖u • x + v • y‖^2 ≤ r
    simpa only [one_mul] using norm_mix zero_le_one hu hv hs
      (show 1*‖x‖^2 ≤ r by rw [one_mul]; exact hx)
      (show 1*‖y‖^2 ≤ r by rw [one_mul]; exact hy)
  · intro r hr
    let G := F.past μ
    apply hD.bound ha hb (h.weak.remaining r hr.1) (fun d => ‖G.residual r d‖^2)
      ((continuous_id.sub (G.space r).starProjection.continuous).norm.pow 2) _
        (Eventually.of_forall fun n => (hw n).2 r hr)
    intro c x hx y hy u v hu hv hs
    have he : G.residual r (u • x+v • y) = u • G.residual r x+v • G.residual r y := by
      simp only [Past.residual,Past.predict,map_add,map_smul,smul_sub]
      abel
    change ‖G.residual r _‖^2 ≤ c
    rw [he]
    simpa only [one_mul] using norm_mix zero_le_one hu hv hs
      (show 1*‖G.residual r x‖^2 ≤ c by rw [one_mul]; exact hx)
      (show 1*‖G.residual r y‖^2 ≤ c by rw [one_mul]; exact hy)
end RegularCapacity.Remaining
end
