import RegularCapacity.GaussianDual.Local

/-!
# Integrated dual estimate for the square root of the affinity budget
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}
open Columns Retiming
variable {P : Columns.Path} {D : Datum} {v : ℝ → ℝ} {ε : ℝ}
variable {l u m : ℝ}

theorem propagate {f : ℝ → ℝ} (hf : Continuous f) (hab : a ≤ b)
    (h : ∀ x ∈ Ico a b, ∀ᶠ y in 𝓝[>] x, f x ≤ f y) :
    f a ≤ f b := by
  let S := {x | f a ≤ f x}
  have hc : IsClosed (S ∩ Icc a b) := (isClosed_le continuous_const hf).inter isClosed_Icc
  have hi : Icc a b ⊆ S := hc.Icc_subset_of_forall_mem_nhdsWithin (show f a ≤ f a from le_rfl)
    (fun x hx => (h x hx.2).mono fun _ hy => le_trans hx.1 hy)
  exact hi (right_mem_Icc.2 hab)

theorem dynamic (D : Datum) (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hd : 0 < d) :
    mass P a b ≤ (P.state b).eval (D.value d)-(P.state a).eval (D.value (1+d)) := by
  obtain ⟨v,hv,hm⟩ := match_exists P hab
  have h (ε : ℝ) (he : 0 < ε) : mass P a b-2*ε ≤
      (P.state b).eval (D.value d)-(P.state a).eval (D.value (1+d)) := by
    have hc : Continuous (fun x => potential P D v a b d x - (mass P a b-2*ε)*cum a b v x) :=
      (potential_cont P D hv hd).sub (continuous_const.mul hv.toDensity.cont)
    have h₁ := propagate hc hab.le (fun x hx => (compare_right D hp hv hm ha hb hd hx he).mono
      (fun y hy => by linarith only [hy]))
    simp only [potential,variance,cum_start,hv.finish,sub_zero,add_sub_cancel_left] at h₁
    linarith
  by_contra! hlt
  have h₁ := h ((mass P a b-((P.state b).eval (D.value d)-(P.state a).eval (D.value (1+d))))/4)
    (by linarith)
  linarith

end RegularCapacity.GaussianDual
end
