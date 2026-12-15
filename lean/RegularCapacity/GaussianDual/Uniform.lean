import RegularCapacity.GaussianDual.Potential
import RegularCapacity.Retiming.Normalized

/-!
# Local uniformity on the state interval and continuity against varying laws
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

theorem uniform {F : ℝ → ℝ → ℝ}
    (h : ∀ x, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (t,x)) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ x ∈ Icc (-1:ℝ) 1, |F u x - F t x| < ε := by
  let A := {p : ℝ × ℝ | |F p.1 p.2 - F t p.2| < ε}
  have hs : ({t} : Set ℝ) ×ˢ Icc (-1:ℝ) 1 ⊆ interior A := by
    rintro ⟨s,x⟩ ⟨(hs : s = t),_⟩
    subst s
    apply mem_interior_iff_mem_nhds.2
    have h' := (h x).comp (x := (t,x)) (f := fun p : ℝ × ℝ => (t,p.2))
      (continuousAt_const.prodMk_nhds continuous_snd.continuousAt)
    exact ((h x).sub h').abs.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨u,w,hu,_,htu,hw,ha⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  filter_upwards [hu.mem_nhds (htu (mem_singleton t))] with s hs x hx
  exact interior_subset (ha (show (s,x) ∈ u ×ˢ w from ⟨hs,hw hx⟩))

theorem eval_le (M : Law) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (-1:ℝ) 1, f x ≤ g x) : M.eval f ≤ M.eval g :=
  integral_mono_ae (M.integrable hf) (M.integrable hg) (M.support.mono h)

theorem eval_close (M : Law) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (-1:ℝ) 1, |f x - g x| ≤ ε) : |M.eval f-M.eval g| ≤ ε := by
  rw [Law.eval,Law.eval,← integral_sub (M.integrable hf) (M.integrable hg),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae ((M.integrable hf).sub (M.integrable hg)).norm
    (integrable_const ε) ?_).trans (M.const ε).le
  filter_upwards [M.support] with x hx
  exact (Real.norm_eq_abs _).le.trans (h x hx)

theorem moving_test {F : ℝ → ℝ → ℝ} (P : Columns.Path) (ht : 0 < t)
    (h : ∀ r, 0 < r → ∀ x, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (r,x))
    (hv : ContinuousAt v a) (ha : v a = t) :
    ContinuousAt (fun s => (P.state s).eval (F (v s))) a := by
  have hc (r : ℝ) (hr : 0 < r) : Continuous (F r) :=
    continuous_iff_continuousAt.2 fun x => (h r hr x).comp
      (x := x) (f := fun y => (r,y)) (continuousAt_const.prodMk_nhds continuousAt_id)
  apply Metric.tendsto_nhds.2
  intro ε he
  have hs := (P.continuous _ (hc t ht)).tendsto a
  have hvt : Tendsto v (𝓝 a) (𝓝 t) := ha ▸ hv.tendsto
  filter_upwards [Metric.tendsto_nhds.1 hs (ε/2) (half_pos he),
    hvt.eventually (lt_mem_nhds ht),hvt.eventually (uniform (F := F) (h t ht) (half_pos he))]
    with s hs hp hu
  rw [ha]
  refine (dist_triangle _ ((P.state s).eval (F t)) _).trans_lt ?_
  rw [Real.dist_eq]
  have h₁ := eval_close (P.state s) (hc _ hp) (hc _ ht) (fun x hx => (hu x hx).le)
  linarith

end RegularCapacity.GaussianDual
end
