import RegularCapacity.GaussianDual.Dynamic

/-!
# Removing both regularization terms at the endpoints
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
variable {f p g : ℝ → ℝ}

def Dominates (f p : ℝ → ℝ) := ∀ x ∈ Icc (-1:ℝ) 1, ∀ z, x*z-p x ≤ f z

def reward (f g : ℝ → ℝ) (t x : ℝ) :=
  x*g x - (conv k f t (g x)+(t-1)/2*((g x)^2+t))

theorem reward_at (hf : LipschitzWith 1 f) (hg : Continuous g)
    (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => reward f g p.1 p.2) (t,x) := by
  have h := (Heat.continuous Heat.heat0 (Heat.of_lipschitz hf) ht (g x)).comp
    (x := (t,x)) (f := fun p : ℝ × ℝ => (p.1,g p.2))
    (continuous_fst.prodMk (hg.comp continuous_snd)).continuousAt
  refine (continuous_snd.mul (hg.comp continuous_snd)).continuousAt.sub (h.add ?_)
  exact (((continuous_fst.sub continuous_const).div_const _).mul
    (((hg.comp continuous_snd).pow 2).add continuous_fst)).continuousAt

theorem reward_cont (hf : LipschitzWith 1 f) (hg : Continuous g)
    (ht : 0 < t) : Continuous (reward f g t) :=
  continuous_iff_continuousAt.2 fun x => (reward_at hf hg ht x).comp (x := x)
    (f := fun y => (t,y)) (continuousAt_const.prodMk_nhds continuousAt_id)

theorem terminal (D : Datum) (M : Law) (hd : 0 < d) (h : Dominates D.f p)
    (hc : Continuous p) : M.eval (D.value d) ≤ M.eval p := by
  refine eval_le M (D.test hd).cont hc fun x hx => ?_
  have h₁ := h x hx (D.arg d x)
  have h₂ := Heat.jensen D.lip D.cv hd (D.arg d x)
  have h₃ := mul_nonneg (half_pos D.pos).le (add_nonneg (sq_nonneg (D.arg d x)) hd.le)
  change D.value d x ≤ p x
  unfold Datum.value Datum.cost
  linarith

theorem fixed (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hf : LipschitzWith 1 f) (hc : ConvexOn ℝ univ f)
    (h : Dominates f p) (hpc : Continuous p) (hg : Continuous g) (hd : 0 < d) :
    mass P a b+(P.state a).eval (reward f g (1+d)) ≤ (P.state b).eval p := by
  let D : Datum := ⟨f,hf,hc,d,hd⟩
  have ht : 0 < 1+d := by positivity
  have hi : (P.state a).eval (reward f g (1+d)) ≤ (P.state a).eval (D.value (1+d)) := by
    refine eval_le _ (reward_cont hf hg ht) (D.test ht).cont fun x _ => ?_
    rw [reward,add_sub_cancel_left]
    exact D.optimum ht x (g x)
  linarith only [hi,dynamic D hp ha hab hb hd,terminal D (P.state b) hd h hpc]

theorem boundary (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hf : LipschitzWith 1 f) (hc : ConvexOn ℝ univ f)
    (h : Dominates f p) (hpc : Continuous p) (hg : Continuous g) :
    mass P a b+(P.state a).eval (fun x => x*g x-conv k f 1 (g x)) ≤ (P.state b).eval p := by
  have he : (fun x => x*g x-conv k f 1 (g x)) = reward f g 1 := by
    ext x
    simp [reward]
  rw [he]
  apply le_of_forall_pos_le_add
  intro ε he
  have h₁ := uniform (reward_at hf hg zero_lt_one) he
  obtain ⟨t,ht,hw⟩ := ((show ∀ᶠ t in 𝓝[>] (1:ℝ), t ∈ Ioi 1 from self_mem_nhdsWithin).and
    (h₁.filter_mono nhdsWithin_le_nhds)).exists
  have ht' := mem_Ioi.1 ht
  have h₂ := eval_close (P.state a) (reward_cont hf hg (zero_lt_one.trans ht'))
    (reward_cont hf hg zero_lt_one) (fun x hx => (hw x hx).le)
  have h₃ := fixed hp ha hab hb hf hc h hpc hg (sub_pos.2 ht')
  rw [add_sub_cancel] at h₃
  linarith [(abs_le.mp h₂).1]

end RegularCapacity.GaussianDual
end
