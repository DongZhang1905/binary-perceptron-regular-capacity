import RegularCapacity.Obstruction.Center
import RegularCapacity.Remaining.Endpoint

/-!
# Vanishing costs from shrinking upper bounds on concentration centers
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

open Remaining

theorem small_tail {p : ℝ} (hp : 0 < p) : ∃ u > 0, tail u < p := by
  let t := Real.log (p/2)
  have hr : 0 < 2*(1+|t|) := by positivity
  refine ⟨√(2*(1+|t|)),Real.sqrt_pos.2 hr,?_⟩
  rw [tail,Real.sq_sqrt hr.le]
  have hi : -(2*(1+|t|)/2) < t := by linarith [neg_le_abs t]
  have he := Real.exp_lt_exp.2 hi
  rw [show t = Real.log (p/2) from rfl,Real.exp_log (by positivity)] at he
  linarith

theorem scale_zero {m n L : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hn : ∀ i, 0 < n i) (ht : Tendsto n atTop atTop)
    (hr : Tendsto (fun i => m i/n i) atTop (𝓝 a))
    (hl : Tendsto (fun i => L i/√(n i)) atTop (𝓝 0)) :
    Tendsto (fun i => scale (m i) (n i) (L i)) atTop (𝓝 0) := by
  have hm : Tendsto m atTop atTop := by
    simpa only [div_mul_cancel₀ _ (hn _).ne'] using hr.pos_mul_atTop ha ht
  have hv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hm)
  simpa only [scale,one_div,Function.comp_def,add_zero] using hl.add hv

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
variable [∀ i, IsFiniteMeasure (μ i)] {f g : ∀ i, Ω i → ℝ} {w c d : ℕ → ℝ}

/-- Even a one-sided upper bound on each center suffices. -/
theorem centered_small (h : ∀ i, Centered (μ i) (f i) (w i) (c i))
    (hc : ∀ i, c i ≤ d i) (hd : Tendsto d atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 0)) (hgf : ∀ i ω, |g i ω| ≤ f i ω) : Small μ g := by
  intro ε hε
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun i =>
    hx.trans_le risk_nonneg,fun p hp => ?_⟩
  obtain ⟨u,hu,hp'⟩ := small_tail hp
  have ht : Tendsto (fun i => d i + u*w i) atTop (𝓝 0) := by
    simpa using hd.add (hw.const_mul u)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  refine lt_of_le_of_lt (risk_transfer (h i u hu) ?_) hp'
  intro ω hω
  exact (hgf i ω).trans (by linarith [le_abs_self (f i ω-c i),hc i])

end RegularCapacity.Obstruction
end
