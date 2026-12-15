import RegularCapacity.Flow.Mean

/-!
# Differentiating the state law at every interior time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

def average (f : ℝ → ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  ∫ g, p (position f t g) ∂normal
def generator (f : ℝ → ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  ∫ g, p (position f t g) * diffusion f t g^2 ∂normal

theorem Payoff.equation (h : Payoff f) (ht : t ∈ Ioo (0:ℝ) 1) (T : Test) :
    HasDerivAt (average f T.f) (generator f T.dd t / 2) t := by
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  let d := min t (1-t)/2
  have hpos : 0 < min t (1-t) := lt_min ht.1 (sub_pos.mpr ht.2)
  have hd : 0 < d := half_pos hpos
  have hl := (half_lt_self hpos).trans_le (min_le_left t (1-t))
  have hr := (half_lt_self hpos).trans_le (min_le_right t (1-t))
  have hs : Ioo d (1-d) ∈ 𝓝 t := Ioo_mem_nhds hl (by unfold d; linarith)
  have time {s} (h' : s ∈ Ioo d (1-d)) : s ∈ Ioo (0:ℝ) 1 :=
    ⟨hd.trans h'.1,h'.2.trans (sub_lt_self 1 hd)⟩
  let p := fun s g => T.f (position f s g)
  let q := fun s g => T.d (position f s g)*velocity f s g
  have hc {s} (h' : s ∈ Ico (0:ℝ) 1) : Continuous (p s) := T.cont.comp (h.fixed h').1
  obtain ⟨K,hk,hb⟩ := within (continuous_d T)
  obtain ⟨C,_,he⟩ := h.test_bound ht' T.cont
  have hi : Integrable (p t) normal := integ (hc ht').measurable he
  obtain ⟨h₀,h₁,h₂,_⟩ := h.fixed ht'
  have hq : Continuous (q t) :=
    ((continuous_d T).comp h₀).mul
      (((h₁.mul continuous_id).div_const _).sub (h₂.div_const _))
  have him : Integrable (fun g => K*((2/d)*‖g‖/(2*√d)+(2/d)/2)) normal :=
    (((Smoothing.first.norm.const_mul (2/d)).div_const (2*√d)).add
      (integrable_const ((2/d)/2))).const_mul K
  have hn : generator f T.dd t / 2 = ∫ g, q t g ∂normal := (h.mean_velocity ht T).symm
  rw [hn]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := p) (F' := q)
    hs ((eventually_mem_set.mpr hs).mono fun s hx => (hc ⟨(time hx).1.le,(time hx).2⟩).aestronglyMeasurable)
    hi hq.aestronglyMeasurable (Eventually.of_forall fun g s hx => ?_) him
    (Eventually.of_forall fun g s hx => ?_)).2
  · simp only [q,norm_mul]
    exact mul_le_mul (hb _ (h.state (time hx).2 g))
      (h.velocity_bound hd hx.1.le (by linarith [hx.2]) g) (norm_nonneg _) hk
  exact (T.first _).comp s (h.time (time hx) g)

end RegularCapacity.Flow
end
