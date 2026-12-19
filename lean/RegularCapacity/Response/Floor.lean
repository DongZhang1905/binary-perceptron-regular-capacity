import RegularCapacity.Response.Splice

/-!
# Stability under truncated terminal obstacles
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Response

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}

variable {p : Paths → ℝ}

theorem Shape.floor (hp : Shape p) (n : ℕ) :
    Shape (fun x => max (p x) (min (n : ℝ) (-x 1))) := by
  obtain ⟨C,hC,hb⟩ := hp.bounded
  refine ⟨hp.measurable.max (measurable_const.min (measurable_pi_apply 1).neg),
    ⟨C+n,by positivity,?_⟩,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_le]
    have hv := abs_le.mp (show |p x| ≤ C from hb x)
    constructor
    · exact le_max_of_le_left (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_of_left_le (by linarith))
  intro x y h
  obtain ⟨hl,hu⟩ := hp.slope x y h
  have he := h.nonneg 1
  constructor
  · exact sub_nonneg.2 (max_le_max (sub_nonneg.1 hl)
      (min_le_min le_rfl (neg_le_neg (sub_nonneg.1 he))))
  have he' : min (n:ℝ) (-x 1) - min (n:ℝ) (-y 1) ≤ y 1-x 1 := by
    rcases le_total (n:ℝ) (-y 1) with h'|h'
    · rw [min_eq_left h']
      linarith [min_le_left (n:ℝ) (-x 1)]
    rw [min_eq_right h']
    linarith [min_le_right (n:ℝ) (-x 1)]
  rw [sub_le_iff_le_add,add_max]
  exact max_le_max (sub_le_iff_le_add.1 hu) (sub_le_iff_le_add.1 he')

def obstacle (n : ℕ) := Lp.const 2 μ (n : ℝ) ⊓ -endpoint H

theorem obstacle_ae (n : ℕ) :
    ⇑(obstacle H n) =ᵐ[μ] fun ω => min (n : ℝ) (-endpoint H ω) := by
  filter_upwards [Lp.coeFn_inf (Lp.const 2 μ (n : ℝ)) (-endpoint H),
    Lp.coeFn_const 2 μ (n : ℝ),Lp.coeFn_neg (endpoint H)] with ω he hn hz
  simp only [obstacle,he,Pi.inf_apply,hn,Function.const_apply,hz,Pi.neg_apply]

theorem truncate (hD : D ∈ admissible H) (n : ℕ) :
    D ⊔ obstacle H n ∈ admissible H := by
  refine lift_simple H (f := fun d => d ⊔ obstacle H n)
    (continuous_id.sup continuous_const) ?_ hD
  rintro d ⟨p,hp,hd⟩
  refine ⟨_,hp.floor n,?_⟩
  filter_upwards [hd,Lp.coeFn_sup d (obstacle H n),obstacle_ae H n,
    (endpoint_ae H).trans (obs_eq H 1)] with ω he hy hn hz
  simp only [hy,Pi.sup_apply,he,hn,hz,Function.comp_apply,sample]

theorem distance (d : Lp ℝ 2 μ) (h : ∀ᵐ ω ∂μ, 0 ≤ endpoint H ω + D ω) (n : ℕ) :
    ‖D - (d ⊔ obstacle H n)‖ ≤ ‖D - d‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h,Lp.coeFn_sub D (d ⊔ obstacle H n),Lp.coeFn_sub D d,
    Lp.coeFn_sup d (obstacle H n),obstacle_ae H n] with ω hw hy hd hs hn
  simp only [hy,hd,Pi.sub_apply,hs,Pi.sup_apply,Real.norm_eq_abs]
  change |D ω - max (d ω) (obstacle H n ω)| ≤ _
  rcases le_total (obstacle H n ω) (d ω) with he|he
  · rw [max_eq_left he]
  have ho : obstacle H n ω ≤ D ω := by rw [hn]; exact min_le_of_right_le (by linarith)
  rw [max_eq_right he,abs_of_nonneg (sub_nonneg.mpr ho),
    abs_of_nonneg (sub_nonneg.mpr (he.trans ho))]
  exact sub_le_sub_left he _

theorem terminal (h : ∀ n : ℕ, D ⊔ obstacle H n = D) :
    ∀ᵐ ω ∂μ, 0 ≤ endpoint H ω + D ω := by
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, min (n:ℝ) (-endpoint H ω) ≤ D ω := by
    have he := Lp.coeFn_sup D (obstacle H n)
    rw [h] at he
    filter_upwards [he,obstacle_ae H n] with ω hw hn
    rw [← hn]
    exact le_sup_right.trans hw.ge
  filter_upwards [ae_all_iff.2 hb] with ω hw
  obtain ⟨n,hn⟩ := exists_nat_gt (-endpoint H ω)
  specialize hw n
  rw [min_eq_right hn.le] at hw
  linarith

end RegularCapacity.Response
end
