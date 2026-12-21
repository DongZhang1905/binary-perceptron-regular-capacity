import RegularCapacity.WeakDerivative.Test

/-!
# A function with vanishing derivative that is monotone minus continuous is constant everywhere
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.WeakDerivative

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped ContDiff
variable {f g p F : ℝ → ℝ} {a b l r x y u v c : ℝ}

theorem upper (hi : IntervalIntegrable F volume a b) (hlr : l < r)
    (ha : a ≤ l) (hb : r ≤ b) (he : ∀ t ∈ Icc l r, F t ≤ c) :
    average F a b l r ≤ c := by
  have h := intervalIntegral.integral_mono_on (ha.trans (hlr.le.trans hb))
    (hi.mul_continuousOn (deriv_cont l r).continuousOn)
    (((deriv_cont l r).intervalIntegrable _ _).const_mul c) (by
      intro t _
      by_cases ht : t ∈ Icc l r
      · exact mul_le_mul_of_nonneg_right (he t ht) (pos hlr t)
      simp only [outside hlr ht,mul_zero,le_refl])
  rwa [intervalIntegral.integral_const_mul,mass hlr ha hb,mul_one] at h

theorem lower (hi : IntervalIntegrable F volume a b) (hlr : l < r)
    (ha : a ≤ l) (hb : r ≤ b) (he : ∀ t ∈ Icc l r, c ≤ F t) :
    c ≤ average F a b l r := by
  have h := intervalIntegral.integral_mono_on (ha.trans (hlr.le.trans hb))
    (((deriv_cont l r).intervalIntegrable _ _).const_mul c)
    (hi.mul_continuousOn (deriv_cont l r).continuousOn) (by
      intro t _
      by_cases ht : t ∈ Icc l r
      · exact mul_le_mul_of_nonneg_right (he t ht) (pos hlr t)
      simp only [outside hlr ht,mul_zero,le_refl])
  rwa [intervalIntegral.integral_const_mul,mass hlr ha hb,mul_one] at h

theorem below (hf : Monotone f) (hg : Continuous g) (hc : f x - g x < c) :
    ∃ l < x, ∀ t ∈ Icc l x, (f-g) t ≤ c := by
  have hm : {t | f x - g t < c} ∈ 𝓝 x :=
    (continuous_const.sub hg).continuousAt (gt_mem_nhds hc)
  obtain ⟨l,r,hx,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨u,hl,hu⟩ := exists_between hx.1
  refine ⟨u,hu,fun t ht => ?_⟩
  have h : f x - g t < c := he ⟨hl.trans_le ht.1,ht.2.trans_lt hx.2⟩
  exact (sub_le_sub (hf ht.2) le_rfl).trans h.le

theorem above (hf : Monotone f) (hg : Continuous g) (hc : c < f y - g y) :
    ∃ r > y, ∀ t ∈ Icc y r, c ≤ (f-g) t := by
  have hm : {t | c < f y - g t} ∈ 𝓝 y :=
    (continuous_const.sub hg).continuousAt (lt_mem_nhds hc)
  obtain ⟨l,r,hy,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨v,hv,hr⟩ := exists_between hy.2
  refine ⟨v,hv,fun t ht => ?_⟩
  have h : c < f y - g t := he ⟨hy.1.trans_le ht.1,ht.2.trans_lt hr⟩
  exact h.le.trans (sub_le_sub (hf ht.1) le_rfl)

theorem compare (hf : Monotone f) (hg : Continuous g)
    (hz : IsWeak (f-g) (fun _ => 0)) (hi : ∀ a b, IntervalIntegrable (f-g) volume a b)
    (x y : ℝ) : (f-g) y ≤ (f-g) x := by
  by_contra! hh
  obtain ⟨c,hx,hc⟩ := exists_between hh
  obtain ⟨d,hd,hy⟩ := exists_between hc
  obtain ⟨l,hl,hl'⟩ := below (x := x) hf hg hx
  obtain ⟨r,hr,hr'⟩ := above (y := y) hf hg hy
  have hi' := hi (min l y) (max x r)
  have he := same hz hi' (min_le_left _ _) hl (le_max_left _ _)
    (min_le_right _ _) hr (le_max_right _ _)
  have hu := upper hi' hl (min_le_left _ _) (le_max_left _ _) hl'
  rw [he] at hu
  exact hd.not_ge ((lower hi' hr (min_le_right _ _) (le_max_right _ _) hr').trans hu)

end RegularCapacity.WeakDerivative
end
