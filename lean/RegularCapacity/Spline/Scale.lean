import RegularCapacity.Spline.Cubic

/-!
# Changes of scale and a uniform approximation to the hinge
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spline

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard
open scoped Real
variable {x y a b c M K δ : ℝ} {f g : ℝ → ℝ} {k p q : ℕ} {s : Side}

theorem affine (hf : Smooth f M) (a b c : ℝ) :
    Smooth (fun x => c*f (a*x+b)) (c^2*(a^2+a^4+a^6)*M) := by
  have hn := hf.nonneg
  refine ⟨by positivity,fun x => ?_⟩
  obtain ⟨u,v,hu,hv,hw⟩ := hf.expansion (a*x+b)
  refine ⟨c*a*u,c*a^2*v,?_,?_,fun y => ?_⟩
  · rw [mul_pow,mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith only [show 0 ≤ a^4 by positivity,show 0 ≤ a^6 by positivity]) (sq_nonneg _))
      hu (sq_nonneg _) (by positivity)
  · rw [mul_pow,mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by rfl]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg a,show 0 ≤ a^6 by positivity]) (sq_nonneg _))
      hv (sq_nonneg _) (by positivity)
  obtain ⟨w,hw',he⟩ := hw (a*y)
  refine ⟨c*a^3*w,?_,?_⟩
  · rw [mul_pow,mul_pow,← pow_mul,show (3:ℕ)*2 = 6 by rfl]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg a,show 0 ≤ a^4 by positivity]) (sq_nonneg _))
      hw' (sq_nonneg _) (by positivity)
  rw [show a*(x+y)+b = a*x+b+a*y by ring,he]
  ring

theorem difference (hf : Smooth f M) (hg : Smooth g K) :
    Smooth (fun x => f x-g x) (2*M+2*K) := by
  have hn := hf.nonneg
  have hk := hg.nonneg
  have hl {u v : ℝ} (hu : u^2 ≤ M) (hv : v^2 ≤ K) :
      (u-v)^2 ≤ 2*M+2*K := by nlinarith only [hu,hv,sq_nonneg (u+v)]
  refine ⟨by positivity,fun x => ?_⟩
  obtain ⟨u,v,hu,hv,hw⟩ := hf.expansion x
  obtain ⟨p,q,hp,hq,hr⟩ := hg.expansion x
  refine ⟨u-p,v-q,hl hu hp,hl hv hq,fun y => ?_⟩
  obtain ⟨w,hw',he⟩ := hw y
  obtain ⟨r,hr',hd⟩ := hr y
  refine ⟨w-r,hl hw' hr',?_⟩
  rw [he,hd]
  ring

def soft (δ x : ℝ) := δ * patch (δ⁻¹*x)

theorem soft_cont (δ : ℝ) : Continuous (soft δ) :=
  continuous_const.mul (continuous_patch.comp (continuous_const.mul continuous_id))

theorem soft_smooth (δ : ℝ) : ∃ M, Smooth (soft δ) M := by
  have hx := affine smooth δ⁻¹ 0 δ
  simp only [add_zero] at hx
  exact ⟨_,hx⟩

theorem soft_close (hδ : 0 < δ) (x : ℝ) : |soft δ x - hinge x| ≤ δ := by
  have h₁ := mul_le_mul_of_nonneg_left (estimate (δ⁻¹*x)).1 hδ.le
  have h₂ := mul_le_mul_of_nonneg_left (estimate (δ⁻¹*x)).2.1 hδ.le
  have ht : δ * hinge (δ⁻¹*x) = hinge x := by
    rw [hinge,mul_max_of_nonneg _ _ hδ.le,mul_inv_cancel_left₀ hδ.ne',mul_zero,hinge]
  rw [ht] at h₁
  rw [mul_add,ht] at h₂
  rw [soft,abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

theorem soft_near (hδ : 0 < δ) (hu : δ ≤ 1) : Near (soft δ) :=
  fun x => (soft_close hδ x).trans hu

end RegularCapacity.Spline
end

/-!
# A smooth test separating two positive error thresholds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spline

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard
open scoped Real
variable {x y a b c M K δ : ℝ} {f g : ℝ → ℝ} {k p q : ℕ} {s : Side}

def ramp (x : ℝ) := patch x-patch (x-2)

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := by
  rcases le_total x 1 with h|h
  · rw [ramp,(left (show x-2 ≤ -1 by linarith)).1,sub_zero]
    exact (le_max_right _ _).trans (estimate x).1
  rw [ramp,(right h).1,sub_nonneg]
  exact (estimate _).2.1.trans (by
    rw [hinge,← le_sub_iff_add_le]; exact max_le (by linarith) (by linarith))

theorem ramp_upper (x : ℝ) : ramp x ≤ 4 := by
  have h : hinge x ≤ hinge (x-2)+2 := by
    rw [hinge,hinge]
    exact max_le (by linarith [le_max_left (x-2) 0]) (by linarith [le_max_right (x-2) 0])
  unfold ramp
  linarith only [h,(estimate x).2.1,(estimate (x-2)).1]

theorem ramp_smooth : ∃ M, Smooth ramp M := by
  have hh := affine smooth 1 (-2) 1
  simp only [one_mul,← sub_eq_add_neg] at hh
  exact ⟨_,difference smooth hh⟩

def test (δ x : ℝ) := (1/4) * ramp ((2/δ^2)*x + (-3))

theorem test_smooth (δ : ℝ) : ∃ M, Smooth (test δ) M := by
  obtain ⟨K,hK⟩ := ramp_smooth
  exact ⟨_,affine hK (2/δ^2) (-3) (1/4)⟩

theorem test_cont (δ : ℝ) : Continuous (test δ) := by
  have hh := continuous_patch
  unfold test ramp
  fun_prop

theorem test_mem (δ x : ℝ) : test δ x ∈ Icc (0:ℝ) 1 := by
  rw [test,mem_Icc]
  exact ⟨mul_nonneg (by norm_num) (ramp_nonneg _),by
    linarith only [ramp_upper ((2/δ^2)*x + (-3))]⟩

theorem test_zero (hδ : 0 < δ) (hx : x ≤ δ^2) : test δ x = 0 := by
  have hl : (2/δ^2)*x+(-3) ≤ -1 := by
    have ht := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/δ^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  rw [test,ramp,(left hl).1,(left (show (2/δ^2)*x+(-3)-2 ≤ -1 by linarith)).1]
  ring

theorem test_half (hδ : 0 < δ) (hx : (2*δ)^2 ≤ x) : test δ x = 1/2 := by
  have hl : 3 ≤ (2/δ^2)*x+(-3) := by
    have ht := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/δ^2 by positivity)
    rw [mul_pow,mul_left_comm,div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  rw [test,ramp,(right (show 1 ≤ (2/δ^2)*x+(-3) by linarith)).1,
    (right (show 1 ≤ (2/δ^2)*x+(-3)-2 by linarith)).1]
  ring

end RegularCapacity.Spline
end
