import RegularCapacity.Guard.Samples

/-!
# A compact smoothing of the positive part
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spline

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard
open scoped Real
variable {x y a b c M K δ : ℝ} {f g : ℝ → ℝ} {k p q : ℕ} {s : Side}

theorem expand (x y : ℝ) : ∃ c : ℝ, |c| ≤ 1 ∧
    hinge (x+y)^3 = hinge x^3 + (3*hinge x^2)*y + (3*hinge x)*y^2 + c*y^3 := by
  rcases le_total x 0 with hx|hx
  · rw [show hinge x = 0 from max_eq_right hx]
    rcases le_total (x+y) 0 with h|h
    · exact ⟨0,by norm_num,by simp [hinge,max_eq_right h]⟩
    rw [hinge,max_eq_left h]
    by_cases hy : y = 0
    · have : x = 0 := by linarith
      exact ⟨0,by norm_num,by simp [this,hy]⟩
    have hy' : 0 < y := lt_of_le_of_ne (by linarith : 0 ≤ y) (Ne.symm hy)
    refine ⟨((x+y)/y)^3,?_,?_⟩
    · have h₁ := div_nonneg h hy'.le
      have h₂ : (x+y)/y ≤ 1 := (div_le_one hy').mpr (by linarith)
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ h₁ h₂
    rw [← mul_pow,div_mul_cancel₀ _ hy]
    ring
  rw [show hinge x = x from max_eq_left hx]
  rcases le_total 0 (x+y) with h|h
  · exact ⟨1,by norm_num,by rw [hinge,max_eq_left h]; ring⟩
  rw [hinge,max_eq_right h]
  by_cases hy : y = 0
  · have : x = 0 := by linarith
    exact ⟨0,by norm_num,by simp [this,hy]⟩
  have hy' : y < 0 := lt_of_le_of_ne (by linarith : y ≤ 0) hy
  have h₁ := div_nonneg_of_nonpos h hy'.le
  have h₂ : (x+y)/y ≤ 1 := (div_le_one_of_neg hy').mpr (by linarith)
  refine ⟨1-((x+y)/y)^3,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith [pow_le_one₀ h₁ h₂ (n := 3)],by
      linarith [pow_nonneg h₁ 3]⟩
  rw [sub_mul,← mul_pow,div_mul_cancel₀ _ hy]
  ring

def patch (x : ℝ) := (hinge (x+1)^3 - 2*hinge x^3 + hinge (x-1)^3)/6

def slope (x : ℝ) := (hinge (x+1)^2 - 2*hinge x^2 + hinge (x-1)^2)/2

def bend (x : ℝ) := (hinge (x+1) - 2*hinge x + hinge (x-1))/2

theorem left (hx : x ≤ -1) : patch x = 0 ∧ slope x = 0 ∧ bend x = 0 := by
  simp [patch,slope,bend,hinge,max_eq_right (show x+1 ≤ 0 by linarith),
    max_eq_right (show x ≤ 0 by linarith),max_eq_right (show x-1 ≤ 0 by linarith)]

theorem right (hx : 1 ≤ x) : patch x = x ∧ slope x = 1 ∧ bend x = 0 := by
  simp only [patch,slope,bend,hinge,max_eq_left (show 0 ≤ x+1 by linarith),
    max_eq_left (show 0 ≤ x by linarith),max_eq_left (show 0 ≤ x-1 by linarith)]
  constructor
  · ring
  constructor <;> ring

theorem middle_neg (hl : -1 ≤ x) (hr : x ≤ 0) : patch x = (1+x)^3/6 ∧
    slope x = (1+x)^2/2 ∧ bend x = (1+x)/2 := by
  simp only [patch,slope,bend,hinge,max_eq_left (show 0 ≤ x+1 by linarith),
    max_eq_right hr,max_eq_right (show x-1 ≤ 0 by linarith)]
  constructor
  · ring
  constructor <;> ring

theorem middle_pos (hl : 0 ≤ x) (hr : x ≤ 1) : patch x = x+(1-x)^3/6 ∧
    slope x = 1-(1-x)^2/2 ∧ bend x = (1-x)/2 := by
  simp only [patch,slope,bend,hinge,max_eq_left (show 0 ≤ x+1 by linarith),
    max_eq_left hl,max_eq_right (show x-1 ≤ 0 by linarith)]
  constructor
  · ring
  constructor <;> ring

end RegularCapacity.Spline
end

/-!
# The smoothing has uniformly bounded first and second coefficients
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spline

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard
open scoped Real
variable {x y a b c M K δ : ℝ} {f g : ℝ → ℝ} {k p q : ℕ} {s : Side}

theorem estimate (x : ℝ) :
    hinge x ≤ patch x ∧ patch x ≤ hinge x+1/6 ∧
    |slope x| ≤ 1 ∧ |bend x| ≤ 1 := by
  rcases le_total x (-1) with h|h
  · obtain ⟨ha,hb,hc⟩ := left h
    rw [ha,hb,hc,hinge,max_eq_right (by linarith)]
    norm_num
  rcases le_total x 0 with h'|h'
  · obtain ⟨ha,hb,hc⟩ := middle_neg h h'
    rw [ha,hb,hc,hinge,max_eq_right h',abs_le,abs_le]
    have hn : 0 ≤ 1+x := by linarith
    have hl : 1+x ≤ 1 := by linarith
    have hs : (1+x)^2 ≤ 1 := pow_le_one₀ hn hl
    have ht : (1+x)^3 ≤ 1 := pow_le_one₀ hn hl
    have hu := pow_nonneg hn 3
    have hv := sq_nonneg (1+x)
    constructor
    · positivity
    exact ⟨by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rcases le_total x 1 with h''|h''
  · obtain ⟨ha,hb,hc⟩ := middle_pos h' h''
    rw [ha,hb,hc,hinge,max_eq_left h',abs_le,abs_le]
    have hn : 0 ≤ 1-x := by linarith
    have hl : 1-x ≤ 1 := by linarith
    have hs : (1-x)^2 ≤ 1 := pow_le_one₀ hn hl
    have ht : (1-x)^3 ≤ 1 := pow_le_one₀ hn hl
    have hu := pow_nonneg hn 3
    have hv := sq_nonneg (1-x)
    exact ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨ha,hb,hc⟩ := right h''
  rw [ha,hb,hc,hinge,max_eq_left h']
  norm_num

theorem square_one (hx : |x| ≤ 1) : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem smooth : Smooth patch 1 := by
  refine ⟨zero_le_one,fun x =>
    ⟨slope x,bend x,square_one (estimate x).2.2.1,square_one (estimate x).2.2.2,fun y => ?_⟩⟩
  obtain ⟨u,hu,he⟩ := expand (x+1) y
  obtain ⟨v,hv,hf⟩ := expand x y
  obtain ⟨w,hw,hg⟩ := expand (x-1) y
  refine ⟨(u-2*v+w)/6,square_one ?_,?_⟩
  · rw [abs_le] at hu hv hw ⊢
    constructor <;> linarith
  unfold patch slope bend
  rw [show x+y+1 = x+1+y by ring,show x+y-1 = x-1+y by ring,he,hf,hg]
  ring

theorem continuous_patch : Continuous patch := by
  unfold patch hinge
  fun_prop

end RegularCapacity.Spline
end
