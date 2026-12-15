import RegularCapacity.Bridge.Payoff

/-!
# Projecting a pair of corrections onto the slope constraints
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
variable {x y z a b c d : ℝ}

/-- For a fixed common future, admissible differences between the
corrections at x and y lie between 0 and y-x. -/
def slope (x y a b : ℝ) : Prop :=
  min 0 (y-x) ≤ a-b ∧ a-b ≤ max 0 (y-x)

def clip (x y z : ℝ) := min (max 0 (y-x)) (max (min 0 (y-x)) z)

def adjust (x y a b : ℝ) := (a+b+clip x y (a-b))/2

theorem clip_le (x y z : ℝ) : min 0 (y-x) ≤ clip x y z ∧ clip x y z ≤ max 0 (y-x) := by
  unfold clip
  exact ⟨le_min ((min_le_left _ _).trans (le_max_left _ _)) (le_max_left _ _),min_le_left _ _⟩

theorem neg_clip (x y z : ℝ) : clip y x (-z) = -clip x y z := by
  unfold clip
  grind

theorem clip_zero (x y : ℝ) : clip x y 0 = 0 := by
  unfold clip
  grind

theorem clip_contract (x y z a : ℝ) : |clip x y z-clip x y a| ≤ |z-a| := by
  rw [abs_le]
  have hh := le_abs_self (z-a)
  have hn := neg_le_abs (z-a)
  unfold clip
  grind

theorem adjust_sum (x y a b : ℝ) : adjust x y a b + adjust y x b a = a+b := by
  unfold adjust
  rw [show b-a = -(a-b) by ring,neg_clip]; ring

theorem adjust_diff (x y a b : ℝ) : adjust x y a b - adjust y x b a = clip x y (a-b) := by
  unfold adjust
  rw [show b-a = -(a-b) by ring,neg_clip]; ring

theorem adjusted (x y a b : ℝ) : slope x y (adjust x y a b) (adjust y x b a) := by
  rw [slope,adjust_diff]
  exact clip_le _ _ _

theorem adjust_zero (x y : ℝ) : adjust x y 0 0 = 0 := by simp [adjust,clip_zero]

theorem feasible (ha : 0 ≤ x+z+a) (hb : 0 ≤ y+z+b) : 0 ≤ x+z+adjust x y a b := by
  unfold adjust clip
  grind

theorem contract (x y a b c d : ℝ) :
    (adjust x y a b-adjust x y c d)^2+(adjust y x b a-adjust y x d c)^2 ≤
      (a-c)^2+(b-d)^2 := by
  have h := sq_le_sq.mpr (clip_contract x y (a-b) (c-d))
  rw [← adjust_diff,← adjust_diff] at h
  have h' := congrArg (fun z : ℝ => z^2)
    (congrArg₂ (· - ·) (adjust_sum x y a b) (adjust_sum x y c d))
  linarith only [h,h']

theorem norm_drop (x y a b : ℝ) :
    adjust x y a b ^ 2 + adjust y x b a ^ 2 +
      (adjust x y a b-a)^2 + (adjust y x b a-b)^2 ≤ a^2+b^2 := by
  have ht : 0 ≤ clip x y (a-b)*((a-b)-clip x y (a-b)) := by
    apply mul_nonneg_iff.mpr
    unfold clip
    grind
  rw [← adjust_diff] at ht
  have he : adjust y x b a = a+b-adjust x y a b := by linarith [adjust_sum x y a b]
  rw [he] at ht ⊢
  linarith only [ht]

end RegularCapacity.Polarization
end
