import RegularCapacity.Truncated.Forward

/-!
# Testing a trial load at a fixed score tolerance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalScan

open MeasureTheory Filter Topology Set
open RationalGrid Truncated
open scoped Real
variable {m i j k : ℕ} {b a : ℝ}

def error (m : ℕ) := 1/(m:ℝ)^9
def loss (m : ℕ) := 24/(m:ℝ)^4
def factor (m : ℕ) := (ratio m)^4 * (1-loss m)^2 / (1+2/(m:ℝ))^2
def lower (m : ℕ) (b : ℝ) := factor m * b^2
def upper (m : ℕ) (b : ℝ) := (b+1/(2*(m:ℝ)))^2

def Accurate (hm : 16 ≤ m) (b a : ℝ) := |a - test hm b| ≤ error m

theorem passes (hm : 16 ≤ m) (hb : b ∈ Icc (0:ℝ) 2) (h : 1/2 ≤ b ∨ 32 ≤ m)
    (hscore : Accurate hm b a) (ha : b^2 ≤ Canonical.value) : a ≤ 5/(m:ℝ)^9 := by
  rw [Accurate,error] at hscore
  have hu := true_trial hm hb ha h
  rw [div_eq_mul_inv] at hu hscore ⊢
  linarith only [(abs_le.mp hscore).2,hu]

theorem small_loss (hm : 16 ≤ m) : loss m ≤ 1/(m:ℝ) := by
  have hp := pos hm
  rw [loss,div_le_div_iff₀ (by positivity) hp]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) (Protection.size hm) 3
  rw [show (4:ℕ) = 3+1 from rfl,pow_succ,one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hp.le

theorem loss_eq (hm : 16 ≤ m) : 4*(m:ℝ)^5 * (6/(m:ℝ)^9) = loss m := by
  have := pos hm
  unfold loss
  field_simp
  ring

end RegularCapacity.RationalScan
end

/-!
# The endpoint recovered from any passing trial
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalScan

open MeasureTheory Filter Topology Set
open RationalGrid Truncated
open scoped Real
variable {m i j k : ℕ} {b a : ℝ}

theorem denom (hm : 16 ≤ m) :
    (ratio m)^4 / (1+2/(m:ℝ))^2 * RationalGrid.value hm ≤ Canonical.value := by
  have hh := (enclosure hm).1
  rw [Exact.equality] at hh
  refine le_trans ?_ hh
  have h0 := pos hm
  have hp : 0 ≤ RationalGrid.value hm := (GridGame.grid_pos _).le
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) ?_) hp
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (div_le_div_of_nonneg_right (by norm_num : √2 ≤ 2) h0.le)) 2

theorem passing_lower (hm : 16 ≤ m) (hb : 0 ≤ b) (hscore : Accurate hm b a)
    (hpass : a ≤ 5/(m:ℝ)^9) : lower m b ≤ Canonical.value := by
  have h : test hm b ≤ 6/(m:ℝ)^9 := by
    rw [Accurate,error] at hscore
    rw [div_eq_mul_inv] at hpass hscore ⊢
    linarith only [(abs_le.mp hscore).1,hpass]
  have hh : 4*(m:ℝ)^5 * (6/(m:ℝ)^9) ≤ 1 := by
    rw [loss_eq hm]
    exact (small_loss hm).trans ((div_le_one (pos hm)).mpr (by linarith [Protection.size hm]))
  have hu := quantitative hm hb (by positivity) (by positivity) hh h
  rw [loss_eq hm] at hu
  refine le_trans ?_ (denom hm)
  calc
    lower m b = (ratio m)^4 / (1+2/(m:ℝ))^2 * ((1-loss m)^2*b^2) := by
      unfold lower factor
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

end RegularCapacity.RationalScan
end

/-!
# Explicit inverse-linear width of the rational enclosure
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalScan

open MeasureTheory Filter Topology Set
open RationalGrid Truncated
open scoped Real
variable {m i j k : ℕ} {b a : ℝ}

theorem square_loss {x : ℝ} (_hx : 0 ≤ x) (hu : x ≤ 1) : 1-x^2 ≤ 2*(1-x) := by
  calc
    _ = (1+x)*(1-x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hu]) (sub_nonneg.mpr hu)

theorem prod_loss {x y : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    1-x*y ≤ (1-x)+(1-y) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy)]

theorem factor_bound (hm : 16 ≤ m) : 1-factor m ≤ 10/(m:ℝ) := by
  let x := ratio m
  let y := 1-loss m
  let z := (1+2/(m:ℝ))⁻¹
  have hp := pos hm
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨(RationalGrid.range hm).1.le,(RationalGrid.range hm).2.le⟩
  have hy : y ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((small_loss hm).trans
      ((div_le_one hp).mpr (by linarith [Protection.size hm]))),sub_le_self _ (by unfold loss; positivity)⟩
  have hz : z ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold z; positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩
  have hxx : x^2 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hyy : y^2 ≤ 1 := pow_le_one₀ hy.1 hy.2
  have hzz : z^2 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hu : 1-z ≤ 2/(m:ℝ) := by
    rw [sub_le_comm]
    unfold z
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2/(m:ℝ))]
  have hx' : 1-x^4 ≤ 4/(m:ℝ) := by
    have he : 1-x = 1/(m:ℝ) := by unfold x ratio;ring
    rw [show x^4 = (x^2)^2 by ring]
    rw [div_eq_mul_inv] at he ⊢
    linarith only [he,square_loss hx.1 hx.2,square_loss (sq_nonneg x) hxx]
  have hy' : 1-y^2 ≤ 2/(m:ℝ) := by
    have he : 1-y ≤ 1/(m:ℝ) := by rw [show 1-y = loss m by unfold y;ring];exact small_loss hm
    rw [div_eq_mul_inv] at he ⊢
    linarith only [he,square_loss hy.1 hy.2]
  have hz' : 1-z^2 ≤ 4/(m:ℝ) := by
    rw [div_eq_mul_inv] at hu ⊢
    linarith only [hu,square_loss hz.1 hz.2]
  have he : factor m = x^4 * (y^2*z^2) := by
    rw [factor,div_eq_mul_inv,← inv_pow,mul_assoc]
  rw [he]
  rw [div_eq_mul_inv] at hx' hy' hz' ⊢
  linarith only [prod_loss (sq_nonneg y) hyy hzz,
    prod_loss (pow_nonneg hx.1 4) (pow_le_one₀ hx.1 hx.2)
      ((mul_le_of_le_one_left (sq_nonneg z) hyy).trans hzz),hx',hy',hz']

theorem width (hm : 16 ≤ m) (hb : b ∈ Icc (0:ℝ) 2) :
    upper m b - lower m b ≤ 64/(m:ℝ) := by
  have hh := Protection.size hm
  have hp := pos hm
  have h : b^2 ≤ 4 := by nlinarith [hb.1,hb.2]
  have he : (1-factor m)*b^2 ≤ 10/(m:ℝ)*4 :=
    mul_le_mul (factor_bound hm) h (sq_nonneg _) (by positivity)
  have hd : 1/(2*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hu : upper m b - b^2 ≤ 5 * (1/(2*(m:ℝ))) := calc
    _ = (2*b+1/(2*(m:ℝ))) * (1/(2*(m:ℝ))) := by unfold upper;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hb.2]) (by positivity)
  have hv : 5*(1/(2*(m:ℝ))) + 10/(m:ℝ)*4 ≤ 64/(m:ℝ) := by
    field_simp
    norm_num
  unfold lower
  linarith only [he,hu,hv]

end RegularCapacity.RationalScan
end
