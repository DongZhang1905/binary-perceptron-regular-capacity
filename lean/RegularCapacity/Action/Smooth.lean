import RegularCapacity.Action.MultiplierStep
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Linear growth and bounds from scalar derivatives
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}

theorem cont_d (T : Test) : Continuous T.d :=
  continuous_iff_continuousAt.mpr fun y => (T.second y).continuousAt

theorem chord {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (x y : ℝ) :
    ∃ z ∈ uIcc x y, f y-f x = g z*(y-x) := by
  have aux {a b : ℝ} (hab : a < b) : ∃ z ∈ Icc a b, f b-f a = g z*(b-a) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hab
      (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn (fun t _ => h t)
    exact ⟨z,Ioo_subset_Icc_self hz,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · rw [uIcc_of_le hxy.le]; exact aux hxy
  · subst y; exact ⟨x,left_mem_uIcc,by simp⟩
  rw [uIcc_of_ge hxy.le]
  obtain ⟨z,hz,he⟩ := aux hxy
  exact ⟨z,hz,by linarith only [he]⟩

theorem slope_bound (h : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, |g x| ≤ C) (x y : ℝ) :
    |f y-f x| ≤ C*|y-x| := by
  obtain ⟨z,_,e⟩ := chord h x y
  rw [e,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)

theorem linear_growth (T : Test) (h : |T.f 0| ≤ C) (hg : ∀ x, |T.d x| ≤ C)
    (hh : ∀ x, |T.dd x| ≤ C) : Growth T C := by
  refine ⟨(abs_nonneg _).trans h,fun y => ?_,hg,hh⟩
  have hd := slope_bound T.first hg 0 y
  rw [sub_zero] at hd
  linarith only [h,hd,abs_sub_abs_le_abs_sub (T.f y) (T.f 0)]

theorem regular_of_bounds (T : Test) (hg : ∀ x, |T.d x| ≤ C)
    (hk : 0 ≤ K) (hh : ∀ x, T.dd x ∈ Icc 0 K) : Regular T K := by
  let B := max (max C K) |T.f 0|
  have hg' : ∀ x, |T.d x| ≤ B := fun x => (hg x).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hh' : ∀ x, |T.dd x| ≤ B := fun x =>
    (abs_of_nonneg (hh x).1).le.trans ((hh x).2.trans ((le_max_right _ _).trans (le_max_left _ _)))
  exact ⟨⟨B,linear_growth T (le_max_right _ _) hg' hh'⟩,hk,hh⟩

theorem Regular.dd (h : Regular T K) (x : ℝ) : T.dd x ∈ Icc 0 K := h.2.2 x

theorem Regular.nonneg (h : Regular T K) : 0 ≤ K := h.2.1

end RegularCapacity.Action
end

/-!
# Inverting the scalar stationarity equation for signed quadratic regularization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}

def gradient (T : Test) (r x : ℝ) := x+r*T.d x

def arg (T : Test) (r : ℝ) : ℝ → ℝ := Function.invFun (gradient T r)

theorem gradient_deriv (T : Test) (r x : ℝ) :
    HasDerivAt (gradient T r) (1+r*T.dd x) x :=
  (hasDerivAt_id x).add ((T.second x).const_mul r)

theorem slope_min (h : Regular T K) (x r : ℝ) :
    min 1 (1+r*K) ≤ 1+r*T.dd x := by
  rcases le_total 0 r with hr|hr
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hr (h.dd x).1))
  exact (min_le_right _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonpos_left (h.dd x).2 hr))

theorem safe (h : Regular T K) (hr : 0 < 1+r*K) (x : ℝ) : 0 < 1+r*T.dd x :=
  (lt_min zero_lt_one hr).trans_le (slope_min h x r)

theorem gradient_surj (h : Regular T K) (r : ℝ) : Function.Surjective (gradient T r) := by
  intro y
  obtain ⟨B,hB⟩ := h.1
  let L := |r| * B
  have hl : 0 ≤ L := mul_nonneg (abs_nonneg _) hB.nonneg
  have hb (x : ℝ) : -L ≤ r*T.d x ∧ r*T.d x ≤ L :=
    abs_le.mp (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB.first x) (abs_nonneg _))
  have hc : Continuous (gradient T r) :=
    continuous_iff_continuousAt.2 fun x => (gradient_deriv T r x).continuousAt
  have hy : y ∈ Icc (gradient T r (y-L)) (gradient T r (y+L)) := by
    unfold gradient
    exact ⟨by linarith only [(hb (y-L)).2],by linarith only [(hb (y+L)).1]⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show y-L ≤ y+L by linarith only [hl]) hc.continuousOn hy
  exact ⟨x,hx⟩

theorem arg_eq (h : Regular T K) (r y : ℝ) : gradient T r (arg T r y) = y :=
  Function.rightInverse_invFun (gradient_surj h r) y

theorem inverse_bound (h : Regular T K) (hr : 0 < 1+r*K) (x y : ℝ) :
    min 1 (1+r*K) * |y-x| ≤ |gradient T r y-gradient T r x| := by
  obtain ⟨z,_,hz⟩ := chord (gradient_deriv T r) x y
  rw [hz,abs_mul,abs_of_pos (safe h hr _)]
  exact mul_le_mul_of_nonneg_right (slope_min h z r) (abs_nonneg _)

theorem arg_cont (h : Regular T K) (hr : 0 < 1+r*K) :
    Continuous (arg T r) := by
  have hc := lt_min zero_lt_one hr
  suffices LipschitzWith ⟨(min 1 (1+r*K))⁻¹,by positivity⟩ (arg T r) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun y x => ?_
  have hh := inverse_bound h hr (arg T r x) (arg T r y)
  rw [arg_eq h,arg_eq h] at hh
  rw [Real.dist_eq,Real.dist_eq]
  exact (le_inv_mul_iff₀ hc).2 hh

theorem arg_deriv (h : Regular T K) (hr : 0 < 1+r*K) (y : ℝ) :
    HasDerivAt (arg T r) (1+r*T.dd (arg T r y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse (arg_cont h hr).continuousAt
    (gradient_deriv T r _) (safe h hr _).ne' (Eventually.of_forall (arg_eq h r))

end RegularCapacity.Action
end

/-!
# The value, gradient and Hessian of a scalar quadratic envelope
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}

def costAt (T : Test) (r y z : ℝ) := T.f (y-r*z)+r/2*z^2

def optimum (T : Test) (r y : ℝ) := T.f (arg T r y)+r/2*(T.d (arg T r y))^2

theorem optimum_deriv (h : Regular T K) (hr : 0 < 1+r*K) (y : ℝ) :
    HasDerivAt (optimum T r) (T.d (arg T r y)) y := by
  have ha := arg_deriv h hr y
  have hh := ((T.first _).comp y ha).add ((((T.second _).comp y ha).pow 2).const_mul (r/2))
  have hp := safe h hr (arg T r y)
  convert hh using 1
  · rfl
  simp only [Function.comp_apply]
  field_simp
  ring

def transformed (r k : ℝ) := k/(1+r*k)

theorem transformed_range (h : Regular T K) (hr : 0 < 1+r*K) (x : ℝ) :
    transformed r (T.dd x) ∈ Icc 0 (transformed r K) := by
  have ht := safe h hr x
  exact ⟨div_nonneg (h.dd x).1 ht.le,(div_le_div_iff₀ ht hr).2
    (by linarith only [(h.dd x).2])⟩

def envelope (h : Regular T K) (hr : 0 < 1+r*K) : Test where
  f := optimum T r
  d := fun y => T.d (arg T r y)
  dd := fun y => transformed r (T.dd (arg T r y))
  first := optimum_deriv h hr
  second := by
    intro y
    rw [transformed,div_eq_mul_inv]
    exact (T.second _).comp y (arg_deriv h hr y)
  continuous := by
    have hc := T.continuous.comp (arg_cont h hr)
    exact hc.div (continuous_const.add (continuous_const.mul hc))
      fun _ => (safe h hr _).ne'

theorem envelope_regular (h : Regular T K) (hr : 0 < 1+r*K) :
    Regular (envelope h hr) (transformed r K) := by
  obtain ⟨C,hC⟩ := h.1
  exact regular_of_bounds _ (C := C) (fun _ => hC.first _) (div_nonneg h.nonneg hr.le)
    fun _ => transformed_range h hr _

theorem envelope_lower (h : Regular T K) (hr : 0 < 1+r*K) :
    Lower (envelope h hr) T r := by
  intro y
  have he : y-r*T.d (arg T r y) = arg T r y :=
    sub_eq_of_eq_add (arg_eq h r y).symm
  change T.f (arg T r y)+_ = T.f (y-r*T.d (arg T r y))+_
  rw [he]; rfl

theorem envelope_cost (h : Regular T K) (hr : 0 < 1+r*K) (y : ℝ) :
    (envelope h hr).f y = costAt T r y ((envelope h hr).d y) :=
  envelope_lower h hr y

end RegularCapacity.Action
end

/-!
# Extremal inequalities and the comparison at each jump of the price
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}

def errorAt (T : Test) (r y z : ℝ) := z-T.d (y-r*z)

theorem error_deriv (T : Test) (r y z : ℝ) :
    HasDerivAt (errorAt T r y) (1+r*T.dd (y-r*z)) z := by
  have hd := ((hasDerivAt_id' z).const_mul r).const_sub y
  convert (hasDerivAt_id' z).sub ((T.second _).comp z hd) using 1
  · rfl
  ring

theorem cost_deriv (T : Test) (r y z : ℝ) :
    HasDerivAt (costAt T r y) (r*errorAt T r y z) z := by
  have hd := ((hasDerivAt_id' z).const_mul r).const_sub y
  convert ((T.first _).comp z hd).add (((hasDerivAt_id' z).pow 2).const_mul (r/2)) using 1
  · rfl
  unfold errorAt
  ring

theorem error_arg (h : Regular T K) (hr : 0 < 1+r*K) (y : ℝ) :
    errorAt T r y ((envelope h hr).d y) = 0 := by
  have he : y-r*T.d (arg T r y) = arg T r y :=
    sub_eq_of_eq_add (arg_eq h r y).symm
  change T.d (arg T r y)-T.d (y-r*T.d (arg T r y)) = 0
  rw [he,sub_self]

theorem cost_difference (h : Regular T K) (hr : 0 < 1+r*K) (y z : ℝ) :
    ∃ b ≥ 0, costAt T r y z - (envelope h hr).f y = r*b := by
  let a := (envelope h hr).d y
  obtain ⟨u,hu,he⟩ := chord (cost_deriv T r y) a z
  refine ⟨errorAt T r y u*(z-a),?_,?_⟩
  · obtain ⟨x,_,hx⟩ := chord (error_deriv T r y) a u
    rw [show errorAt T r y a = 0 from error_arg h hr y,sub_zero] at hx
    rw [hx, mul_assoc]
    apply mul_nonneg (safe h hr (y-r*x)).le
    rcases le_total a z with haz|haz
    · rw [uIcc_of_le haz] at hu
      exact mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr haz)
    rw [uIcc_of_ge haz] at hu
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu.2) (sub_nonpos.mpr haz)
  rw [envelope_cost h hr]
  exact he.trans (mul_assoc _ _ _)

theorem envelope_min (h : Regular T K) (hr : 0 < 1+r*K) (hpos : 0 ≤ r) (y z : ℝ) :
    (envelope h hr).f y ≤ T.f (y-r*z)+r/2*z^2 := by
  obtain ⟨b,hb,he⟩ := cost_difference h hr y z
  exact sub_nonneg.mp ((mul_nonneg hpos hb).trans_eq he.symm)

theorem envelope_max (h : Regular T K) (hr : 0 < 1+(-r)*K) (hpos : 0 ≤ r) :
    Major (envelope h hr) T r := by
  intro y z
  obtain ⟨b,hb,he⟩ := cost_difference h hr y z
  have hh := sub_nonpos.mp ((he.le).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) hb))
  simpa only [costAt,neg_mul,neg_div,neg_neg,sub_eq_add_neg] using hh

end RegularCapacity.Action
end

/-!
# Finite curvature margin and the value at an interface
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}

theorem margin (h : Regular T K) (hd : 0 ≤ d) : 0 < 1+d*K :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hd h.nonneg)

theorem margin_next (h : Regular T K) (hr : R*K < 1) (hd : R ≤ r) :
    r*transformed (r-R) K < 1 := by
  have hp := margin h (sub_nonneg.mpr hd)
  rw [transformed,← mul_div_assoc,div_lt_iff₀ hp]
  linarith only [hr]

theorem negative_margin (h : Regular T K) (hr : R*K < 1) (hd : r ≤ R) :
    0 < 1+(-r)*K := by
  linarith only [hr,mul_le_mul_of_nonneg_right hd h.nonneg]

theorem follows (h : Regular T K) (hd : R ≤ r)
    (hG : G.f = (envelope h (margin h (sub_nonneg.mpr hd))).f)
    (hp : x ∈ Icc (0:ℝ) 1) {U S : Test}
    (he : Lower U G (-(x*r))) (hm : Major S T (x*R)) (y : ℝ) :
    U.f y ≤ S.f y := by
  let z := U.d y
  have hh := envelope_min h (margin h (sub_nonneg.mpr hd)) (sub_nonneg.mpr hd)
    (y+x*r*z) (x*z)
  rw [show y+x*r*z-(r-R)*(x*z) = y+x*R*z by ring] at hh
  have hg : U.f y = G.f (y+x*r*z)-x*r/2*z^2 := by
    simpa only [z,neg_mul,neg_div,neg_neg,sub_eq_add_neg] using he y
  rw [hg,hG]
  have hs := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd)
    (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))) (sq_nonneg z)
  linarith only [hs,hh,hm y z]

end RegularCapacity.Action
end
