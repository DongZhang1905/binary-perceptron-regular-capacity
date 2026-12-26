import RegularCapacity.Action.Penalty

/-!
# Backward tests with time-varying variance and a quadratic penalty
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}

structure Family (T : Test) (v r : ℝ → ℝ) (C K R : ℝ) : Prop where
  growth : Growth T C
  regular : Regular T K
  room : R*K < 1
  range : ∀ x, r x ∈ Icc 0 R
  varCont : Continuous v
  parCont : Continuous r

namespace Family
variable (h : Family T v r C K R)

include h in
theorem good (x : ℝ) : 0 < 1+(-r x)*K :=
  negative_margin h.regular h.room (h.range x).2

def test (h : Family T v r C K R) (x : ℝ) : Test :=
  envelope (average_regular h.growth h.regular (v x)) (h.good x)

theorem major (x : ℝ) : Major (h.test x) (average h.growth (v x)) (r x) :=
  envelope_max (average_regular h.growth h.regular _) (h.good x) (h.range x).1

theorem equation (x : ℝ) : Lower (h.test x) (average h.growth (v x)) (-(r x)) :=
  envelope_lower (average_regular h.growth h.regular (v x)) (h.good x)

theorem hessian (x y : ℝ) :
    (h.test x).dd y ∈ Icc 0 (transformed (-R) K) := by
  have ht := (envelope_regular (average_regular h.growth h.regular (v x)) (h.good x)).dd y
  have hs := negative_margin h.regular h.room (le_refl R)
  have hh : transformed (-r x) K ≤ transformed (-R) K :=
    div_le_div_of_nonneg_left h.regular.nonneg hs (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (neg_le_neg (h.range x).2) h.regular.nonneg))
  exact ⟨ht.1,ht.2.trans hh⟩

def point (h : Family T v r C K R) (x y : ℝ) :=
  arg (average h.growth (v x)) (-(r x)) y

theorem slope (x y : ℝ) : (h.test x).d y = evolve T.d (v x) (h.point x y) := rfl

theorem control (x y : ℝ) : |(h.test x).d y| ≤ C :=
  evolve_bound (cont_d T) h.growth.first _ _

theorem point_eq (x y : ℝ) : h.point x y = y+r x*(h.test x).d y := by
  have he := arg_eq (average_regular h.growth h.regular (v x)) (-r x) y
  change h.point x y+ -r x*(h.test x).d y = y at he
  linarith only [he]

end Family

def payoff (T : Test) (v r : ℝ → ℝ) (x y b : ℝ) :=
  evolve T.f (v x) (y+r x*b) - r x/2*b^2

namespace Family
variable (h : Family T v r C K R)

theorem realizes (x y : ℝ) :
    (h.test x).f y = payoff T v r x y ((h.test x).d y) := by
  have he := h.equation x y
  change (h.test x).f y = evolve T.f (v x) (y-(-(r x))*(h.test x).d y)+_ at he
  simpa only [payoff,neg_mul,neg_div,neg_neg,sub_eq_add_neg] using he

theorem dominates (x y b : ℝ) : payoff T v r x y b ≤ (h.test x).f y := h.major x y b

end Family

end RegularCapacity.Action
end

/-!
# Joint continuity of the maximizing displacement
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
variable {ι : Type*} {l : Filter ι} {X Y L A B : ι → ℝ}

theorem in_between (hA : Tendsto A l (𝓝 b)) (hB : Tendsto B l (𝓝 b))
    (he : ∀ᶠ i in l, Y i ∈ uIcc (A i) (B i)) : Tendsto Y l (𝓝 b) := by
  have h₁ := hA.min hB
  have h₂ := hA.max hB
  rw [min_self] at h₁
  rw [max_self] at h₂
  exact h₁.squeeze' h₂ (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

namespace Family
variable (h : Family T v r C K R)

theorem grad_limit (hX : Tendsto X l (𝓝 x)) (b : ℝ) :
    Tendsto (fun i => gradient (average h.growth (v (X i))) (-r (X i)) b) l
      (𝓝 (gradient (average h.growth (v x)) (-r x) b)) := by
  have ht := ((evolve_cont (cont_d T) h.growth.first).tendsto (v x,b)).comp
    (((h.varCont.tendsto x).comp hX).prodMk_nhds tendsto_const_nhds)
  exact tendsto_const_nhds.add ((((h.parCont.tendsto x).comp hX).neg).mul ht)

theorem point_limit (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => h.point (X i) (Y i)) l (𝓝 (h.point x y)) := by
  let m := min 1 (1+(-R)*K)
  have hm : 0 < m := lt_min zero_lt_one (negative_margin h.regular h.room le_rfl)
  let L (i : ι) := gradient (average h.growth (v (X i))) (-r (X i)) (h.point x y)
  have ht : Tendsto L l (𝓝 y) := by
    have ht' := h.grad_limit hX (h.point x y)
    rw [point,arg_eq (average_regular h.growth h.regular (v x))] at ht'
    exact ht'
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [((hY.sub ht).abs).eventually
    (gt_mem_nhds (show |y-y| < m*ε by rw [sub_self,abs_zero]; exact mul_pos hm hε))] with i hi
  have hg := average_regular h.growth h.regular (v (X i))
  have hb := inverse_bound hg (h.good (X i)) (h.point x y) (h.point (X i) (Y i))
  rw [show gradient (average h.growth (v (X i))) (-r (X i)) (h.point (X i) (Y i)) =
      Y i from arg_eq hg _ _] at hb
  have hm' : m ≤ min 1 (1+(-r (X i))*K) := min_le_min le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (neg_le_neg (h.range _).2) h.regular.nonneg))
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ hm.le
  exact (mul_le_mul_of_nonneg_right hm' (abs_nonneg _)).trans_lt (hb.trans_lt hi)

theorem slope_limit (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (h.test (X i)).d (Y i)) l (𝓝 ((h.test x).d y)) := by
  simp only [h.slope]
  have ht := ((evolve_cont (cont_d T) h.growth.first).tendsto (v x,h.point x y)).comp
    (((h.varCont.tendsto x).comp hX).prodMk_nhds (h.point_limit hX hY))
  simpa only [Function.comp_def] using! ht

end Family

end RegularCapacity.Action
end

/-!
# Time differences evaluated at a moving candidate displacement
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
variable {ι : Type*} {l : Filter ι} {X Y L A B : ι → ℝ}

def candidateRate (T : Test) (v r : ℝ → ℝ) (x y b : ℝ) :=
  deriv r x * (evolve T.d (v x) (y+r x*b)*b - b^2/2) +
    deriv v x * (evolve T.dd (v x) (y+r x*b)/2)

theorem payoff_chord (h : Growth T C) (hx : 0 ≤ v x) (hz : 0 ≤ v z) (y b : ℝ) :
    ∃ A ∈ uIcc (y+r x*b) (y+r z*b), ∃ B ∈ uIcc (v x) (v z),
      (payoff T v r z y b-payoff T v r x y b)/(z-x) =
        slope r x z * (evolve T.d (v z) A * b-b^2/2) +
        slope v x z * (evolve T.dd B (y+r x*b)/2) := by
  obtain ⟨A,hA,B,hB,he⟩ := joint_chord h hx hz (y+r x*b) (y+r z*b)
  refine ⟨A,hA,B,hB,?_⟩
  rw [payoff,payoff,sub_sub_sub_comm,he,slope_def_field,slope_def_field]
  ring

theorem payoff_limit (h : Family T v r C K R) (hv : 0 ≤ v x)
    (h₁ : DifferentiableAt ℝ r x) (h₂ : DifferentiableAt ℝ v x)
    (hX : Tendsto X l (𝓝[≠] x)) (hY : Tendsto Y l (𝓝 y)) (hb : Tendsto A l (𝓝 b))
    (h₀ : ∀ᶠ i in l, 0 ≤ v (X i)) :
    Tendsto (fun i => (payoff T v r (X i) (Y i) (A i) - payoff T v r x (Y i) (A i))/(X i-x))
      l (𝓝 (candidateRate T v r x y b)) := by
  have hcn := hX.mono_right nhdsWithin_le_nhds
  have hv' : Tendsto (fun i => v (X i)) l (𝓝 (v x)) := (h.varCont.tendsto _).comp hcn
  have hr' : Tendsto (fun i => r (X i)) l (𝓝 (r x)) := (h.parCont.tendsto _).comp hcn
  choose! U V hU using fun i (hxi : 0 ≤ v (X i)) =>
    (show ∃ u v', u ∈ uIcc (Y i+r x*A i) (Y i+r (X i)*A i) ∧ v' ∈ uIcc (v x) (v (X i)) ∧
      (payoff T v r (X i) (Y i) (A i) - payoff T v r x (Y i) (A i))/(X i-x) =
      slope r x (X i) * (evolve T.d (v (X i)) u*A i-(A i)^2/2) +
      slope v x (X i) * (evolve T.dd v' (Y i+r x*A i)/2) from by
        obtain ⟨u,hu,v',hv',he⟩ := payoff_chord (r := r) h.growth hv hxi (Y i) (A i)
        exact ⟨u,v',hu,hv',he⟩)
  have hy := hY.add (hb.const_mul (r x))
  have ht := in_between (Y := U) hy (hY.add (hr'.mul hb)) (h₀.mono fun i hi => (hU i hi).1)
  have ht' := in_between (Y := V) tendsto_const_nhds hv' (h₀.mono fun i hi => (hU i hi).2.1)
  have hd := ((evolve_cont (cont_d T) h.growth.first).tendsto
    (v x,y+r x*b)).comp (hv'.prodMk_nhds ht)
  have hdd := ((evolve_cont T.continuous h.growth.second).tendsto
    (v x,y+r x*b)).comp (ht'.prodMk_nhds hy)
  have hr := h₁.hasDerivAt.tendsto_slope.comp hX
  have ht'' := h₂.hasDerivAt.tendsto_slope.comp hX
  exact ((hr.mul ((hd.mul hb).sub ((hb.pow 2).div_const 2))).add
    (ht''.mul (hdd.div_const 2))).congr' (h₀.mono fun i hi => (hU i hi).2.2.symm)

end RegularCapacity.Action
end

/-!
# Two-sided derivatives of the value at the optimum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
variable {ι : Type*} {l : Filter ι} {X Y L A B : ι → ℝ}

theorem trap_div {a b c d : ℝ} (ha : a ≤ b) (hc : b ≤ c) :
    b/d ∈ uIcc (a/d) (c/d) := by
  rcases le_total 0 d with hd|hd
  · exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right ha hd),
      (div_le_div_of_nonneg_right hc hd).trans (le_max_right _ _)⟩
  simp only [div_eq_mul_inv]
  exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hc (inv_nonpos.mpr hd)),
    (mul_le_mul_of_nonpos_right ha (inv_nonpos.mpr hd)).trans (le_max_left _ _)⟩

namespace Family
variable (h : Family T v r C K R)

theorem slope_trap (x y z : ℝ) : ((h.test z).f y-(h.test x).f y)/(z-x) ∈
    uIcc ((payoff T v r z y ((h.test x).d y)-payoff T v r x y ((h.test x).d y))/(z-x))
      ((payoff T v r z y ((h.test z).d y)-payoff T v r x y ((h.test z).d y))/(z-x)) :=
  trap_div (sub_le_sub (h.dominates _ _ _) (h.realizes x y).le)
    (sub_le_sub (h.realizes z y).le (h.dominates _ _ _))

theorem test_limit (hv : 0 ≤ v x)
    (h₁ : DifferentiableAt ℝ r x) (h₂ : DifferentiableAt ℝ v x)
    (hX : Tendsto X l (𝓝[≠] x)) (hY : Tendsto Y l (𝓝 y))
    (h₀ : ∀ᶠ i in l, 0 ≤ v (X i)) :
    Tendsto (fun i => ((h.test (X i)).f (Y i)-(h.test x).f (Y i))/(X i-x))
      l (𝓝 (candidateRate T v r x y ((h.test x).d y))) :=
  in_between (payoff_limit h hv h₁ h₂ hX hY (h.slope_limit tendsto_const_nhds hY) h₀)
    (payoff_limit h hv h₁ h₂ hX hY (h.slope_limit (hX.mono_right nhdsWithin_le_nhds) hY) h₀)
    (Eventually.of_forall fun i => h.slope_trap x (Y i) (X i))

end Family

end RegularCapacity.Action
end

/-!
# From the joint secant limit to uniformity on compact sets
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
variable {ι : Type*} {l : Filter ι} {X Y L A B : ι → ℝ}

theorem compact_uniform {p : ℝ → ℝ → Prop} {L : Filter ℝ} {S : Set ℝ}
    (hs : IsCompact S) (h : ∀ y, ∀ᶠ z in L ×ˢ 𝓝 y, p z.1 z.2) :
    ∀ᶠ x in L, ∀ y ∈ S, p x y := by
  have ht (y : ℝ) : ∃ U ∈ L, ∃ V ∈ 𝓝 y, U ×ˢ V ⊆ {z : ℝ × ℝ | p z.1 z.2} :=
    mem_prod_iff.mp (h y)
  choose U hU V hV he using ht
  obtain ⟨s,_,hc⟩ := hs.elim_nhds_subcover V (fun y _ => hV y)
  filter_upwards [(eventually_all_finset s (p := fun y x => x ∈ U y)).2
    (fun y _ => hU y)] with x hx
  intro y hy
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hc hy)
  obtain ⟨hz,hy'⟩ := mem_iUnion.mp hz
  exact he z (show (x,y) ∈ U z ×ˢ V z from ⟨hx z hz,hy'⟩)

theorem Family.timeSlope (h : Family T v r C K R) {W : ℝ → ℝ} (hw : Continuous W)
    (he : ∀ y, candidateRate T v r x y ((h.test x).d y) = W y)
    (hv : 0 ≤ v x) (h₁ : DifferentiableAt ℝ r x) (h₂ : DifferentiableAt ℝ v x)
    (h₀ : ∀ᶠ t in 𝓝 x, 0 ≤ v t) : TimeSlope h.test x W := by
  intro S hs ε hε
  apply compact_uniform hs
  intro y
  let L := 𝓝[≠] x ×ˢ 𝓝 y
  have hu : Tendsto Prod.fst L (𝓝[≠] x) := tendsto_fst
  have hy : Tendsto Prod.snd L (𝓝 y) := tendsto_snd
  have ht := h.test_limit hv h₁ h₂ hu hy ((hu.mono_right nhdsWithin_le_nhds).eventually h₀)
  rw [he] at ht
  have hz := (ht.sub ((hw.tendsto y).comp hy)).abs
  rw [sub_self,abs_zero] at hz
  exact (hz.eventually (gt_mem_nhds hε)).mono fun _ h' => le_of_lt h'

end RegularCapacity.Action
end
