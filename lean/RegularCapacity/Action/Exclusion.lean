import RegularCapacity.Action.Family

/-!
# Uniform time control of the backward value
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}

def speed (C R : ℝ) := C/2+R*C^2+R/2*C^2

theorem payoff_bound (h : Growth T C) (hx : 0 ≤ v x) (hz : 0 ≤ v z)
    (hv : |v z-v x| ≤ |z-x|) (hr : |r z-r x| ≤ R*|z-x|) (hb : |b| ≤ C) (y : ℝ) :
    |payoff T v r z y b - payoff T v r x y b| ≤ speed C R*|z-x| := by
  let a := y+r x*b
  let e := y+r z*b
  have hc := h.nonneg
  have hd : |e-a| ≤ R*|z-x| * C := by
    dsimp only [a,e]
    rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul]
    exact mul_le_mul hr hb (abs_nonneg _) ((abs_nonneg _).trans hr)
  have h₁ := (space_bound h (v z) a e).trans (mul_le_mul_of_nonneg_left hd hc)
  have h₂ := (time_bound h hx hz a).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have h₃ : |r z/2*b^2-r x/2*b^2| ≤ R*|z-x| / 2 * C^2 := by
    rw [← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul (div_le_div_of_nonneg_right hr (by norm_num))
      (sq_le_sq.mpr (by rwa [abs_of_nonneg hc])) (sq_nonneg _)
      (div_nonneg ((abs_nonneg _).trans hr) (by norm_num))
  rw [payoff,payoff,abs_le,speed]
  change -_ ≤ evolve T.f (v z) e - _ - (evolve T.f (v x) a - _) ∧
    evolve T.f (v z) e - _ - (evolve T.f (v x) a - _) ≤ _
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem Family.speed_bound (h : Family T v r C K R) (hx : 0 ≤ v x) (hz : 0 ≤ v z)
    (hv : |v z-v x| ≤ |z-x|) (hr : |r z-r x| ≤ R*|z-x|) (y : ℝ) :
    |(h.test z).f y-(h.test x).f y| ≤ speed C R*|z-x| := by
  have hb (b) (hc : |b| ≤ C) := abs_le.mp (payoff_bound h.growth hx hz hv hr hc y)
  rw [abs_le]
  constructor
  · have hl := (hb _ (h.control x y)).1
    rw [← h.realizes x y] at hl
    exact hl.trans (sub_le_sub (h.dominates _ _ _) le_rfl)
  have hl := (hb _ (h.control z y)).2
  rw [← h.realizes z y] at hl
  exact (sub_le_sub le_rfl (h.dominates _ _ _)).trans hl

end RegularCapacity.Action
end

/-!
# A backward profile on each interval of the limit clocks
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
open LimitClock
variable {p t : ℝ → ℝ} {w a B : ℝ} {D : RowData p} {P : Path}

def varianceTo (p t : ℝ → ℝ) (y x : ℝ) := qtime p t y-qtime p t x

def priceAt (p : ℝ → ℝ) (w x : ℝ) := p x*radius w

theorem on_interval (hp : Pair p t) (hxy : x ≤ y) : 0 ≤ varianceTo p t y x :=
  sub_nonneg.mpr (hp.q_mono hxy)

theorem clock_family (hp : Pair p t) (hw : 0 < w) (hg : Growth T C) (ht : Regular T K)
    (hr : radius w*K < 1) (y : ℝ) :
    Family T (varianceTo p t y) (priceAt p w) C K (radius w) where
  growth := hg
  regular := ht
  room := hr
  range _ := ⟨mul_nonneg (hp.phys.mem _).1 (radius_pos hw).le,
    mul_le_of_le_one_left (radius_pos hw).le (hp.phys.mem _).2⟩
  varCont := continuous_const.sub hp.q_lip.continuous
  parCont := hp.phys.lip.continuous.mul continuous_const

theorem time_est (hp : Pair p t) (hw : 0 < w)
    (h : Family T (varianceTo p t y) (priceAt p w) C K (radius w))
    (hx : x ≤ y) (hz : z ≤ y) (b : ℝ) :
    |(h.test z).f b-(h.test x).f b| ≤ speed C (radius w)*|z-x| := by
  refine h.speed_bound (on_interval hp hx) (on_interval hp hz) ?_ ?_ b
  · rw [varianceTo,varianceTo,sub_sub_sub_cancel_left,abs_sub_comm]
    simpa only [Real.norm_eq_abs,qtime,NNReal.coe_one,one_mul] using hp.q_lip.norm_sub_le z x
  rw [priceAt,priceAt,← sub_mul,abs_mul,abs_of_pos (radius_pos hw),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (radius_pos hw).le
  simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul] using hp.phys.lip.norm_sub_le z x

theorem dual_hessian (hw : 0 < w) (h : 0 < 1+(-(s*radius w))*b) :
    relaxed w s (transformed (-(s*radius w)) b) = b/2 := by
  let m := 1+(-(s*radius w))*b
  have hm : 0 < m := h
  have hd : 2*w+s*(b/m) = 2*w/m := by
    have ht : 2*w*m+s*b = 2*w := by
      unfold m radius
      field_simp
      ring
    field_simp
    linarith only [ht]
  change w*(b/m)/(2*w+s*(b/m)) = _
  rw [hd]
  field_simp

theorem rate_eq (hw : 0 < w)
    (h : Family T (varianceTo p t y) (priceAt p w) C K (radius w))
    (h₁ : DifferentiableAt ℝ p x) (h₂ : DifferentiableAt ℝ (qtime p t) x) (b : ℝ) :
    candidateRate T (varianceTo p t y) (priceAt p w) x b ((h.test x).d b) =
      priced p t w h.test x b := by
  let A := average h.growth (varianceTo p t y x)
  have he : relaxed w (p x) ((h.test x).dd b) = A.dd (h.point x b)/2 :=
    dual_hessian hw (safe (average_regular h.growth h.regular (varianceTo p t y x))
      (h.good x) (h.point x b))
  have hd : deriv (priceAt p w) x = deriv p x*radius w :=
    (h₁.hasDerivAt.mul_const _).deriv
  have hv : deriv (varianceTo p t y) x = -deriv (qtime p t) x :=
    (h₂.hasDerivAt.const_sub _).deriv
  rw [candidateRate,priced,changeRate,hd,hv,he,← h.point_eq,← h.slope]
  change _ + _ * (A.dd (h.point x b)/2) = _
  unfold radius
  ring

end RegularCapacity.Action
end

/-!
# The backward rate on a common full-measure set
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
open LimitClock
variable {p t : ℝ → ℝ} {w a B : ℝ} {D : RowData p} {P : Path}

theorem rate_cont (hw : 0 < w) (hp : 0 ≤ p x) (F : ℝ → Test)
    (h : ∀ y, 0 ≤ (F x).dd y) : Continuous (priced p t w F x) := by
  have hr : Continuous (fun y => relaxed w (p x) ((F x).dd y)) :=
    (continuous_const.mul (F x).continuous).div (continuous_const.add
      (continuous_const.mul (F x).continuous)) (fun y => by have := h y; positivity)
  exact (continuous_const.mul (((cont_d (F x)).pow 2).div_const _)).sub (continuous_const.mul hr)

theorem rate_bound (hw : 0 < w) (hp : Pair p t)
    (h : Family T (varianceTo p t y) (priceAt p w) C K (radius w)) (x b : ℝ) :
    |priced p t w h.test x b| ≤ C^2/(4*w)+transformed (-(radius w)) K := by
  have hp' : |deriv p x| ≤ 1 := by
    simpa only [Real.norm_eq_abs,NNReal.coe_one] using (norm_deriv_le_of_lipschitz
      (x₀ := x) hp.phys.lip)
  have hq : |deriv (qtime p t) x| ≤ 1 := by
    simpa only [Real.norm_eq_abs,NNReal.coe_one] using!
      (norm_deriv_le_of_lipschitz (x₀ := x) hp.q_lip)
  have hr := relaxed_range hw (hp.phys.mem x).1 (h.hessian x b).1
  have hc := h.growth.nonneg
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (sq_nonneg ((h.test x).d b)),abs_of_pos
    (by positivity : 0 < 4*w),abs_of_nonneg hr.1]
  apply add_le_add
  · apply (mul_le_of_le_one_left (by positivity) hp').trans
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_nonneg hc]; exact h.control x b))
      (by positivity)
  exact (mul_le_of_le_one_left hr.1 hq).trans (hr.2.trans (h.hessian x b).2)

theorem slope_ae (hw : 0 < w) (hp : Pair p t)
    (h : Family T (varianceTo p t y) (priceAt p w) C K (radius w)) (x : ℝ) :
    ∀ᵐ z ∂volume.restrict (Ioc x y), TimeSlope h.test z (priced p t w h.test z) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    show ∀ᵐ z ∂volume.restrict (Ioc x y), z ≠ y from by rw [ae_iff]; simp,
    ae_restrict_of_ae hp.phys.lip.ae_differentiableAt_real,
    ae_restrict_of_ae hp.q_lip.ae_differentiableAt_real] with z hz ne h₁ h₂
  have hq : DifferentiableAt ℝ (qtime p t) z := h₂
  exact h.timeSlope (rate_cont hw (hp.phys.mem z).1 _ (fun b => (h.hessian z b).1))
    (rate_eq hw h h₁ hq) (on_interval hp hz.2)
    (h₁.mul_const _) (hq.const_sub _)
    ((gt_mem_nhds (hz.2.lt_of_ne ne) : ∀ᶠ t in 𝓝 z, t < y).mono fun _ ht => on_interval hp ht.le)

end RegularCapacity.Action
end

/-!
# Full moving-test hypotheses for the comparison theorem
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
open LimitClock
variable {p t : ℝ → ℝ} {w a B : ℝ} {D : RowData p} {P : Path}

theorem moving (hw : 0 < w) (hp : Pair p t)
    (h : Family T (varianceTo p t y) (priceAt p w) C K (radius w))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    ∃ L, Moving h.test (priced p t w h.test) x y L := by
  let H := transformed (-(radius w)) K
  let S := speed C (radius w)
  let L := max (max (max C H) S) (max (|(h.test x).f 0|+S*2) (C^2/(4*w)+H))
  have hc : C ≤ L := ((le_max_left _ H).trans (le_max_left _ S)).trans (le_max_left _ _)
  have hh : H ≤ L := ((le_max_right C _).trans (le_max_left _ S)).trans (le_max_left _ _)
  have hs : S ≤ L := (le_max_right _ S).trans (le_max_left _ _)
  have hp' : 0 ≤ S := by have := h.growth.nonneg; have := radius_pos hw; unfold S speed; positivity
  refine ⟨L,h.growth.nonneg.trans hc,?_,?_,?_⟩
  · intro z hz
    refine linear_growth _ ?_ (fun b => (h.control z b).trans hc) (fun b => ?_)
    · have ht : |z-x| ≤ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2]
      have he := (time_est hp hw h hxy hz.2 0).trans (mul_le_mul_of_nonneg_left ht hp')
      apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _) :
        |(h.test x).f 0|+S*2 ≤ L)
      linarith only [he,abs_sub_abs_le_abs_sub ((h.test z).f 0) ((h.test x).f 0)]
    rw [abs_of_nonneg (h.hessian z b).1]
    exact (h.hessian z b).2.trans hh
  · exact fun _ hv _ hz b => (time_est hp hw h hv.2 hz.2 b).trans
      (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  · filter_upwards [slope_ae hw hp h x] with z hz
    exact ⟨hz,rate_cont hw (hp.phys.mem z).1 _ (fun b => (h.hessian z b).1),
      fun b => (rate_bound hw hp h z b).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem right_value {S G : Test} (hp : Pair p t)
    (h : Family G (varianceTo p t y) (priceAt p w) C K (radius w))
    (ht : Regular T B) (hr : R ≤ radius w)
    (he : G.f = (envelope ht (margin ht (sub_nonneg.mpr hr))).f)
    (hm : Major S T (p y*R)) (b : ℝ) : (h.test y).f b ≤ S.f b := by
  have hz : (average h.growth (varianceTo p t y y)).f =
      (envelope ht (margin ht (sub_nonneg.mpr hr))).f := by
    change evolve G.f (qtime p t y-qtime p t y) = _
    rw [sub_self,evolve_zero,he]
  exact follows ht hr hz (hp.phys.mem y) (h.equation y) hm b

end RegularCapacity.Action
end

/-!
# Direct projection from the row equation to the remaining-variance problem
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {x y z c K C R b s u : ℝ} {T : Test} {r v : ℝ → ℝ}
open LimitClock
variable {p t : ℝ → ℝ} {w a B : ℝ} {D : RowData p} {P : Path}

theorem backward (he : Evolution a p t D P B) : Backward a p t D P := by
  intro x y w R T S hx hxy hy hw _ hr ht hs hm
  obtain ⟨K,hK,hrk⟩ := ht
  let J := envelope hK (margin hK (sub_nonneg.mpr hr))
  have hj : Regular J (transformed (radius w-R) K) :=
    envelope_regular hK (margin hK (sub_nonneg.mpr hr))
  obtain ⟨C,hC⟩ := hj.1
  have hroom := margin_next hK hrk hr
  have h := clock_family he.clocks hw hC hj hroom y
  obtain ⟨L,hL⟩ := moving hw he.clocks h hx hxy hy
  have hG := average_regular hC hj (varianceTo p t y x)
  have hg := hL.growth y (right_mem_Icc.mpr hxy)
  refine ⟨average hC (varianceTo p t y x),J,h.test x,⟨_,hG,hroom⟩,⟨_,hC⟩,
    envelope_lower hK (margin hK (sub_nonneg.mpr hr)),rfl,
    ⟨_,hL.growth _ (left_mem_Icc.mpr hxy)⟩,h.major _,?_⟩
  obtain ⟨_,hS⟩ := hs
  have hle : meanRow D (h.test y).f y ≤ meanRow D S.f y :=
    integral_mono (growth_int he hg y) (growth_int he hS y)
      (right_value he.clocks h hK hr rfl hm)
  exact (compare he hw hx hxy hy hL (fun x _ b => (h.hessian x b).1)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hle he.pos.le) le_rfl)

theorem feasible (he : Evolution a p t D P B) :
    Remaining.Accept (RegularCapacity.Positive.natural Canonical.observations) Canonical.Z a P :=
  (weighted he (backward he) final_cost).feasible he.pos

theorem threshold (he : Evolution a p t D P B) : a ≤ Canonical.value :=
  (Canonical.natural_iff Canonical.observations he.pos).mp ⟨P,he.full,feasible he⟩

end RegularCapacity.Action
end

/-!
# Exponential exclusion above the Brownian maximum for Gaussian inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Obstruction
universe u v
variable {a : ℝ}

theorem excluded (ha : Canonical.value < a) : Excluded Gaussian.design.{u} a := by
  intro E hr hc
  obtain ⟨_,_,_,_,_,he⟩ := GaussianPath.evolution_of_small (Canonical.maximum.1.1.trans ha) hr hc
  exact ha.not_ge (threshold he)

/-- The window, cost tolerance, exponent coefficient and dimension cutoff are
independent of the output map, the law of the seed and its Lipschitz bound. -/
theorem separation (ha : Canonical.value < a) :
    ∃ b > 0, ∃ c > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, Gaussian.design T.e →
      N ≤ T.e.n → |T.e.aspect-a| ≤ b →
      T.chance b b ≤ 2*Real.exp (-(c*T.e.n/(1+T.e.L^2))) := by
  obtain ⟨b,hb,c,hc,N,h⟩ := uniform_separation (Canonical.maximum.1.1.trans ha)
    (excluded.{u} ha) Gaussian.concentrated
  exact ⟨b,hb,c,hc,N,fun T hd hn hw =>
    (T.near_chance le_rfl le_rfl).trans (T.seeded h (fun _ => hd) hn hw)⟩

/-- Fixed-Lipschitz version of the exponential obstruction. The same b works
for the normalized distance, the mean violation and the aspect ratio. -/
theorem exponential (ha : Canonical.value < a) :
    ∃ b > 0, ∀ L : ℝ, ∃ d > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, Gaussian.design T.e →
      N ≤ T.e.n → |T.e.aspect-a| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  obtain ⟨b,hb,h⟩ := obstruction.{u,v} (Canonical.maximum.1.1.trans ha)
    (excluded ha) Gaussian.concentrated
  refine ⟨b,hb,fun L => ?_⟩
  obtain ⟨d,hd,N,hN⟩ := h L
  exact ⟨d,hd,N,fun T hD => hN T (fun _ => hD)⟩

theorem necessary (h : Witnessed.{u,v} Gaussian.design a) : a ≤ Canonical.value := by
  by_contra! ha
  exact no_witness (Canonical.maximum.1.1.trans ha) (excluded ha) Gaussian.concentrated h

theorem upper (A : Set ℝ) (hw : ∀ a ∈ A, Witnessed.{u,v} Gaussian.design a) :
    sSup A ≤ Canonical.value :=
  Real.sSup_le (fun a ha => necessary (hw a ha)) Canonical.maximum.1.1.le

end RegularCapacity.Action
end
