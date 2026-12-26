import RegularCapacity.Action.Moving

/-!
# Scalar inequalities for a convex backward test
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns
open scoped Real
variable {a B C R u v x y : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}
variable {F : ℝ → Test} {W : ℝ → ℝ → ℝ}
open Spectral Endpoint
variable {w r s d l k Q H X m : ℝ} {T : Test}

def relaxed (w r k : ℝ) := w*k/(2*w+r*k)

theorem relaxed_range (hw : 0 < w) (hr : 0 ≤ r) (hk : 0 ≤ k) :
    relaxed w r k ∈ Icc (0:ℝ) k := by
  unfold relaxed
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).2 ?_⟩
  linarith only [mul_nonneg hw.le hk,mul_nonneg hr (sq_nonneg k)]

theorem relaxed_dual (hw : 0 < w) (hr : 0 < r) (hk : 0 ≤ k) :
    relaxed w r k = w/r * weight (r*k/(2*w)) := by
  have h₁ : 0 < 2*w+r*k := by positivity
  have h₂ : 0 < 1+r*k/(2*w) := by positivity
  unfold relaxed weight
  field_simp

theorem variance_point (hw : 0 < w) (hr : 0 ≤ r) (hQ : 0 ≤ Q) (hz : r = 0 → Q = 0)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    Q*relaxed w r k*m - k*s/2 ≤ w*(loss (Q*m) s/r) := by
  rcases hr.eq_or_lt with he|he
  · rw [hz he.symm,← he,div_zero,mul_zero,zero_mul,zero_mul,zero_sub]
    exact neg_nonpos.2 (by positivity)
  have h := variance_dual (mul_nonneg hQ hm) hs (div_nonneg
    (mul_nonneg he.le hk) (by positivity : 0 ≤ 2*w))
  rw [relaxed_dual hw he hk]
  have hh := mul_le_mul_of_nonneg_left h (div_pos hw he).le
  rw [mul_sub] at hh
  have hi : w/r * (r*k/(2*w) * s) = k*s/2 := by field_simp
  rw [hi] at hh
  linarith only [show Q * (w/r * weight (r*k/(2*w))) * m - k*s/2 ≤ w/r * loss (Q*m) s
    by convert hh using 1; ring,
    show w/r * loss (Q*m) s = w*(loss (Q*m) s/r) by ring]

theorem drift_point (hw : 0 < w) (hX : 0 ≤ X) (hd : X = 0 → d = 0) (l : ℝ) :
    -(w*(d^2/X)) ≤ X*(l^2/(4*w)) + l*d := by
  have he := mul_le_mul_of_nonneg_left (drift_dual hX hd (-l/(2*w))) hw.le
  have hh : w * (2 * (-l/(2*w)) * d - X * (-l/(2*w))^2) =
      -(X*(l^2/(4*w)) + l*d) := by field_simp; ring
  rw [hh] at he
  exact neg_le.mp he

def changeRate (w r X Q : ℝ) (T : Test) (y : ℝ) :=
  X * ((T.d y)^2/(4*w)) - Q * relaxed w r (T.dd y)

theorem bound_int {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hc : Continuous f) (hb : ∀ y, |f y| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hc.measurable.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)

theorem relaxed_int (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hw : 0 < w) (hr : 0 ≤ r) (hg : Growth T C) (hk : ∀ y, 0 ≤ T.dd y) :
    Integrable (fun y => relaxed w r (T.dd y)) μ := by
  apply bound_int (C := C)
  · exact (continuous_const.mul T.continuous).div
      (continuous_const.add (continuous_const.mul T.continuous)) fun y => by
        have := hk y
        positivity
  intro y
  have h := relaxed_range hw hr (hk y)
  rw [abs_of_nonneg h.1]
  exact h.2.trans ((le_abs_self _).trans (hg.second _))

end RegularCapacity.Action
end

/-!
# Integrating the two cost inequalities under different row measures
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns
open scoped Real
variable {a B C R u v x y : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}
variable {F : ℝ → Test} {W : ℝ → ℝ → ℝ}
open Spectral Endpoint
variable {w r s d l k Q H X m : ℝ} {T : Test}

theorem integrable_density {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Density g) : Integrable (fun y => f y*g y) μ :=
  hf.mul_bdd hg.measurable.aestronglyMeasurable (c := 1)
    (.of_forall fun y => (Real.norm_of_nonneg (hg.bounds y).1).le.trans (hg.bounds y).2)

theorem variance_integral (he : Evolution a p t D P B)
    (x : ℝ) (hz : p x = 0 → he.clocks.clock.Q x = 0) (hw : 0 < w)
    (hg : Growth T C) (hk : ∀ y, 0 ≤ T.dd y) :
    (∫ y, he.clocks.clock.Q x * relaxed w (p x) (T.dd y) ∂D.ν x) -
      (∫ y, T.dd y ∂D.variance x)/2 ≤
    w * ((∫ y, loss (he.clocks.clock.Q x*D.state x y) (D.sigma x y) ∂D.common x)/p x) := by
  have hr := (he.clocks.phys.mem x).1
  have hm := (D.represents x).bounded
  have hs := (D.flux x).bounded
  have hl := loss_integrable (D.common x) (D.reference_density he.clocks x) hs
  have hi := integrable_density ((relaxed_int (D.common x) hw hr hg hk).const_mul
    (he.clocks.clock.Q x)) hm
  have hj := integrable_density (μ := D.common x) (bound_int T.continuous hg.second) hs
  rw [(D.represents x).integral,(D.flux x).integral,← integral_div,← integral_sub hi
    (hj.div_const 2),← integral_div,← integral_const_mul]
  exact integral_mono (hi.sub (hj.div_const 2)) ((hl.div_const _).const_mul _)
    (fun y => variance_point hw hr (he.clocks.clock.reference _) hz (hk y)
      (hm.bounds _).1 (hs.bounds _).1)

theorem first_sq_int (μ : Measure ℝ) [IsFiniteMeasure μ] (X w : ℝ) (hg : Growth T C) :
    Integrable (fun y => X*((T.d y)^2/(4*w))) μ := by
  have ht : MemLp T.d 2 μ := .of_bound (Ito.slope_cont T).measurable.aestronglyMeasurable C
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg.first y)
  exact (ht.integrable_sq.div_const _).const_mul _

theorem drift_integral (he : Evolution a p t D P B) (x : ℝ) (hw : 0 < w)
    (hg : Growth T C) :
    -(w*((∫ y, (D.g x y)^2 ∂D.ν x) / deriv p x)) ≤
      (∫ y, deriv p x*((T.d y)^2/(4*w)) ∂D.ν x) +
      ∫ y, T.d y * D.g x y ∂D.ν x := by
  have hi := first_sq_int (D.ν x) (deriv p x) w hg
  have hj : Integrable (fun y => T.d y * D.g x y) (D.ν x) :=
    ((D.drift x).integrable (by norm_num)).bdd_mul
      (Ito.slope_cont T).measurable.aestronglyMeasurable (c := C)
        (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg.first _)
  have hz : ∀ᵐ y ∂D.ν x, deriv p x = 0 → D.g x y = 0 := by
    by_cases hf : deriv p x = 0
    · exact (D.flat x hf).mono fun y hy _ => hy
    exact .of_forall fun _ h => (hf h).elim
  rw [← integral_div,← integral_const_mul,← integral_neg,← integral_add hi hj]
  apply integral_mono_ae ((((D.drift x).integrable_sq.div_const _).const_mul _).neg) (hi.add hj)
  filter_upwards [hz] with y hy
  exact drift_point hw he.clocks.phys.mono.deriv_nonneg hy _

end RegularCapacity.Action
end

/-!
# An interval inequality using the column budget at the original clocks
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns
open scoped Real
variable {a B C R u v x y : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}
variable {F : ℝ → Test} {W : ℝ → ℝ → ℝ}
open Spectral Endpoint
variable {w r s d l k Q H X m : ℝ} {T : Test}

def qtime (p t : ℝ → ℝ) (x : ℝ) := p x * t x

def priced (p t : ℝ → ℝ) (w : ℝ) (F : ℝ → Test) (x : ℝ) :=
  changeRate w (p x) (deriv p x) (deriv (qtime p t) x) (F x)

theorem pointwise (he : Evolution a p t D P B)
    (x : ℝ) (hz : p x = 0 → he.clocks.clock.Q x = 0) (hw : 0 < w)
    (hg : Growth (F x) C) (hk : ∀ y, 0 ≤ (F x).dd y) :
    -(w * rowPrice D t x) ≤ generator D F (priced p t w F) x := by
  have hi := first_sq_int (D.ν x) (deriv p x) w hg
  have hj := (relaxed_int (D.ν x) hw (he.clocks.phys.mem x).1 hg hk).const_mul
    (he.clocks.clock.Q x)
  have h1 := drift_integral he x hw hg
  have h2 := variance_integral he x hz hw hg hk
  unfold generator priced changeRate meanRow rowPrice
  have hq : deriv (qtime p t) x = he.clocks.clock.Q x := rfl
  rw [hq,integral_sub hi hj]
  change -(w * (_ + (∫ y, loss (he.clocks.clock.Q x * D.state x y) (D.sigma x y)
    ∂D.common x)/p x)) ≤ _
  linarith only [h1,h2]

theorem funds_int (he : Evolution a p t D P B) :
    Integrable (funds P t) window :=
  he.clocks.var.change.pullback (P.integrable_sq _ _)

theorem funds_nonneg (he : Evolution a p t D P B) (x : ℝ) : 0 ≤ funds P t x :=
  mul_nonneg he.clocks.var.mono.deriv_nonneg (sq_nonneg _)

theorem compare (he : Evolution a p t D P B) (hw : 0 < w)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2)
    (hm : Moving F (priced p t w F) u v C)
    (hk : ∀ x ∈ Icc u v, ∀ y, 0 ≤ (F x).dd y) :
    a * meanRow D (F u).f u ≤ a * meanRow D (F v).f v + w *
      (∫ x in Ioc u v, funds P t x) := by
  obtain ⟨hi,heq⟩ := hm.chain he hu huv hv
  have hsub : volume.restrict (Ioc u v) ≤ window := Measure.restrict_mono (Ioc_subset_Ioc hu hv) le_rfl
  have hf := (funds_int he).mono_measure hsub
  have hin : (∫ x in Ioc u v, -(w * funds P t x)) ≤
      ∫ x in Ioc u v, a * generator D F (priced p t w F) x := by
    apply integral_mono_ae (hf.const_mul w).neg (hi.const_mul a)
    filter_upwards [ae_mono hsub he.budget,ae_mono hsub he.clocks.zero,
      ae_restrict_mem measurableSet_Ioc] with x hb hz hx
    rw [he.clocks.physical] at hz
    have h₁ := pointwise he x hz hw (hm.growth x (Ioc_subset_Icc_self hx))
      (hk x (Ioc_subset_Icc_self hx))
    change -(w * funds P t x) ≤ a * generator D F (priced p t w F) x
    linarith only [mul_le_mul_of_nonneg_left h₁ he.pos.le, mul_le_mul_of_nonneg_left hb hw.le]
  rw [integral_neg, integral_const_mul, integral_const_mul,heq] at hin
  linarith only [hin]

end RegularCapacity.Action
end
