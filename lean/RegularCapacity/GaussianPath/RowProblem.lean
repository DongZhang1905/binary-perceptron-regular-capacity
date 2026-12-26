import RegularCapacity.GaussianPath.RowProbes

/-!
# A deterministic weak problem distilled from the Gaussian experiments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}
variable {U : Primitive} {D : RowData p} {L : Remaining.Limit window a}

def rowPrice (D : RowData p) (t : ℝ → ℝ) (x : ℝ) :=
  (∫ y, (D.g x y)^2 ∂D.ν x) / deriv p x +
  (∫ y, loss (deriv (fun r => p r * t r) x * D.state x y) (D.sigma x y) ∂D.common x) / p x

def funds (P : Path) (t : ℝ → ℝ) (x : ℝ) := deriv t x * (P.h (t x))^2

theorem Coupled.price (h : Coupled a E ω K q p t P ν U D L) :
    ∀ᵐ x ∂window, a * rowPrice D t x ≤ funds L.path t x := by
  filter_upwards [h.joint,L.link.data] with x hi hd
  rcases (h.pair.phys.mem x).1.eq_or_lt with hp|hp
  · have hz : deriv p x = 0 :=
      (show IsMinOn p univ x from fun y _ => hp.ge.trans (h.pair.phys.mem y).1).isLocalMin
        (univ_mem) |>.deriv_eq_zero
    rw [rowPrice,hz,← hp,div_zero,div_zero,add_zero,mul_zero]
    exact mul_nonneg h.pair.var.mono.deriv_nonneg (sq_nonneg _)
  have hx : 0 < L.link.C.p x := by
    change 0 < L.C.p x
    rwa [h.clock,h.pair.physical]
  obtain ⟨_,ha,_,_,_,he⟩ := hd hx
  have hb := hi hx
  rw [ha,Rates.budget] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left he (L.link.R x).time)
  change a * (L.R x).cost ≤ (L.R x).T * (L.path.h (L.C.t x))^2 at hh
  rw [h.rates,h.clock] at hh
  have ht : RowData.tracker (p x) = p x := ite_eq_left hp
  change a * ((∫ y, D.g x y^2 ∂D.ν x) / deriv p x +
    (∫ y, loss (deriv (fun r => p r*t r) x * D.state x y) (D.sigma x y) ∂D.common x) /
    RowData.tracker (p x)) ≤ funds L.path t x at hh
  rw [ht] at hh
  exact hh

theorem Coupled.weak (h : Coupled a E ω K q p t P ν U D L) (hr : ProbesRows q) :
    ∀ᵐ x ∂window, ∀ T : RowTest, HasDerivAt (meanRow D T.f) (rowGenerator D T x) x := by
  have hw : ∀ᵐ x ∂window, x ∈ Ioo (0:ℝ) 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (show ∀ᵐ x ∂window, x ≠ 2 from by rw [ae_iff]; simp)] with x hx hn
    exact ⟨hx.1,hx.2.lt_of_ne hn⟩
  filter_upwards [h.weak_derivative,hw] with x he hx
  intro T
  refine (he T).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact h.equation hr T (Ioo_subset_Icc_self hy)

theorem Coupled.time_bound (h : Coupled a E ω K q p t P ν U D L) (hr : ProbesRows q)
    (T : RowTest) (hd : ∀ y, |T.d y| ≤ C) (hh : ∀ y, |T.dd y| ≤ C)
    (hx : x ∈ Icc (0:ℝ) 2) (hy : y ∈ Icc (0:ℝ) 2) :
    |meanRow D T.f y-meanRow D T.f x| ≤ C*(maxRate a K/a*2)*|y-x| := by
  have hi := (h.lipschitz .drift (f := T.firstTest) hd).norm_sub_le y x
  have hj := (h.lipschitz .variance (f := T.secondTest) hh).norm_sub_le y x
  have h₁ : |U .drift T.firstTest y - U .drift T.firstTest x| ≤ C * maxRate a K * |y-x| := by
    simpa only [Real.norm_eq_abs] using! hi
  have h₂ : |U .variance T.secondTest y - U .variance T.secondTest x| ≤
      C * maxRate a K * |y-x| := by simpa only [Real.norm_eq_abs] using! hj
  rw [h.equation hr T hy,h.equation hr T hx,weakCurve,weakCurve,add_sub_add_left_eq_sub,
    ← sub_div,abs_div,abs_of_pos h.positive,div_le_iff₀ h.positive]
  have he : C*(maxRate a K/a*2)*|y-x| * a = 2*(C*maxRate a K*|y-x|) := by
    have ha := h.positive
    field_simp
  rw [he,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,(abs_nonneg _).trans h₁]

end RegularCapacity.GaussianPath
end

/-!
# The complete deterministic row and column data from small signing cost
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}
variable {U : Primitive} {D : RowData p} {L : Remaining.Limit window a}

structure Evolution (a : ℝ) (p t : ℝ → ℝ) (D : RowData p) (P : Path) (B : ℝ) : Prop where
  pos : 0 < a
  nonneg : 0 ≤ B
  clocks : Pair p t
  full : Full P
  start : D.ν 0 = Measure.dirac 0
  terminal : ∀ᵐ y ∂D.ν 2, 0 ≤ y
  moment : ∀ x, MemLp id 2 (D.ν x) ∧ (∫ y, y^2 ∂D.ν x) ≤ B
  mass : ∀ x, (D.variance x).real univ ≤ B
  drift : ∀ x, a * (∫ y, D.g x y ^ 2 ∂D.ν x) ≤ deriv p x * deriv t x
  still : ∀ x, p x = 0 → D.variance x = 0
  test : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    ContinuousOn (meanRow D f) (Icc (0:ℝ) 2)
  time : ∀ (T : RowTest) {C : ℝ}, (∀ y, |T.d y| ≤ C) → (∀ y, |T.dd y| ≤ C) →
    ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2,
      |meanRow D T.f y - meanRow D T.f x| ≤ C*B*|y-x|
  equation : ∀ᵐ x ∂window, ∀ T : RowTest, HasDerivAt (meanRow D T.f) (rowGenerator D T x) x
  budget : ∀ᵐ x ∂window, a * rowPrice D t x ≤ funds P t x

theorem Coupled.evolution (h : Coupled a E ω K q p t P ν U D L) (hr : ProbesRows q) :
    Evolution a p t D L.path (maxRate a K/a*2) := by
  have hm := (div_pos h.maxRate_pos h.positive).le
  have he (x) : D.ν x = (ν x : Measure ℝ) := by rw [RowData.ν,h.fields.law]
  refine ⟨h.positive,mul_nonneg hm (by norm_num),h.pair,L.full,
    (he 0).trans h.start,?_,?_,?_,h.fields.cost,h.fields.stopped,
    fun _ => h.continuous_mean,fun T _ hd hh _ hx _ hy => h.time_bound hr T hd hh hx hy,
    h.weak hr,h.price⟩
  · rw [he]; exact h.terminal
  · intro x
    rw [he]
    refine ⟨(h.second x).1,(h.second x).2.trans ?_⟩
    have hk := h.bound
    have ha := h.positive
    unfold maxRate
    field_simp
    linarith
  · intro x
    exact (h.fields.bound x).trans (le_mul_of_one_le_right hm (by norm_num))

theorem evolution_of_small (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Remaining.Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) :
    ∃ (p t : ℝ → ℝ) (D : RowData p) (P : Path) (B : ℝ), Evolution a p t D P B := by
  obtain ⟨_,hcol,hrow⟩ := all_probes
  obtain ⟨_,_,_,p,t,_,_,_,D,L,h⟩ := joint_budget ha hr hc hcol
  exact ⟨p,t,D,L.path,_,h.evolution hrow⟩

end RegularCapacity.GaussianPath
end

/-!
# Smooth spatial truncations which preserve linear-growth bounds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Columns
open scoped Real
variable {T : Test} {x y c C : ℝ}

def testProduct (T R : Test) : Test where
  f := T.f * R.f
  d y := T.d y * R.f y + T.f y * R.d y
  dd y := T.dd y * R.f y + T.d y * R.d y + (T.d y * R.d y + T.f y * R.dd y)
  first y := (T.first y).mul (R.first y)
  second y := ((T.second y).mul (R.first y)).add ((T.first y).mul (R.second y))
  continuous := by
    have hd := Ito.slope_cont T
    have hr := Ito.slope_cont R
    exact ((T.continuous.mul R.cont).add (hd.mul hr)).add
      ((hd.mul hr).add (T.cont.mul R.continuous))

def localTest (T : Test) (h : HasCompactSupport T.f) : RowTest := by
  have hd : deriv T.f = T.d := funext fun y => (T.first y).deriv
  have hh : deriv T.d = T.dd := funext fun y => (T.second y).deriv
  have hs : HasCompactSupport T.d := hd ▸ h.deriv
  exact ⟨T,h,hs,hh ▸ hs.deriv⟩

def unitBump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def bumpTest : Test := by
  have hc : ContDiff ℝ (1+1) unitBump := unitBump.contDiff (n := 2)
  obtain ⟨hd,_,hs⟩ := contDiff_succ_iff_deriv.1 hc
  exact ⟨unitBump,deriv unitBump,deriv (deriv unitBump),fun y => (hd y).hasDerivAt,
    fun y => (hs.differentiable one_ne_zero y).hasDerivAt,hs.continuous_deriv le_rfl⟩

def radiusInv (n : ℕ) := ((n:ℝ)+1)⁻¹

theorem radius_inv (n : ℕ) : radiusInv n ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold radiusInv; positivity,inv_le_one_of_one_le₀ (by simp)⟩

def mask (n : ℕ) := bumpTest.dilate (radiusInv n)

theorem mask_small (n : ℕ) (y : ℝ) : |(mask n).f y| ≤ 1 :=
  (abs_of_nonneg (show 0 ≤ (mask n).f y from unitBump.nonneg)).le.trans unitBump.le_one

theorem mask_compact (n : ℕ) : HasCompactSupport (mask n).f :=
  unitBump.hasCompactSupport.comp_homeomorph
    (Homeomorph.mulLeft₀ (radiusInv n) (radius_inv n).1.ne')

def truncate (T : Test) (n : ℕ) : RowTest :=
  localTest (testProduct T (mask n)) (mask_compact n).mul_left

theorem mask_one (y : ℝ) : ∀ᶠ n in atTop, (mask n).f =ᶠ[𝓝 y] fun _ => 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)] with n hn
  have hh : |y| < (n:ℝ)+1 := lt_of_le_of_lt hn (lt_add_one _)
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hh)] with z hz
  apply unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_mul,
    abs_of_pos (radius_inv n).1]
  exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < n+1)).2 (by simpa [unitBump] using hz.le)

theorem trunc_exact (T : Test) (y : ℝ) :
    ∀ᶠ n in atTop, (truncate T n).f y = T.f y ∧
      (truncate T n).d y = T.d y ∧ (truncate T n).dd y = T.dd y := by
  filter_upwards [mask_one y] with n hn
  let R := (truncate T n).toTest
  have h : R.f =ᶠ[𝓝 y] T.f := by
    filter_upwards [hn] with z hz
    change T.f z * (mask n).f z = _
    rw [hz,mul_one]
  have he : R.d =ᶠ[𝓝 y] T.d := by
    simpa only [show deriv R.f = R.d from funext fun _ => (R.first _).deriv,
      show deriv T.f = T.d from funext fun _ => (T.first _).deriv] using h.deriv
  exact ⟨h.self_of_nhds,he.self_of_nhds,
    (R.second y).deriv.symm.trans (he.deriv_eq.trans (T.second y).deriv)⟩

end RegularCapacity.GaussianPath
end

/-!
# Uniform derivative estimates for spatial truncations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Columns
open scoped Real
variable {T : Test} {x y c C : ℝ}

theorem support_slope {f : ℝ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |f y| * (1+|y|) ≤ B := by
  have hs : HasCompactSupport (fun y => f y * (1 + |y|)) :=
    hk.mul_right (f' := fun y => 1+|y|)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous
    (hf.mul (continuous_const.add continuous_abs))
  refine ⟨B,(norm_nonneg _).trans (hB 0),fun y => ?_⟩
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (show 0 ≤ 1+|y| by positivity)] using hB y

def MaskBound (B : ℝ) := 0 ≤ B ∧ ∀ n y,
  |(mask n).d y| * (1+|y|) ≤ B ∧ |(mask n).dd y| * (1+|y|) ≤ B

theorem mask_bound : ∃ B, MaskBound B := by
  let T := localTest bumpTest unitBump.hasCompactSupport
  obtain ⟨A,hA,ha⟩ := support_slope (Ito.slope_cont T.toTest) T.slope
  obtain ⟨B,_,hb⟩ := support_slope T.continuous T.curvature
  refine ⟨max A B,hA.trans (le_max_left _ _),fun n y => ?_⟩
  have hn := (radius_inv n).1
  have hr := (radius_inv n).2
  have hh : radiusInv n*(1+|y|) ≤ 1+|radiusInv n*y| := by
    rw [abs_mul,abs_of_pos hn,mul_add,mul_one]
    exact add_le_add_left hr _
  change |T.d (radiusInv n*y)*radiusInv n| * (1+|y|) ≤ _ ∧
    |T.dd (radiusInv n*y)*radiusInv n^2| * (1+|y|) ≤ _
  rw [abs_mul,abs_of_pos hn,mul_assoc,abs_mul (T.dd _) _,abs_of_nonneg (sq_nonneg (radiusInv n)),mul_assoc |T.dd (radiusInv n*y)|]
  refine ⟨(mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
    ((ha _).trans (le_max_left _ _)),?_⟩
  have hd := (mul_le_mul_of_nonneg_right (pow_le_of_le_one hn.le hr
    (by decide : (2:ℕ) ≠ 0)) (by positivity : 0 ≤ 1+|y|)).trans hh
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ((hb _).trans (le_max_right _ _))

structure Growth (T : Test) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  value : ∀ y, |T.f y| ≤ C*(1+|y|)
  first : ∀ y, |T.d y| ≤ C
  second : ∀ y, |T.dd y| ≤ C

theorem Growth.truncate {B : ℝ} (h : Growth T C) (hb : MaskBound B) (n : ℕ) (y : ℝ) :
    |(truncate T n).d y| ≤ C+3*(C*B) ∧ |(truncate T n).dd y| ≤ C+3*(C*B) := by
  have hv := h.nonneg
  have hk := mul_nonneg hv hb.1
  have h₁ : |T.d y * (mask n).f y| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_small _ _)).trans (h.first _)
  have h₂ : |T.dd y * (mask n).f y| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_small _ _)).trans (h.second _)
  have h₃ : |T.d y * (mask n).d y| ≤ C*B := by
    rw [abs_mul]
    exact mul_le_mul (h.first _) ((le_mul_of_one_le_right (abs_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg y))).trans (hb.2 n y).1) (abs_nonneg _) hv
  have hh (z : ℝ) (hz : |z| * (1+|y|) ≤ B) : |T.f y * z| ≤ C*B := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (h.value y) (abs_nonneg _)).trans ?_
    rw [mul_assoc,mul_comm (1+|y|)]
    exact mul_le_mul_of_nonneg_left hz hv
  constructor
  · exact (abs_add_le _ _).trans ((add_le_add h₁ (hh _ (hb.2 n y).1)).trans (by linarith only [hk]))
  · exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₂ h₃))
      ((abs_add_le _ _).trans (add_le_add h₃ (hh _ (hb.2 n y).2)))).trans (le_of_eq (by ring)))

end RegularCapacity.GaussianPath
end
