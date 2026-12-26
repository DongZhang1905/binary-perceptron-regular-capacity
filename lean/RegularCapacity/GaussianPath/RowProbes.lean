import RegularCapacity.GaussianPath.DriftEnergy

/-!
# One countable test family for the row and column equations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Columns
open scoped Real
variable {q : ℕ → Probe}

structure RowTest extends Test where
  compact : HasCompactSupport f
  slope : HasCompactSupport d
  curvature : HasCompactSupport dd

namespace RowTest

def value (T : RowTest) : Trial := ⟨⟨T.f,T.cont⟩,T.compact⟩
def firstTest (T : RowTest) : Trial := ⟨⟨T.d,Ito.slope_cont T.toTest⟩,T.slope⟩
def secondTest (T : RowTest) : Trial := ⟨⟨T.dd,T.continuous⟩,T.curvature⟩

def triple (T : RowTest) : Bool × Bool → Trial
  | (false,_) => T.value
  | (true,false) => T.firstTest
  | (true,true) => T.secondTest

def zero : RowTest where
  f := 0
  d := 0
  dd := 0
  first x := hasDerivAt_const x _
  second x := hasDerivAt_const x _
  continuous := continuous_zero
  compact := HasCompactSupport.zero
  slope := HasCompactSupport.zero
  curvature := HasCompactSupport.zero

def probe (T : RowTest) (u : ℝ) : Probe where
  u := u
  col := Test.linear
  row := T.toTest
  first := T.slope.exists_bound_of_continuous (Ito.slope_cont _)
  second := T.curvature.exists_bound_of_continuous T.continuous

end RowTest

def ProbesRows (q : ℕ → Probe) : Prop :=
  ∃ F, TestDense RowTest.triple F ∧
    ∀ k j m, ∃ i, (q i).u = node k j ∧ (q i).row = (F m).toTest

theorem row_probes : ∃ q, ProbesRows q := by
  obtain ⟨F,hF⟩ := dense_trials RowTest.triple RowTest.zero (by
    rintro ⟨i,j⟩ y
    cases i <;> cases j <;> rfl)
  let q := fun i : ℕ => (F i.unpair.1).probe (node i.unpair.2.unpair.1 i.unpair.2.unpair.2)
  refine ⟨q,F,hF,fun k j m => ⟨Nat.pair m (Nat.pair k j),?_⟩⟩
  simp only [q,Nat.unpair_pair,RowTest.probe,and_self]

theorem all_probes : ∃ q, ProbesCols q ∧ ProbesRows q := by
  obtain ⟨r,F,hF,hr⟩ := row_probes
  obtain ⟨s,T,hT,hs⟩ := col_probes
  let q := fun i : ℕ => if i.unpair.1 = 0 then r i.unpair.2 else s i.unpair.2
  refine ⟨q,⟨T,hT,?_⟩,F,hF,?_⟩
  · intro k j m
    obtain ⟨i,hi⟩ := hs k j m
    exact ⟨Nat.pair 1 i,by simpa [q] using hi⟩
  intro k j m
  obtain ⟨i,hi⟩ := hr k j m
  exact ⟨Nat.pair 0 i,by simpa [q] using hi⟩

theorem row_identity (e : Obstruction.Experiment) (w : Sample e) (T : RowTest) (s : ℝ) :
    rowDefect e T.toTest 0 s w * e.aspect =
      rowMean e w s T.f - rowMean e w 0 T.f - flow e w .drift 0 s T.firstTest -
        flow e w .variance 0 s T.secondTest / 2 := by
  rw [drift_eq,variance_eq,rowMean,rowMean,driftFlow,varianceFlow,
    ← Spectral.avg_sub,← Spectral.avg_sub,← Spectral.avg_div,← Spectral.avg_sub,Spectral.avg]
  have hm := e.m_pos
  simp only [rowDefect,Pi.smul_apply,smul_eq_mul,Obstruction.Experiment.aspect]
  rw [div_eq_mul_inv,← mul_assoc,mul_right_comm e.m⁻¹,inv_mul_cancel₀ hm.ne',
    one_mul,← div_eq_mul_inv]
  rfl

end RegularCapacity.GaussianPath
end

/-!
# Weak row equation at every grid node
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

def balance (a : ℝ) (ν : ℝ → ProbabilityMeasure ℝ) (U : Primitive) (T : RowTest) (x : ℝ) :=
  a * (∫ y, T.f y ∂(ν x : Measure ℝ)) - a * (∫ y, T.f y ∂(ν 0 : Measure ℝ)) -
    U .drift T.firstTest x - U .variance T.secondTest x / 2

theorem Observed.probe_balance (h : Observed a E ω K q p t P ν U)
    (i : ℕ) (hi : (q i).u = x) (T : RowTest) (ht : (q i).row = T.toTest) :
    balance a ν U T x = 0 := by
  have hs := h.state x T.cont T.compact
  have h₀ := h.state 0 T.cont T.compact
  have he := h.row i
  simp only [errRow,hi,ht] at he
  have hlim := ((hs.sub h₀).sub (h.limit .drift T.firstTest x)).sub
    ((h.limit .variance T.secondTest x).div_const 2)
  have hh := he.mul h.regime.aspect
  rw [zero_mul] at hh
  refine tendsto_nhds_unique hlim (hh.congr fun j => ?_)
  simpa only [stateAt,phys_start,cumulative] using!
    row_identity (E j) (ω j) T (physical (E j) x)

theorem mean_perturb (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {F G : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hk : HasCompactSupport F) (hl : HasCompactSupport G)
    (he : ∀ y, |F y-G y| ≤ C) :
    |(∫ y, F y ∂μ)-(∫ y, G y ∂μ)| ≤ C := by
  rw [← integral_sub (hf.integrable_of_hasCompactSupport hk)
    (hg.integrable_of_hasCompactSupport hl),← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le (f := fun y => F y-G y)
    (integrable_const (μ := μ) C) (.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact he y)
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem Observed.cum_continuity (h : Observed a E ω K q p t P ν U) (b : Channel) (x : ℝ)
    (hf : ∀ z, |f z-g z| ≤ C) : |U b f x-U b g x| ≤ C * maxExpense a K :=
  le_of_tendsto ((h.limit b f x).sub (h.limit b g x)).abs (h.cum_compare b x hf)

theorem Observed.balance_diff (h : Observed a E ω K q p t P ν U) (T R : RowTest) (x : ℝ)
    (hf : ∀ y, |T.f y-R.f y| ≤ C)
    (hd : ∀ y, |T.d y-R.d y| ≤ C)
    (hdd : ∀ y, |T.dd y-R.dd y| ≤ C) :
    |balance a ν U T x - balance a ν U R x| ≤ C * (2*a + 3/2 * maxExpense a K) := by
  have hs (z) := abs_le.mp (mean_perturb (ν z : Measure ℝ) T.cont R.cont
    T.compact R.compact hf)
  have h1 := abs_le.mp (h.cum_continuity .drift x (f := T.firstTest) (g := R.firstTest) hd)
  have h2 := abs_le.mp (h.cum_continuity .variance x (f := T.secondTest) (g := R.secondTest) hdd)
  have h₀ := mul_le_mul_of_nonneg_left (hs 0).1 h.positive.le
  have h₁ := mul_le_mul_of_nonneg_left (hs 0).2 h.positive.le
  have h₂ := mul_le_mul_of_nonneg_left (hs x).1 h.positive.le
  have h₃ := mul_le_mul_of_nonneg_left (hs x).2 h.positive.le
  unfold balance
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h1,h2]

theorem Observed.node_balance (h : Observed a E ω K q p t P ν U)
    (hr : ProbesRows q) (T : RowTest) (k j : ℕ) : balance a ν U T (node k j) = 0 := by
  obtain ⟨F,hF,hq⟩ := hr
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let C := 2*a + 3/2 * maxExpense a K
  have hC : 0 < C := by
    have ha := h.positive
    have hm := h.maxExpense_pos
    unfold C
    positivity
  obtain ⟨m,hm⟩ := hF T _ (div_pos hε hC)
  obtain ⟨i,hi,he⟩ := hq k j m
  have hh := h.balance_diff T (F m) (node k j) (hm (false,false)) (hm (true,false))
    (hm (true,true))
  rw [h.probe_balance i hi (F m) he,sub_zero] at hh
  exact hh.trans (by rw [zero_add]; exact (div_mul_cancel₀ ε hC.ne').le)

end RegularCapacity.GaussianPath
end

/-!
# The weak equation at arbitrary times and its simultaneous derivative form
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

theorem Observed.balance_at (h : Observed a E ω K q p t P ν U) (hr : ProbesRows q)
    (T : RowTest) (hx : x ∈ Icc (0:ℝ) 2) : balance a ν U T x = 0 := by
  obtain ⟨v,hv⟩ := cells_cover hx
  have hs := h.read hv T.cont T.compact
  have hh := recover_mesh (g := fun k =>
    a * ∫ y, T.f y ∂(ν (node k (v k)) : Measure ℝ)) hs
      (fun k => h.state (node k (v k)) T.cont T.compact)
  obtain ⟨_,h1⟩ := h.lip .drift T.firstTest
  obtain ⟨_,h2⟩ := h.lip .variance T.secondTest
  have hl := (h1.continuous.tendsto x).comp hv.shrinks.left
  have hm := (h2.continuous.tendsto x).comp hv.shrinks.left
  have he := ((hh.sub_const (a * ∫ y, T.f y ∂(ν 0 : Measure ℝ))).sub hl).sub (hm.div_const 2)
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr fun k => (h.node_balance hr T k (v k)).symm)

def meanRow (D : RowData p) (f : ℝ → ℝ) (x : ℝ) := ∫ y, f y ∂D.ν x

def rowGenerator (D : RowData p) (T : RowTest) (x : ℝ) :=
  (∫ y, T.d y*D.g x y ∂D.ν x) + (∫ y, T.dd y ∂D.variance x)/2

def weakCurve (U : Primitive) (a : ℝ) (T : RowTest) (x : ℝ) :=
  T.f 0 + (U .drift T.firstTest x + U .variance T.secondTest x/2) / a

theorem Coupled.equation (h : Coupled a E ω K q p t P ν U D L) (hr : ProbesRows q)
    (T : RowTest) (hx : x ∈ Icc (0:ℝ) 2) :
    meanRow D T.f x = weakCurve U a T x := by
  have he := h.balance_at hr T hx
  rw [balance,h.start,integral_dirac] at he
  rw [meanRow,RowData.ν,h.fields.law,weakCurve,← sub_eq_iff_eq_add',
    eq_div_iff h.positive.ne']
  linarith only [he]

theorem lip_divide {R : NNReal} {f : ℝ → ℝ} (hf : LipschitzWith R f) (c : ℝ) :
    LipschitzWith ⟨(R:ℝ)/|c|,by positivity⟩ (fun x => f x / c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,← sub_div,abs_div,← Real.dist_eq]
  exact (div_le_div_of_nonneg_right (hf.dist_le_mul x y) (abs_nonneg c)).trans
    (le_of_eq (by change _ = (R:ℝ)/|c| * _; ring))

theorem Observed.weak_lip (h : Observed a E ω K q p t P ν U) (T : RowTest) :
    ∃ K, LipschitzWith K (weakCurve U a T) := by
  obtain ⟨_,h1⟩ := h.lip .drift T.firstTest
  obtain ⟨_,h2⟩ := h.lip .variance T.secondTest
  exact ⟨_,(LipschitzWith.const (T.f 0)).add (lip_divide (h1.add (lip_divide h2 2)) a)⟩

theorem Coupled.weak_derivative (h : Coupled a E ω K q p t P ν U D L) :
    ∀ᵐ x ∂window, ∀ T : RowTest, HasDerivAt (weakCurve U a T) (rowGenerator D T x) x := by
  filter_upwards [h.fields.reads] with x hx
  intro T
  have h1 := (hx.1 .drift T.firstTest).hasDerivAt
  have h2 := (hx.1 .variance T.secondTest).hasDerivAt
  have he := (((h1.add (h2.div_const 2)).div_const a).const_add (T.f 0))
  rw [hx.2.1.eval,hx.2.2.eval] at he
  have hν : D.ν x = (ν x : Measure ℝ) := by rw [RowData.ν,h.fields.law]
  rw [rowGenerator,hν]
  rw [mul_div_assoc,← mul_add,mul_div_cancel_left₀ _ h.positive.ne'] at he
  exact he

end RegularCapacity.GaussianPath
end

/-!
# Continuity of the row state under compactly supported continuous tests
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

theorem Synchronized.varying_row (h : Synchronized a E ω K q p t)
    {z : ℕ → ℝ} (hj : ∀ k, v k < count k)
    (hz : ∀ k, z k ∈ Icc (node k (v k)) (node k (v k+1))) {f : ℝ → ℝ} (hf : Modulus univ f) :
    Tendsto (fun r : ℕ × ℕ => stateAt E ω (z r.1) f r.2-readRow E ω v f r) refineLimit (𝓝 0) := by
  have hw : Tendsto (fun r : ℕ × ℕ => 6*K*meshWidth r.1) refineLimit (𝓝 0) := by
    refine iterated_limit (g := fun k => 6*K*meshWidth k) (.of_forall fun _ =>
      tendsto_const_nhds) ?_
    simpa only [mul_zero] using width_zero.const_mul (6*K)
  unfold stateAt readRow rowMean
  refine hf.averages (I := ℕ × ℕ) (ι := fun r => Fin (E r.2).rows)
    (n := fun r => (E r.2).n) (l := refineLimit) (u := fun r i => rowValue (E r.2) i (physical (E r.2) (z r.1)) (ω r.2))
    (w := fun r i => rowValue (E r.2) i (leftAt E v r) (ω r.2))
    (fun r => (E r.2).n_pos) h.positive.le h.card (fun _ _ => trivial) (fun _ _ => trivial)
    hw ?_
  refine eventually_curry_iff.2 (.of_forall fun k => ?_)
  filter_upwards [h.clocks k,h.design k] with i hc hy
  exact margin_displacement (E i) (s := physical (E i) (z k)) h.bound hc hy (hj k)
    ⟨phys_mono (E i) (hz k).1,phys_mono (E i) (hz k).2⟩


def measured (a : ℝ) (ν : ℝ → ProbabilityMeasure ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  a * ∫ y, f y ∂(ν x : Measure ℝ)

theorem Marginals.small_cells (h : Marginals a E ω K q p t P ν)
    {f : ℝ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ j < count k, ∀ y ∈ Icc (node k j) (node k (j+1)),
      dist (measured a ν f y) (measured a ν f (node k j)) < ε := by
  by_contra! he
  choose v hv z hz he using he
  have ht := h.varying_row hv hz (compact_modulus hf hk)
  have hh := recover_mesh (g := fun k => measured a ν f (z k)-measured a ν f (node k (v k)))
    ht (fun k => (h.state (z k) hf hk).sub (h.state (node k (v k)) hf hk))
  obtain ⟨k,hk'⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
  rw [Real.dist_eq,sub_zero,← Real.dist_eq] at hk'
  exact (he k).not_gt hk'

theorem cell_near (x : ℝ) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ j < count k, y ∈ Icc (node k j) (node k (j+1)) →
      x ∈ Icc (node k j) (node k (j+1)) := by
  refine (eventually_all_finite (finite_Iio (count k))).mpr ?_
  intro j _
  by_cases hx : x ∈ Icc (node k j) (node k (j+1))
  · exact .of_forall fun _ _ => hx
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  exact fun h => (hy h).elim

theorem Marginals.measured_cont (h : Marginals a E ω K q p t P ν)
    {f : ℝ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    ContinuousOn (measured a ν f) (Icc (0:ℝ) 2) := by
  intro x _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k,hh⟩ := h.small_cells hf hk (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (cell_near x k)]
    with y hy hxy
  obtain ⟨v,hv⟩ := cells_cover hy
  have h₁ := hh _ (hv.cell k) y (hv.mem k)
  have h₂ := hh _ (hv.cell k) x (hxy _ (hv.cell k) (hv.mem k))
  rw [dist_comm] at h₂
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))

theorem Coupled.continuous_mean (h : Coupled a E ω K q p t P ν U D L)
    {f : ℝ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    ContinuousOn (meanRow D f) (Icc (0:ℝ) 2) := by
  apply ((h.measured_cont hf hk).div_const a).congr
  intro x _
  dsimp only [meanRow,RowData.ν,measured]
  rw [h.fields.law,mul_div_cancel_left₀ _ h.positive.ne']

end RegularCapacity.GaussianPath
end
