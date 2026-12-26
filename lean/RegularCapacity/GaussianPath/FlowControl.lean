import RegularCapacity.GaussianPath.Flow

/-!
# Control of flux primitives at fixed times and over subintervals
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

def cumulative (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (b : Channel)
    (x : ℝ) (f : Trial) (i : ℕ) :=
  flow (E i) (ω i) b 0 (physical (E i) x) f

def expense (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (B x y : ℝ) (i : ℕ) :=
  effort (E i) (ω i) (physical (E i) x) (physical (E i) y) B

def maxExpense (a K : ℝ) := (2*K+1)*2 + 2*(a+1)
def maxRate (a K : ℝ) := (2*K+1) + 2*a

theorem trial_bound (f : Trial) : ∃ C : ℝ, 0 < C ∧ ∀ y, |f y| ≤ C := by
  obtain ⟨B,hb⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),fun y => by
    rw [← Real.norm_eq_abs]
    exact (hb y).trans (le_max_left _ _)⟩

theorem cumulative_delta (b : Channel) (hxy : x ≤ y) (f : Trial) (i : ℕ) :
    cumulative E ω b y f i - cumulative E ω b x f i =
      flow (E i) (ω i) b (physical (E i) x) (physical (E i) y) f :=
  flow_delta _ _ b (phys_mem _ _).1 (phys_mono _ hxy) (phys_mem _ _).2 f.continuous

theorem Selected.maxExpense_pos (h : Selected a E ω K q) : 0 < maxExpense a K := by
  have := h.bound
  have := h.positive
  unfold maxExpense
  positivity

theorem Selected.maxRate_pos (h : Selected a E ω K q) : 0 < maxRate a K := by
  have := h.bound
  have := h.positive
  unfold maxRate
  positivity

theorem Selected.prefix_effort (h : Selected a E ω K q) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, effort (E i) (ω i) 0 s K ≤ maxExpense a K := by
  filter_upwards [h.trace_cap,h.regime.aspect.eventually_lt_const (lt_add_one _)] with i hi ha
  intro s hs
  have he := mass_delta (E i) hs.1 hs.2 le_rfl (ω i)
  have hm := mass_pos (E i) s 1 (ω i)
  rw [← he] at hm
  have hk : 0 ≤ 2*K+1 := by have := h.bound; positivity
  have hn : 0 < (E i).aspect := div_pos (E i).m_pos (E i).n_pos
  rw [effort,sub_zero,maxExpense]
  refine add_le_add (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (sub_nonneg.1 hm) (E i).n_pos.le).trans hi) hk) ?_
  exact (mul_le_of_le_one_right (by positivity) hs.2).trans
    (mul_le_mul_of_nonneg_left ha.le (by norm_num))

theorem Selected.cum_cap (h : Selected a E ω K q) (b : Channel) (x : ℝ)
    (hf : ∀ z, |f z| ≤ C) :
    ∀ᶠ i in atTop, |cumulative E ω b x f i| ≤ C * maxExpense a K := by
  filter_upwards [h.prefix_effort,h.design 0] with i hi hd
  have hs := phys_mem (E i) x
  exact (flow_bound _ _ b h.bound le_rfl hs.1 hs.2
    (fun u hu => hd.2.1 u ⟨hu.1,hu.2.trans hs.2⟩) hf).trans
      (mul_le_mul_of_nonneg_left (hi _ hs) ((abs_nonneg _).trans (hf 0)))

theorem Selected.cum_compare (h : Selected a E ω K q) (b : Channel) (x : ℝ)
    (hf : ∀ z, |f z-g z| ≤ C) :
    ∀ᶠ i in atTop, |cumulative E ω b x f i - cumulative E ω b x g i| ≤ C * maxExpense a K := by
  filter_upwards [h.cum_cap b x (f := f-g) hf] with i hi
  rw [cumulative,cumulative,flow_sub _ _ b le_rfl (phys_mem _ _).2
    (f := ⇑f) (g := ⇑g) f.continuous g.continuous]
  exact hi

end RegularCapacity.GaussianPath
end

/-!
# Continuity in clock time after dimension tends to infinity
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

def fee (a B : ℝ) (p t : ℝ → ℝ) (x y : ℝ) :=
  (2*B+1)*(t y-t x) + 2*a*(p y-p x)

theorem Synchronized.cost (h : Synchronized a E ω K q p t) (B : ℝ) (hxy : x ≤ y) :
    Tendsto (expense E ω B x y) atTop (𝓝 (fee a B p t x y)) := by
  have hm := h.mass (tendsto_const_nhds (x := x)) (tendsto_const_nhds (x := y))
    (.of_forall fun _ => hxy)
  exact (hm.const_mul (2*B+1)).add
    ((h.regime.aspect.const_mul 2).mul ((h.phys y).sub (h.phys x)))

theorem Synchronized.cost_le (h : Synchronized a E ω K q p t) (hxy : x ≤ y) :
    fee a K p t x y ≤ maxRate a K*(y-x) := by
  have ht : t y - t x ≤ y-x := by
    have hi := h.pair.var.lip.dist_le_mul y x
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg (sub_nonneg.2 (h.pair.var.mono hxy))] using hi
  have hp : p y - p x ≤ y-x := by
    have hi := h.pair.phys.lip.dist_le_mul y x
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg (sub_nonneg.2 (h.pair.phys.mono hxy))] using hi
  rw [fee,maxRate,add_mul (2*K+1) (2*a)]
  have hK := h.bound
  have ha := h.positive
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (mul_le_mul_of_nonneg_left hp (by positivity))

theorem Selected.interval_cost (h : Selected a E ω K q) (b : Channel) (hxy : x ≤ y)
    (hf : ∀ z, |f z| ≤ C) :
    ∀ᶠ i in atTop, |cumulative E ω b y f i-cumulative E ω b x f i| ≤
      C * expense E ω K x y i := by
  filter_upwards [h.design 0] with i hi
  rw [cumulative_delta b hxy]
  have hs := (phys_mem (E i) x).1
  have hr := (phys_mem (E i) y).2
  exact flow_bound (E i) (ω i) b h.bound hs (phys_mono _ hxy) hr
    (fun u hu => hi.2.1 _ ⟨hs.trans hu.1,hu.2.trans hr⟩) hf

theorem Synchronized.extend_time (h : Synchronized a E ω K q p t)
    (hh : ∀ z : ℚ, ∃ v, Tendsto (cumulative E ω b z f) atTop (𝓝 v)) (x : ℝ) :
    ∃ v, Tendsto (cumulative E ω b x f) atTop (𝓝 v) := by
  obtain ⟨C,hC,hf⟩ := trial_bound f
  have hd := mul_pos hC h.maxRate_pos
  apply limit_approx
  intro ε hε
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (lt_add_of_pos_right x (div_pos hε hd))
  obtain ⟨v,hv⟩ := hh z
  have he : C * fee a K p t x z < ε := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.cost_le hz.le) hC.le)
    rw [← mul_assoc,← lt_div_iff₀' hd]
    linarith only [hz']
  refine ⟨_,v,hv,?_⟩
  filter_upwards [h.interval_cost b hz.le hf,((h.cost K hz.le).const_mul C).eventually_lt_const he]
    with i hi hg
  rw [abs_sub_comm]
  exact hi.trans hg.le

end RegularCapacity.GaussianPath
end

/-!
# A simultaneous subsequence for both integrated fluxes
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

abbrev Primitive := Channel → Trial → ℝ → ℝ

structure Observed (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) (p t : ℝ → ℝ) (P : Path) (ν : ℝ → ProbabilityMeasure ℝ)
    (U : Primitive) : Prop extends Anchored a E ω K q p t P ν where
  limit : ∀ b f x, Tendsto (cumulative E ω b x f) atTop (𝓝 (U b f x))

theorem Selected.extend_space (h : Selected a E ω K q)
    {F : ℕ → Trial} (hF : ∀ f : Trial, ∀ ε : ℝ, 0 < ε → ∃ j, ∀ y, |f y - (F j) y| ≤ ε)
    (hh : ∀ j, ∃ z, Tendsto (cumulative E ω b x (F j)) atTop (𝓝 z)) (f : Trial) :
    ∃ z, Tendsto (cumulative E ω b x f) atTop (𝓝 z) := by
  refine limit_approx fun ε hε => ?_
  obtain ⟨j,hj⟩ := hF f _ (div_pos hε h.maxExpense_pos)
  obtain ⟨z,hz⟩ := hh j
  have he := h.cum_compare b x (f := f) (g := F j) hj
  rw [div_mul_cancel₀ _ h.maxExpense_pos.ne'] at he
  exact ⟨_,z,hz,he⟩

theorem Anchored.extract_flows (h : Anchored a E ω K q p t P ν) :
    ∃ (r : ℕ → ℕ) (U : Primitive), StrictMono r ∧
      Observed a (E ∘ r) (fun i => ω (r i)) K q p t P ν U := by
  obtain ⟨F,hF⟩ := dense_single
  let I := Channel × ℚ × ℕ
  let d := fun n (i : I) => cumulative E ω i.1 i.2.1 (F i.2.2) n
  have hd (i : I) : ∃ C, ∀ᶠ n in atTop, |d n i| ≤ C := by
    obtain ⟨C,_,hc⟩ := trial_bound (F i.2.2)
    exact ⟨_,h.cum_cap i.1 (i.2.1:ℝ) (f := F i.2.2) hc⟩
  obtain ⟨r,g,hr,hg⟩ := extract_countable d hd
  have hs := h.subseq hr.tendsto_atTop
  have hl (b : Channel) (f : Trial) (x : ℝ) :
      ∃ v, Tendsto (cumulative (E ∘ r) (fun i => ω (r i)) b x f) atTop (𝓝 v) := by
    refine hs.toSynchronized.extend_time (b := b) (f := f) ?_ x
    intro z
    refine hs.toSelected.extend_space (b := b) (x := z) hF ?_ f
    intro j
    refine ⟨g (b,z,j),?_⟩
    simpa only [d,cumulative,Function.comp_apply] using! hg (b,z,j)
  choose U hU using hl
  exact ⟨r,U,hr,hs,hU⟩

theorem with_flows (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Remaining.Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (hq : ProbesCols q) :
    ∃ (E' : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E' i)) (K : ℝ) (p t : ℝ → ℝ)
      (P : Path) (ν : ℝ → ProbabilityMeasure ℝ) (U : Primitive), Observed a E' ω K q p t P ν U := by
  obtain ⟨E',ω,K,p,t,P,ν,h⟩ := with_marginals ha hr hc hq
  obtain ⟨r,U,_,hU⟩ := h.extract_flows
  exact ⟨_,_,K,p,t,P,ν,U,hU⟩

end RegularCapacity.GaussianPath
end

/-!
# The limiting fluxes act linearly on spatial tests and are Lipschitz in time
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
variable {U : Primitive}
namespace Observed
variable (h : Observed a E ω K q p t P ν U)
include h

theorem interval (b : Channel) (f : Trial) (hxy : x ≤ y) :
    Tendsto (fun i => flow (E i) (ω i) b (physical (E i) x) (physical (E i) y) f)
      atTop (𝓝 (U b f y-U b f x)) :=
  ((h.limit b f y).sub (h.limit b f x)).congr (cumulative_delta b hxy f)

theorem zero (b : Channel) (f : Trial) : U b f 0 = 0 := by
  apply tendsto_nhds_unique (h.limit b f 0)
  apply tendsto_const_nhds.congr
  intro i
  simp [cumulative,phys_start,flow,transport,avg]

theorem sub (b : Channel) (f g : Trial) (x : ℝ) :
    U b (f-g) x = U b f x - U b g x := by
  refine tendsto_nhds_unique (h.limit b _ _) (((h.limit b f x).sub (h.limit b g x)).congr ?_)
  intro i
  exact flow_sub (E i) (ω i) b le_rfl (phys_mem (E i) x).2
    (f := ⇑f) (g := ⇑g) f.continuous g.continuous

theorem smul (b : Channel) (c : ℝ) (f : Trial) (x : ℝ) :
    U b (c • f) x = c * U b f x := by
  refine tendsto_nhds_unique (h.limit b _ _) (((h.limit b f x).const_mul c).congr ?_)
  intro i
  exact (flow_smul (E i) (ω i) b 0 _ c f).symm

theorem variance_mono (hf : 0 ≤ f) : Monotone (U .variance f) := by
  intro x y hxy
  refine sub_nonneg.mp (ge_of_tendsto (h.interval .variance f hxy) ?_)
  exact .of_forall fun i => flow_pos _ _ _ _ (f := ⇑f) hf

theorem increment (b : Channel) (hxy : x ≤ y) (hf : ∀ z, |f z| ≤ C) :
    |U b f y - U b f x| ≤ C * maxRate a K * (y-x) := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.cost_le hxy)
    ((abs_nonneg _).trans (hf 0)))
  exact le_of_tendsto_of_tendsto ((h.limit b f y).sub (h.limit b f x)).abs
    ((h.cost K hxy).const_mul C) (h.interval_cost b hxy hf)

theorem lipschitz (b : Channel) (hf : ∀ z, |f z| ≤ C) :
    LipschitzWith ⟨C * maxRate a K,mul_nonneg ((abs_nonneg _).trans (hf 0)) h.maxRate_pos.le⟩
      (U b f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rcases le_total y x with hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    exact h.increment b hx hf
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hx)]
  exact h.increment b hx hf

theorem lip (b : Channel) (f : Trial) : ∃ L, LipschitzWith L (U b f) := by
  obtain ⟨_,_,hf⟩ := trial_bound f
  exact ⟨_,h.lipschitz b hf⟩

end Observed

end RegularCapacity.GaussianPath
end
