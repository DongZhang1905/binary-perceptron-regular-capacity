import RegularCapacity.GaussianPath.LocalRates

/-!
# Derivatives along covering cells, with dimension taken first
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open LimitClock Endpoint
variable {v : ℕ → ℕ} {x : ℝ}

theorem Covers.slope (hv : Covers v x) {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d x) :
    Tendsto (fun k => (f (node k (v k+1))-f (node k (v k)))/meshWidth k) atTop (𝓝 d) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := h.isLittleO.bound (half_pos hε)
  filter_upwards [hv.shrinks.left.eventually ht,hv.shrinks.right.eventually ht]
    with k hl hr
  have hi := (hv.mem k).1
  have hj := (hv.mem k).2
  dsimp only [smul_eq_mul] at hl hr
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hi)] at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hj)] at hr
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  rw [Real.dist_eq,div_sub' (width_pos k).ne',abs_div,abs_of_pos (width_pos k),
    div_lt_iff₀ (width_pos k),abs_lt]
  rw [node_succ] at hr₁ hr₂ ⊢
  constructor <;> linarith only [hl₁,hl₂,hr₁,hr₂,mul_pos hε (width_pos k)]

theorem Covers.differentiate (hv : Covers v x) {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt f d x) (hf : ∀ k j, Tendsto (fun i => F i (node k j)) atTop (𝓝 (f (node k j)))) :
    Tendsto (fun r : ℕ × ℕ =>
      (F r.2 (node r.1 (v r.1+1))-F r.2 (node r.1 (v r.1)))/meshWidth r.1)
      refineLimit (𝓝 d) :=
  iterated_limit (.of_forall fun k => ((hf k (v k+1)).sub (hf k (v k))).div_const _)
    (hv.slope h)

end RegularCapacity.GaussianPath
end

/-!
# The three rates seen by the empirical spectral inequality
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
variable (h : Synchronized a E ω K q p t) {l d z : ℝ → ℝ}

def referenceStep {m n : ℕ} (b : Block (Fin m) (Fin n) ℝ) (N : ℝ) :=
  (b.p+b.P)*(b.t+b.T N)-b.p*b.t

include h
theorem Synchronized.length_rate (hv : Covers v x) (hp : DifferentiableAt ℝ p x) :
    Tendsto (fun r => (tested E ω v l d z r).P/meshWidth r.1)
      refineLimit (𝓝 (h.pair.clock.P x)) := by
  refine (hv.differentiate (F := fun i => physical (E i)) hp.hasDerivAt
    (fun k j => h.phys (node k j))).congr ?_
  intro r
  rw [tested,meshBlock,block_p _ ((times_partition _ _).bounds (hv.cell r.1)).2.1]
  rfl

theorem Synchronized.mass_cell (k j : ℕ) :
    Tendsto (fun i => (meshBlock (E i) (ω i) k j l d z).T (E i).n) atTop
      (𝓝 (t (node k (j+1))-t (node k j))) := by
  refine (h.mass (u := fun _ => node k j) (v := fun _ => node k (j+1))
    tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ => node_mono _ (Nat.le_succ _))).congr ?_
  intro i
  exact (block_t _ (phys_mem _ _).1 (phys_mem _ _).2 _ _ _ _).symm

theorem Synchronized.trace_rate (hv : Covers v x) (ht : DifferentiableAt ℝ t x) :
    Tendsto (fun r => (tested E ω v l d z r).T (E r.2).n/meshWidth r.1)
      refineLimit (𝓝 (h.pair.var.change.T x)) :=
  iterated_limit (.of_forall fun k => (h.mass_cell k (v k)).div_const _)
    (hv.slope ht.hasDerivAt)

theorem Synchronized.q_cell (k j : ℕ) (hj : j < count k) :
    Tendsto (fun i => referenceStep (meshBlock (E i) (ω i) k j l d z) (E i).n) atTop
      (𝓝 (p (node k (j+1))*t (node k (j+1)) - p (node k j)*t (node k j))) := by
  have hi := (h.var (node k j)).add (h.mass_cell (l := l) (d := d) (z := z) k j)
  rw [add_sub_cancel] at hi
  refine (((h.phys (node k (j+1))).mul hi).sub
    ((h.phys (node k j)).mul (h.var (node k j)))).congr ?_
  intro i
  rw [referenceStep,meshBlock,block_p _ ((times_partition (E i) k).bounds hj).2.1]
  simp only [block,times,add_sub_cancel,varianceTime]

theorem Synchronized.reference_rate (hv : Covers v x)
    (hq : DifferentiableAt ℝ (fun x => p x*t x) x) :
    Tendsto (fun r => referenceStep (tested E ω v l d z r) (E r.2).n/meshWidth r.1)
      refineLimit (𝓝 (h.pair.clock.Q x)) :=
  iterated_limit (.of_forall fun k => (h.q_cell k (v k) (hv.cell k)).div_const _)
    (hv.slope hq.hasDerivAt)

end RegularCapacity.GaussianPath
end

/-!
# The common deterministic limit problem for the upper bound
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
open Projection Remaining
universe f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S} [IsFiniteMeasure μ₀]
variable {F : Information S} {Z : Lp ℝ 2 μ₀}

structure Prepared (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) (p t : ℝ → ℝ) : Prop extends Synchronized a E ω K q p t where
  stable : Stable E ω
  calm : Calm E ω

theorem Prepared.subseq (h : Prepared a E ω K q p t) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Prepared a (E ∘ r) (fun i => ω (r i)) K q p t :=
  ⟨h.toSynchronized.subseq hr,h.stable.subseq hr,h.calm.subseq hr⟩

theorem prepare (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (q : ℕ → Probe) :
    ∃ (E' : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E' i)) (K : ℝ) (p t : ℝ → ℝ),
      Prepared a E' ω K q p t := by
  obtain ⟨ω,K,h,hS⟩ := joint_selection ha hr hc q
  obtain ⟨r,p,t,hr',hc'⟩ := h.clock_subseq
  obtain ⟨s,hs,hC⟩ := hc'.toSelected.calm_subseq
  exact ⟨_,_,K,p,t,hc'.subseq hs.tendsto_atTop,
    (hS.subseq hr'.tendsto_atTop).subseq hs.tendsto_atTop,hC⟩

def LocalLimit (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (p : ℝ → ℝ) (R : ℝ → Rates) : Prop :=
  ∀ l d z, Continuous l → HasCompactSupport l → RowAdmissible d → ColumnAdmissible z →
    ∀ᵐ x ∂window, 0 < p x → ∃ v, Covers v x ∧
      Tendsto (fun r : ℕ × ℕ => (tested E ω v l d z r).test (E r.2).n / meshWidth r.1)
        refineLimit (𝓝 ((R x).deviation l d z))

theorem Prepared.budget (h : Prepared a E ω K q p t)
    {R : ℝ → Rates} (hR : LocalLimit E ω p R) :
    ∀ᵐ x ∂window, 0 < p x → (R x).a*(R x).cost ≤ (R x).budget := by
  have hm : MeasurableSet {x | 0 < p x} :=
    measurableSet_lt measurable_const h.pair.phys.lip.continuous.measurable
  have ht : ∀ᵐ x ∂window.restrict {x | 0 < p x}, (R x).Tests := by
    apply common_tests
    intro l d z hl hk hd hz
    apply (ae_restrict_iff' hm).mpr
    filter_upwards [hR l d z hl hk hd hz] with x hx
    intro hp
    obtain ⟨v,hv,hlim⟩ := hx hp
    exact h.toSynchronized.rate h.stable.joint hv.shrinks hp l hd hz hlim
  filter_upwards [(ae_restrict_iff' hm).mp ht] with x hx
  exact fun hp => (R x).optimize (hx hp)

theorem Prepared.recovers (h : Prepared a E ω K q p t)
    {D : Limit window a} (hc : D.C = h.pair.clock) (hR : LocalLimit E ω p D.R)
    (H : Remaining.Lifts.{0,0,f} D F Z) : TestR F Z a := by
  apply H.recovers h.positive
  filter_upwards [h.budget hR] with x hx
  intro hp
  change 0 < D.C.p x at hp
  rw [hc,h.pair.physical] at hp
  exact hx hp

end RegularCapacity.GaussianPath
end
