import RegularCapacity.Weave.Pairs

/-!
# Full Brownian prediction at each grid point agrees with the sampled chain
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action Sampling
open scoped InnerProductSpace
open Smoothing (normal)
open Pulse (Trial)
open Noise (Space head)
variable {δ a : ℝ} {k i j : ℕ} {P : Path}
  {c : Vec k} {X : ℕ → Input k → ℝ} {Y : Action.L2} {f : Input k → ℝ}
variable (hd : Uniform δ k) (h : Chain P δ c X)

def state (hi : i ≤ k) : Action.L2 :=
  ((h.square hi).comp_measurePreserving (distribution hd.1 k)).toLp _

theorem state_ae (hi : i ≤ k) : ⇑(state hd h hi) =ᵐ[law] (X i) ∘ wire δ k :=
  MemLp.coeFn_toLp _

theorem state_seen (hi : i ≤ k) : state hd h hi ∈ seen (δ/2) (2*i) :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,(before (h.before i hi) δ).stronglyMeasurable,state_ae hd h hi⟩

abbrev terminal := state hd h (le_refl k)

include h in
theorem against (hf : Before i f) (hm : MemLp f 2 (iid k)) (hij : i ≤ j) (hj : j ≤ k) :
    (∫ z, f z * X j z ∂iid k) = ∫ z, f z * X i z ∂iid k := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact (h.test hj (hf.mono hij) hm).trans (ih (Nat.le_of_succ_le hj))

theorem equal_test (hi : i ≤ k) (hy : Y ∈ seen (δ/2) (2*i)) :
    ⟪Y,terminal hd h⟫_ℝ = ⟪Y,state hd h hi⟫_ℝ := by
  obtain ⟨f,hf,he⟩ := from_history hi hy
  rw [pairing hd.1 hf.1 (h.before k le_rfl).1 he (state_ae hd h le_rfl),
    pairing hd.1 hf.1 (h.before i hi).1 he (state_ae hd h hi)]
  exact against h hf (mem hd.1 hf.1 he) hi le_rfl

theorem projection (hi : i ≤ k) :
    prior.predict (Panel.edge δ i) (terminal hd h) = state hd h hi := by
  let t := tick (δ/2) (2*i)
  have ht : Panel.edge δ i = (t:ℝ) := (Panel.even hd.1.le i).symm
  rw [ht]
  let A := prior.predict t (terminal hd h)
  let D := A - state hd h hi
  have ha : A ∈ seen (δ/2) (2*i) :=
    projected_known (half_pos hd.1).le _ (2*k) _ (state_seen hd h le_rfl)
  have hb : D ∈ seen (δ/2) (2*i) := Submodule.sub_mem _ ha (state_seen hd h hi)
  have he := equal_test hd h hi hb
  have ho := ((prior.space t).mem_orthogonal _).mp (prior.orthogonal t (terminal hd h))
    D (seen_past (half_pos hd.1).le _ hb)
  change ⟪D,terminal hd h - A⟫_ℝ = 0 at ho
  rw [inner_sub_right] at ho
  have hz : ⟪D,D⟫_ℝ = 0 := by
    change ⟪D,A-state hd h hi⟫_ℝ = 0
    rw [inner_sub_right,← he]
    exact sub_eq_zero.mpr (sub_eq_zero.mp ho).symm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end RegularCapacity.Weave
end

/-!
# The terminal grid sign as a centered Brownian payoff
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action Sampling
open scoped InnerProductSpace
open Smoothing (normal)
open Pulse (Trial)
open Noise (Space head)
variable {δ a : ℝ} {k i j : ℕ} {P : Path}
  {c : Vec k} {X : ℕ → Input k → ℝ} {Y : Action.L2} {f : Input k → ℝ}
variable (hd : Uniform δ k) (h : Chain P δ c X)

theorem centered :
    (∫ ω, terminal hd h ω ∂law) = 0 := by
  have ht := against h (i := 0) (f := fun _ => (1:ℝ))
    ⟨measurable_const,rfl⟩ (memLp_const _) (Nat.zero_le k) le_rfl
  simp only [one_mul,h.start,integral_zero] at ht
  rw [integral_congr_ae (state_ae hd h le_rfl)]
  exact (Polarization.pull (distribution hd.1 k)
    (g := X k) (h.before _ le_rfl).1.aestronglyMeasurable).trans ht

theorem known : terminal hd h ∈ (Bridge.filtration observations).space 1 := by
  have hv := seen_past (half_pos hd.1).le _ (state_seen hd h le_rfl)
  change terminal hd h ∈ prior.space (Panel.edge (δ/2) (2*k)) at hv
  rwa [Panel.even hd.1.le,Panel.finish hd] at hv

def trial (hp : Full P) : Trial law where
  path := Canonical.coord
  valid := observations
  X := terminal hd h
  known := known hd h
  sign := by
    filter_upwards [state_ae hd h le_rfl,
      (distribution hd.1 k).quasiMeasurePreserving.ae (h.sign hp hd)] with ω ht hh
    rw [ht,Function.comp_apply]
    exact hh.elim (fun hw => Or.inr hw) (fun hw => Or.inl hw)
  centered := centered hd h

theorem state_law (hp : Full P) (hi : i ≤ k) :
    MeasurePreserving (⇑((trial hd h hp).state (Panel.edge δ i))) law
      (P.state (Panel.edge δ i)).μ := by
  change MeasurePreserving (⇑(prior.predict (Panel.edge δ i) (terminal hd h))) law _
  rw [projection hd h hi]
  exact ⟨(Lp.stronglyMeasurable _).measurable,(Measure.map_congr (state_ae hd h hi)).trans
    ((h.law i hi).comp (distribution hd.1 k)).map_eq⟩

include hd in
theorem first_shock (l : Fin k) :
    ⇑(Noise.integrate observations (Panel.shock δ l)) =ᵐ[law] shock l ∘ wire δ k := by
  let x := tick (δ/2) (2*l.val)
  let y := tick (δ/2) (2*l.val+1)
  have hx : x ≤ 1 := NNReal.coe_le_coe.mp
    ((Panel.even hd.1.le l).trans_le (hd.range l.isLt.le).2)
  have hy : y ≤ 1 := NNReal.coe_le_coe.mp
    ((Panel.mid hd.1.le l).2.trans (hd.range l.isLt).2)
  have h₁ := (Noise.observed observations hx).trans (Brownian.obs_eq observations x)
  have h₂ := (Noise.observed observations hy).trans (Brownian.obs_eq observations y)
  let L := Noise.integrate observations
  let r := (√(δ/2))⁻¹
  change ⇑(L (r • (head y - head x))) =ᵐ[law] step (δ/2) (2*l.val)
  rw [map_smul,map_sub]
  filter_upwards [Lp.coeFn_smul r (L (head y)-L (head x)),
    Lp.coeFn_sub (L (head y)) (L (head x)),h₁,h₂] with ω hw hu ha hb
  change (r • (L (head y)-L (head x)) : Action.L2) ω =
    (obs observations y ω - obs observations x ω)/√(δ/2)
  rw [hw,Pi.smul_apply,smul_eq_mul,hu,Pi.sub_apply,show L (head x) ω = _ from ha,
    show L (head y) ω = _ from hb,div_eq_inv_mul]

theorem coefficient (hp : Full P) (l : Fin k) :
    ⟪(trial hd h hp).speed,Panel.shock δ l⟫_ℝ = c l := by
  rw [Pulse.Trial.cov,real_inner_comm]
  change ⟪Noise.integrate observations (Panel.shock δ l), terminal hd h⟫_ℝ = _
  rw [pairing hd.1 (shock_before l).1 (h.before _ le_rfl).1 (first_shock hd l)
    (state_ae hd h le_rfl),against h (shock_before l) (shock_square l) l.isLt le_rfl]
  exact h.score l

end RegularCapacity.Weave
end
