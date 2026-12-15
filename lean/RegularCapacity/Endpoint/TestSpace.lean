import RegularCapacity.Endpoint.Localization
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Separability of the simultaneous row and column tests

Use the compact-open topology on triples of continuous functions.
For each integer bound, all tests in the corresponding subspace
have a common integrable majorant at any fixed time.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology TopologicalSpace

abbrev Triple := C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ)

def testCap (j : ℕ) : ℝ := (j:ℝ)+1

theorem testCap_pos (j) : 0 < testCap j := by unfold testCap; positivity

def allowed (j : ℕ) (t : Triple) : Prop :=
  HasCompactSupport t.1 ∧ HasCompactSupport t.2.1 ∧
    ∀ x, |t.1 x| ≤ testCap j ∧ t.2.1 x ∈ Set.Icc 0 (testCap j) ∧
      t.2.2 x ∈ Set.Icc ((testCap j)⁻¹) (testCap j)

abbrev TestsAt (j : ℕ) := {t : Triple // allowed j t}

theorem covers_tests {l d z : ℝ → ℝ} (hl : Continuous l) (hk : HasCompactSupport l)
    (hd : RowAdmissible d) (hz : ColumnAdmissible z) :
    ∃ j, allowed j (⟨l,hl⟩,⟨d,hd.1⟩,⟨z,hz.1⟩) := by
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuous hl
  obtain ⟨D,hD⟩ := hd.2.1.exists_bound_of_continuous hd.1
  obtain ⟨c,hc,C,hC⟩ := hz.2
  obtain ⟨j,hj⟩ := exists_nat_gt (max (max L D) (max c⁻¹ C))
  have hh : max (max L D) (max c⁻¹ C) ≤ testCap j := hj.le.trans (by unfold testCap; linarith)
  simp only [max_le_iff] at hh
  refine ⟨j,hk,hd.2.1,fun x => ?_⟩
  have hd' : d x ≤ D := (le_abs_self _).trans (by simpa using hD x)
  exact ⟨(show |l x| ≤ L by simpa using hL x).trans hh.1.1,⟨hd.2.2 x,hd'.trans hh.1.2⟩,
    ⟨(inv_le_comm₀ (testCap_pos j) hc).mpr hh.2.1 |>.trans (hC x).1,(hC x).2.trans hh.2.2⟩⟩

theorem integral_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {μ : Measure ℝ} {f : X → ℝ → ℝ} {b : ℝ → ℝ}
    (hb : Integrable b μ)
    (hf : ∀ y, AEStronglyMeasurable (f y) μ)
    (hc : ∀ x, Continuous (fun y => f y x))
    (h : ∀ y x, |f y x| ≤ b x) :
    Continuous (fun y => ∫ x, f y x ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall hf) _ hb
  · exact Eventually.of_forall fun x => (hc x).continuousAt
  · exact Eventually.of_forall fun z => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact h z x

variable {j : ℕ}

def testL (q : TestsAt j) (x : ℝ) := q.val.1 x
def testD (q : TestsAt j) (x : ℝ) := q.val.2.1 x
def testZ (q : TestsAt j) (x : ℝ) := q.val.2.2 x

theorem testL_cont (j : ℕ) (x : ℝ) : Continuous (fun q : TestsAt j => testL q x) := by
  unfold testL
  fun_prop

theorem testD_cont (j : ℕ) (x : ℝ) : Continuous (fun q : TestsAt j => testD q x) := by
  unfold testD
  fun_prop

theorem testZ_cont (j : ℕ) (x : ℝ) : Continuous (fun q : TestsAt j => testZ q x) := by
  unfold testZ
  fun_prop

theorem testL_info (q : TestsAt j) :
    Continuous (testL q) ∧ HasCompactSupport (testL q) ∧ ∀ x, |testL q x| ≤ testCap j :=
  ⟨q.val.1.continuous,q.property.1,fun x => (q.property.2.2 x).1⟩

theorem testD_info (q : TestsAt j) :
    RowAdmissible (testD q) ∧ ∀ x, testD q x ∈ Set.Icc 0 (testCap j) :=
  ⟨⟨q.val.2.1.continuous,q.property.2.1,fun x => (q.property.2.2 x).2.1.1⟩,
    fun x => (q.property.2.2 x).2.1⟩

theorem testZ_info (q : TestsAt j) :
    ColumnAdmissible (testZ q) ∧ ∀ x, testZ q x ∈ Set.Icc (testCap j)⁻¹ (testCap j) :=
  ⟨⟨q.val.2.2.continuous,_,inv_pos.mpr (testCap_pos j),testCap j,
    fun x => (q.property.2.2 x).2.2⟩,fun x => (q.property.2.2 x).2.2⟩

end RegularCapacity.Endpoint
end
