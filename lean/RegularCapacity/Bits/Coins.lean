import RegularCapacity.Bits.Table

/-!
# The complete tape uses independent fair words, independent of the data
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

abbrev Block (m k p : ℕ) := Fin k → Fin p → Word m
abbrev Coins (m k p q : ℕ) := Block m k p × Block m k q
abbrev blockLaw (m k p : ℕ) : Measure (Block m k p) :=
  Measure.pi fun _ => Measure.pi fun _ => toss m
abbrev coinLaw (m k p q : ℕ) := (blockLaw m k p).prod (blockLaw m k q)
abbrev inputLaw (m k p q : ℕ) := (coinLaw m k p q).prod (matrixLaw p q)

def block (m : ℕ) (e : Rect k p) : Block m k p := fun j i => word m (e j i)
def coins (m : ℕ) (e : Tape k p q) : Coins m k p q := (block m e.1,block m e.2)
def couple (m : ℕ) (z : Raw k p q) := (coins m z.1,z.2)

theorem block_law (m k p : ℕ) :
    MeasurePreserving (block m) (matrixLaw k p) (blockLaw m k p) :=
  measurePreserving_pi (fun _ => gauss p) (fun _ => Measure.pi fun _ => toss m) fun _ =>
    measurePreserving_pi (fun _ => normal) (fun _ => toss m) fun _ => word_law m

theorem coins_law (m k p q : ℕ) : MeasurePreserving (coins m) (tapes k p q) (coinLaw m k p q) :=
  (block_law m k p).prod (block_law m k q)

theorem couple_law (m k p q : ℕ) :
    MeasurePreserving (couple m) (experiment k p q) (inputLaw m k p q) :=
  (coins_law m k p q).prod (MeasurePreserving.id _)

def decode (T : Table m) (b : Block m k p) : Rect k p := fun j i => (T (number m (b j i)):ℝ)
def tape (T : Table m) (b : Coins m k p q) : Tape k p q := (decode T b.1,decode T b.2)

theorem mapped (T : Table m) (e : Tape k p q) (s : Side) (j : Fin k) :
    seed (tape T (coins m e)) s j = fun i => lookup T (seed e s j i) := by
  funext i
  cases s <;> simp [seed,tape,coins,decode,block,word,lookup]

end RegularCapacity.Bits
end

/-!
# Joint accuracy of all blocks on the common Gaussian experiment
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

variable {T : Table m}

theorem high_block (ha : 0 < a) (hd : 0 < δ) (hT : Good T (δ^2/(|a|+1)))
    (s : Side) (j : Fin k) :
    ∀ᶠ w in typical k a, gap (seed w.2.1 s j) (seed (tape T (coins m w.2.1)) s j) ≤
      δ*√(w.1.2:ℝ) := by
  let r (d : ℕ × ℕ) := dim d.1 d.2 s
  have ht : Tendsto r (regime a) atTop := by
    cases s
    · exact m_top ha
    · exact n_top a
  have hi := sample_mean (μ := fun d => experiment k d.1 d.2) (ν := normal)
    (X := fun d z => seed z.1 s j) ht (fun d => Extension.seed_law d.1 d.2 s j)
    (err_meas T) hT.1
  have hn : Tendsto (fun w : Space k => (r w.1:ℝ)) (typical k a) atTop :=
    (tendsto_natCast_atTop_atTop.comp ht).comp high_dim
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hi.eventually_le_const hT.2,
    high_dim.eventually (SmallBall.aspect_bound a)] with w hw hv hq
  have hr : (r w.1:ℝ) ≤ (|a|+1)*w.1.2 := by
    cases s
    · exact hq.2
    exact le_mul_of_one_le_left (Nat.cast_nonneg w.1.2) (by linarith [abs_nonneg a])
  rw [mapped]
  change energy (seed w.2.1 s j - fun i => lookup T (seed w.2.1 s j i)) / (r w.1:ℝ) ≤
    δ^2/(|a|+1) at hv
  have hh := ((div_le_iff₀ hw).mp hv).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : |a|+1 ≠ 0)] at hh
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le] at hs
  exact hs

theorem high_tape (ha : 0 < a) (hd : 0 < δ) (hT : Good T (δ^2/(|a|+1))) (k : ℕ) :
    ∀ᶠ w in typical k a, AccurateSeed δ w.2.1 (tape T (coins m w.2.1)) := by
  have h₁ := eventually_all.mpr (high_block (k := k) ha hd hT .row)
  have h₂ := eventually_all.mpr (high_block (k := k) ha hd hT .col)
  filter_upwards [h₁,h₂] with w hx hy s
  cases s
  · exact hx
  · exact hy

end RegularCapacity.Bits
end

/-!
# Success simultaneously for all admissible oracle answers
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}
open Matrix
variable {T : Table m} {s : Routine k} {F : Extension.Inputs k}

abbrev InputPair (m k p q : ℕ) := Coins m k p q × Rect p q

def run (T : Table m) (s : Routine k) (ω : Coins m k p q) (Y : Answers p q) : Vec q :=
  s.compute (observed Y) (tape T ω)

theorem signs (T : Table m) (s : Routine k) (ω : Coins m k p q) (Y : Answers p q) (i : Fin q) :
    |run T s ω Y i| = 1 := s.signs _ _ _

def Solves (b : ℝ) (T : Table m) (s : Routine k) (z : InputPair m k p q) : Prop :=
  ∀ Y : Answers p q, Precision.Reads z.2 Y → ∀ i, b ≤ (scaled q z.2 *ᵥ run T s z.1 Y) i

def Follows (b ε : ℝ) (T : Table m) (s : Routine k) (F : Extension.Inputs k) (z : Raw k p q) :=
  Solves b T s (couple m z) ∧
    ∀ Y : Answers p q, Precision.Reads z.2 Y → gap (F p q z) (run T s (coins m z.1) Y) < ε*√(q:ℝ)

theorem solves_meas (T : Table m) (s : Routine k) (b : ℝ) (p q : ℕ) :
    MeasurableSet {z : InputPair m k p q | Solves b T s z} := by
  unfold Solves
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun Y => MeasurableSet.imp ?_ ?_
  · unfold Precision.Reads
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    have hm : Measurable (fun z : InputPair m k p q => z.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact ((measurable_const (a := (Y i j : ℝ))).sub (hm.const_mul ((q:ℝ)^6))).abs
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
  have hm : Measurable (fun ω : Coins m k p q => run T s ω Y) := measurable_of_finite _
  simp only [mulVec,dotProduct]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (((Attainment.scaled_cont p q).matrix_elem i j).measurable.comp measurable_snd).mul
      (hm.eval.comp measurable_fst)

abbrev bitsHigh (m k : ℕ) (a : ℝ) :=
  high (regime a) (fun d => inputLaw m k d.1 d.2)

theorem fair_success (h : ∀ᶠ w in typical k a, Follows b ε T s F w.2) :
    ∀ᶠ w in bitsHigh m k a, Solves b T s w.2 := by
  have hg : ∀ᶠ w in typical k a, Solves b T s (couple m w.2) := h.mono fun _ hw => hw.1
  rw [high_iff] at hg ⊢
  refine hg.congr fun d => ?_
  have hm := (solves_meas T s b d.1 d.2).compl
  exact congrArg ENNReal.toReal ((couple_law m k d.1 d.2).measure_preimage hm.nullMeasurableSet)

end RegularCapacity.Bits
end

/-!
# The capacity with integer queries and linearly many fair bits
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}
open Matrix
variable {T : Table m} {s : Routine k} {F : Extension.Inputs k}

def Achieves (a : ℝ) :=
  0 < a ∧ ∃ b > 0, ∀ ε > 0, ∃ m k, ∃ T : Table m, ∃ s : Routine k,
    ∃ L, ∃ F : Extension.Inputs k,
      Extension.Regular L F ∧
      (∀ᶠ w in bitsHigh m k a, Solves b T s w.2) ∧
      (∀ᶠ w in typical k a, Follows b ε T s F w.2)

theorem below (ha : 0 < a) (h : a < Canonical.value) : Achieves a := by
  obtain ⟨b,hb,hP⟩ := Precision.discrete ha h
  refine ⟨ha,b,hb,fun ε he => ?_⟩
  obtain ⟨δ,hd,k,s,L,F,hF,hs⟩ := hP ε he
  obtain ⟨m,T,hT⟩ := choose_table (show 0 < δ^2/(|a|+1) by positivity)
  have hg : ∀ᶠ w in typical k a, Follows b ε T s F w.2 := by
    filter_upwards [hs,high_tape ha hd hT k] with w hw hv
    exact ⟨fun Y hY => (hw Y hY _ hv).1,fun Y hY => (hw Y hY _ hv).2⟩
  exact ⟨m,k,T,s,L,F,hF,fair_success hg,hg⟩

theorem Achieves.nearby (h : Achieves a) : Attainment.Nearby a := by
  obtain ⟨ha,b,hb,hP⟩ := h
  refine ⟨ha,fun ε he => ?_⟩
  obtain ⟨m,k,T,s,L,F,hF,_,hs⟩ := hP ε he
  refine ⟨k,L,F,hF,?_⟩
  filter_upwards [hs] with w hw
  obtain ⟨Y,hY⟩ := reads_exist w.2.2
  exact ⟨_,signs T s (coins m w.2.1) Y,(hw.2 Y hY).le,fun i => hb.le.trans (hw.1 Y hY i)⟩

def value := sSup {a | Achieves a}

theorem capacity : value = Canonical.value := by
  have hu (a : ℝ) (h : Achieves a) := h.nearby.witness
  have hb : BddAbove {a | Achieves a} := ⟨Canonical.value,fun a h => Action.necessary (hu a h)⟩
  apply le_antisymm (Action.upper _ hu)
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h Canonical.maximum.1.1)
  have hh := below ((le_max_right _ _).trans_lt hx) hx'
  exact (not_lt.mpr (le_csSup hb hh)) ((le_max_left _ _).trans_lt hx)

theorem maximum :
    IsGreatest (Remaining.loads Canonical.past Canonical.Z) value ∧
    IsGreatest (SingleSplit.loads Canonical.law) value := by
  rw [capacity]
  exact ⟨Canonical.maximum,SingleSplit.maximum Canonical.observations⟩

end RegularCapacity.Bits
end
