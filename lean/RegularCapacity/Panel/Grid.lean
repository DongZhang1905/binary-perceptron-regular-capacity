import RegularCapacity.Pulse.Continuity
import RegularCapacity.Slide.Average
import RegularCapacity.Sampling.History

/-!
# Partitioning the real time axis into uniform semi-open cells
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Panel

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
open Sampling (Uniform tick)
variable {k i j : ℕ} {δ ε s t : ℝ}
variable (hd : Uniform δ k) {u v : ℝ → ℝ}

def edge (δ : ℝ) (i : ℕ) : ℝ := (tick δ i : ℝ)

def cell (δ : ℝ) (i : ℕ) := Ioc (edge δ i) (edge δ (i+1))

theorem initial : edge δ 0 = 0 := by simp [edge,Sampling.tick]

theorem measurable (δ : ℝ) (i : ℕ) : MeasurableSet (cell δ i) := measurableSet_Ioc

theorem ordered (hd : 0 ≤ δ) : Monotone (edge δ) :=
  fun _ _ h => NNReal.coe_le_coe.mpr (Sampling.tick_mono hd h)

theorem unique (hd : 0 ≤ δ) (hi : t ∈ cell δ i) (hj : t ∈ cell δ j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj.1.not_ge (hi.2.trans (ordered hd h)))
  · exact h
  exact False.elim (hi.1.not_ge (hj.2.trans (ordered hd h)))

theorem cover (ht : t ∈ Ioc (0:ℝ) (edge δ k)) : ∃ i : Fin k, t ∈ cell δ i := by
  induction k with
  | zero => exact False.elim (ht.1.not_ge (ht.2.trans_eq initial))
  | succ k ih =>
    by_cases h : t ≤ edge δ k
    · obtain ⟨i,hi⟩ := ih ⟨ht.1,h⟩
      exact ⟨i.castSucc,hi⟩
    exact ⟨Fin.last k,lt_of_not_ge h,ht.2⟩

def assemble (δ : ℝ) (F : Fin k → ℝ → ℝ) (t : ℝ) :=
  ∑ i : Fin k, (cell δ i).indicator (F i) t

theorem value (hd : 0 ≤ δ) (F : Fin k → ℝ → ℝ) (l : Fin k) (ht : t ∈ cell δ l) :
    assemble δ F t = F l t := by
  unfold assemble
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _),indicator_of_mem ht]
  exact fun i _ hi => indicator_of_notMem (fun hh => hi (Fin.ext (unique hd hh ht))) _

theorem assembly_meas {F : Fin k → ℝ → ℝ} (h : ∀ i, Measurable (F i)) :
    Measurable (assemble δ F) :=
  Finset.measurable_fun_sum Finset.univ fun i _ => (h i).indicator (measurable δ i)

theorem assembly_int {F : Fin k → ℝ → ℝ} (h : ∀ i, Integrable (F i) timeMeasure) :
    Integrable (assemble δ F) timeMeasure :=
  integrable_finsetSum Finset.univ fun i _ => (h i).indicator (measurable δ i)

include hd

theorem finish : edge δ k = 1 := by rw [edge,hd.last,NNReal.coe_one]

theorem piece (ht : t ∈ Ioc (0:ℝ) 1) : ∃ i : Fin k, t ∈ cell δ i :=
  cover (by rw [finish hd];exact ht)

theorem inside (hi : i < k) : cell δ i ⊆ Ioc (0:ℝ) 1 :=
  Ioc_subset_Ioc (hd.range hi.le).1 (hd.range hi).2

theorem length (i : ℕ) : edge δ (i+1) - edge δ i = δ :=
  Sampling.tick_step hd.1.le i

theorem volume_cell (hi : i < k) : timeMeasure.real (cell δ i) = δ := by
  rw [Measure.real,timeMeasure,Measure.restrict_apply (measurable _ _),
    inter_eq_self_of_subset_left (inside hd hi),cell,Real.volume_Ioc,length hd,
    ENNReal.toReal_ofReal hd.1.le]

theorem integral_edge (hu : Integrable u timeMeasure)
    (hm : ∀ l : Fin k, (∫ t in cell δ l, u t ∂timeMeasure) = δ) (hi : i ≤ k) :
    (∫ r in Iic (edge δ i), u r ∂timeMeasure) = edge δ i := by
  induction i with
  | zero =>
    rw [initial,timeMeasure,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,min_eq_right zero_le_one,Ioc_self,Measure.restrict_empty,
      integral_zero_measure]
  | succ i ih =>
    have he : Iic (edge δ i) ∪ cell δ i = Iic (edge δ (i+1)) :=
      Iic_union_Ioc_eq_Iic (ordered hd.1.le (Nat.le_succ i))
    erw [← he,setIntegral_union (show Disjoint (Iic (edge δ i)) (cell δ i) from Iic_disjoint_Ioc le_rfl) (measurable δ i)
      hu.integrableOn hu.integrableOn,ih (Nat.le_of_succ_le hi),hm ⟨i,hi⟩]
    linarith only [length hd i]

end RegularCapacity.Panel
end

/-!
# A positive clock that redistributes the energy within each cell
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Panel

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
open Sampling (Uniform tick)
variable {k i j : ℕ} {δ ε s t : ℝ}
variable (hd : Uniform δ k) {u v : ℝ → ℝ}

def energy (δ : ℝ) (u : ℝ → ℝ) (i : ℕ) :=
  ∫ t in cell δ i, u t ^ 2 ∂timeMeasure

theorem energy_nonneg (δ : ℝ) (u : ℝ → ℝ) (i : ℕ) : 0 ≤ energy δ u i :=
  integral_nonneg fun _ => sq_nonneg _

def rate (δ ε : ℝ) (u : ℝ → ℝ) (i : ℕ) := energy δ u i / δ + ε

def move (k : ℕ) (δ ε : ℝ) (u : ℝ → ℝ) :=
  assemble δ (fun i : Fin k => fun t => (u t ^ 2 + ε) / rate δ ε u i)

theorem move_meas (k : ℕ) (δ ε : ℝ) (hu : Measurable u) :
    Measurable (move k δ ε u) :=
  assembly_meas fun _ => ((hu.pow_const 2).add measurable_const).div_const _

theorem move_int (k : ℕ) (δ ε : ℝ) (hu : MemLp u 2 timeMeasure) :
    Integrable (move k δ ε u) timeMeasure :=
  assembly_int fun _ => (hu.integrable_sq.add (integrable_const _)).div_const _

variable (he : 0 < ε)
include hd he

theorem rate_pos (u : ℝ → ℝ) (i : ℕ) : 0 < rate δ ε u i :=
  add_pos_of_nonneg_of_pos (div_nonneg (energy_nonneg _ _ _) hd.1.le) he

theorem move_value (u : ℝ → ℝ) (l : Fin k) (ht : t ∈ cell δ l) :
    move k δ ε u t * rate δ ε u l = u t ^ 2 + ε := by
  rw [move,value hd.1.le _ l ht,div_mul_cancel₀ _ (rate_pos hd he u _).ne']

theorem move_nonneg (u : ℝ → ℝ) (t : ℝ) : 0 ≤ move k δ ε u t := by
  unfold move assemble
  apply Finset.sum_nonneg
  intro i _
  exact indicator_nonneg (fun _ _ => div_nonneg
    (add_nonneg (sq_nonneg _) he.le) (rate_pos hd he u i).le) _

theorem move_positive (u : ℝ → ℝ) : ∀ᵐ t ∂timeMeasure, 0 < move k δ ε u t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨l,hl⟩ := piece hd ht
  rw [move,value hd.1.le _ l hl]
  exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) he) (rate_pos hd he _ _)

theorem move_cost (hu : MemLp u 2 timeMeasure) (l : Fin k) :
    (∫ t in cell δ l, move k δ ε u t ∂timeMeasure) = δ := by
  refine (mul_left_inj' (rate_pos hd he u l).ne').mp ?_
  rw [← integral_mul_const]
  have hh : (fun t => move k δ ε u t * rate δ ε u l) =ᵐ[timeMeasure.restrict (cell δ l)]
      fun t => u t ^ 2 + ε :=
    (ae_restrict_mem (measurable δ _)).mono fun t ht => move_value hd he u l ht
  rw [integral_congr_ae hh,integral_add hu.integrable_sq.integrableOn (integrable_const _),
    setIntegral_const,volume_cell hd l.isLt,smul_eq_mul,rate,mul_add,
    mul_div_cancel₀ _ hd.1.ne']
  rfl

def clock (u : Space) : Clock where
  d := move k δ ε u
  nonneg := move_nonneg hd he u
  measurable := move_meas _ _ _ (Lp.stronglyMeasurable u).measurable
  integrable := move_int _ _ _ (Lp.memLp _)
  total := by
    have h := integral_edge hd (move_int k δ ε (Lp.memLp u)) (move_cost hd he (Lp.memLp u)) le_rfl
    have ht : Iic (1:ℝ) =ᵐ[timeMeasure] univ :=
      domain.mono fun t h => iff_of_true h.2 (mem_univ t)
    rwa [finish hd,setIntegral_congr_set ht,setIntegral_univ] at h

theorem positive (u : Space) : ∀ᵐ t ∂timeMeasure, 0 < (clock hd he u).d t :=
  move_positive hd he _

theorem fixed (u : Space) (hi : i ≤ k) :
    (clock hd he u).time (edge δ i) = edge δ i :=
  integral_edge hd (move_int k δ ε (Lp.memLp u)) (move_cost hd he (Lp.memLp u)) hi

end RegularCapacity.Panel
end
