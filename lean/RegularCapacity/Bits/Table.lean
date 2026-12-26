import RegularCapacity.Bits.Distribution

/-!
# Finite rational decoding tables
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

abbrev Table (m : ℕ) := Fin (count m) → ℚ

def truncate (n : ℕ) (x : ℝ) := min (n:ℝ) (max (-(n:ℝ)) x)

theorem trunc_cont (n : ℕ) : Continuous (truncate n) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem trunc_bound (n : ℕ) (x : ℝ) : |truncate n x| ≤ n := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr ⟨le_min (neg_le_self hn) (le_max_left _ _),min_le_left _ _⟩

theorem trunc_error (n : ℕ) (x : ℝ) : |x-truncate n x| ≤ |x| := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold truncate
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right (by linarith : -(n:ℝ) ≤ x),abs_of_nonneg hx]
    exact abs_le.mpr ⟨by linarith [min_le_right (n:ℝ) x],
      sub_le_self _ (le_min hn hx)⟩
  rw [min_eq_right (max_le (neg_le_self hn) (hx.trans hn)),abs_of_nonpos hx]
  apply abs_le.mpr
  constructor <;> linarith [le_max_right (-(n:ℝ)) x,max_le (neg_nonpos.mpr hn) hx]

theorem trunc_limit (x : ℝ) : Tendsto (fun n => truncate n x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  have h := abs_le.mp hn
  exact (show truncate n x = x by rw [truncate,max_eq_right h.1,min_eq_right h.2]).symm

theorem tail : Tendsto (fun n => ∫ x, (x-truncate n x)^2 ∂normal) atTop (𝓝 0) := by
  have he : (∫ _ : ℝ, (0:ℝ) ∂normal) = 0 := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun x => x^2)
    (fun n => ((measurable_id.sub (trunc_cont n).measurable).pow_const 2).aestronglyMeasurable)
    Smoothing.square.integrable_sq ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (trunc_error _ _)
  apply Eventually.of_forall
  intro x
  simpa using ((tendsto_const_nhds (x := x)).sub (trunc_limit x)).pow 2

theorem approx_exists (n : ℕ) (i : Fin (count m)) :
    ∃ r : ℚ, truncate n (rep i) < (r:ℝ) ∧ (r:ℝ) < truncate n (rep i) + 1/(count m:ℝ) :=
  exists_rat_btwn (lt_add_of_pos_right _ (one_div_pos.mpr (count_pos m)))

def table (n m : ℕ) : Table m := fun i => (approx_exists n i).choose

def lookup (T : Table m) (x : ℝ) := (T (tag m x):ℝ)

theorem lookup_meas (T : Table m) : Measurable (lookup T) :=
  (measurable_of_finite (fun i => (T i:ℝ))).comp (tag_meas m)

theorem lookup_limit (n : ℕ) (x : ℝ) :
    Tendsto (fun m => lookup (table n m) x) atTop (𝓝 (truncate n x)) := by
  have ht := (trunc_cont n).continuousAt.tendsto.comp (rep_limit x)
  have hu := ht.add mesh
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu
    (fun m => (approx_exists n (tag m x)).choose_spec.1.le)
    (fun m => (approx_exists n (tag m x)).choose_spec.2.le)

theorem lookup_bound (n m : ℕ) (x : ℝ) : |lookup (table n m) x| ≤ n+1 := by
  have he : truncate n (rep (tag m x)) < lookup (table n m) x ∧
      lookup (table n m) x < truncate n (rep (tag m x)) + 1/(count m:ℝ) :=
    (approx_exists _ _).choose_spec
  have hn : 1 ≤ (count m:ℝ) := by exact_mod_cast (show 1 ≤ count m from Nat.one_le_iff_ne_zero.mpr (by unfold count;positivity))
  have h := abs_le.mp (trunc_bound n (rep (tag m x)))
  exact abs_le.mpr ⟨by linarith,by linarith [one_div_le_one_div_of_le zero_lt_one hn]⟩

end RegularCapacity.Bits
end

/-!
# Arbitrarily accurate mean-square discretization with a fixed number of bits
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

def err (T : Table m) (x : ℝ) := (x-lookup T x)^2

theorem err_meas (T : Table m) : Measurable (err T) :=
  (measurable_id.sub (lookup_meas T)).pow_const 2

theorem err_bound (n m : ℕ) (x : ℝ) :
    ‖err (table n m) x‖ ≤ (|x|+(n+1))^2 := by
  rw [err,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((abs_sub _ _).trans ((add_le_add le_rfl
    (lookup_bound n m x)).trans (le_abs_self _)))

theorem envelope (n : ℕ) : Integrable (fun x : ℝ => (|x|+(n+1))^2) normal := by
  simpa only [Pi.add_apply,id_eq,Real.norm_eq_abs] using!
    (Smoothing.square.norm.add (memLp_const ((n:ℝ)+1))).integrable_sq

theorem err_limit (n : ℕ) :
    Tendsto (fun m => ∫ x, err (table n m) x ∂normal) atTop
      (𝓝 (∫ x, (x-truncate n x)^2 ∂normal)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun m => (err_meas _).aestronglyMeasurable)
    (envelope n) (fun m => Eventually.of_forall (err_bound n m)) ?_
  exact Eventually.of_forall fun x => ((tendsto_const_nhds (x := x)).sub
    (lookup_limit n x)).pow 2

def Good (T : Table m) (t : ℝ) :=
  Integrable (err T) normal ∧ (∫ x, err T x ∂normal) < t

theorem choose_table (ht : 0 < t) : ∃ m, ∃ T : Table m, Good T t := by
  obtain ⟨n,hn⟩ := (tail.eventually (gt_mem_nhds ht)).exists
  obtain ⟨m,hm⟩ := ((err_limit n).eventually (gt_mem_nhds hn)).exists
  exact ⟨m,table n m,(envelope n).mono' (err_meas _).aestronglyMeasurable
    (Eventually.of_forall (err_bound n m)),hm⟩

end RegularCapacity.Bits
end

/-!
# Exact coupling to independent unbiased binary digits
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

open scoped ENNReal

def fair : Measure Bool := (2:ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure fair := by
  constructor
  rw [fair,smul_apply,Measure.count_univ,ENat.card_eq_coe_fintype_card]
  norm_num [ENNReal.inv_mul_cancel]

abbrev Word (m : ℕ) := Fin m → Bool
def toss (m : ℕ) : Measure (Word m) := Measure.pi (fun _ => fair)

instance (m : ℕ) : IsProbabilityMeasure (toss m) := by unfold toss;infer_instance

def number (m : ℕ) : Word m ≃ Fin (count m) :=
  Fintype.equivFinOfCardEq (by simp [Word,count])

def word (m : ℕ) (x : ℝ) : Word m := (number m).symm (tag m x)

theorem toss_mass (w : Word m) : (toss m).real {w} = 1/(count m:ℝ) := by
  rw [measureReal_def,toss,Measure.pi_singleton]
  simp [fair,count,one_div]

theorem word_law (m : ℕ) : MeasurePreserving (word m) normal (toss m) := by
  have hm : Measurable (word m) :=
    (measurable_of_finite (number m).symm).comp (tag_meas _)
  refine ⟨hm,Measure.ext_of_singleton fun w => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : word m ⁻¹' {w} = {x | tag m x = number m w} := by
    ext x
    simp [word,Equiv.symm_apply_eq]
  rw [he,← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (tag_mass (number m w)).trans (toss_mass w).symm

end RegularCapacity.Bits
end
