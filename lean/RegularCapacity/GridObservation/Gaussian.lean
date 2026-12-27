import RegularCapacity.GridGame.Upper
import RegularCapacity.Sampling.Increments
import RegularCapacity.Canonical.Projection

/-!
# The Gaussian product at arbitrary positive cell lengths
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridObservation

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical Brownian ProbabilityTheory
open Smoothing (normal)
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c : ℝ}
  {D X Y : Action.L2}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev product (n : ℕ) := Sampling.gauss n
abbrev Rows (n : ℕ) := Lp ℝ 2 (product n)

def lengths (t : ℕ → ℝ) (i : ℕ) := t (i+1) - t i

def Strict (n : ℕ) (t : ℕ → ℝ) := ∀ i < n, t i < t (i+1)

def clock (c : ℝ) (t : ℕ → ℝ) (i : ℕ) := (c * t i).toNNReal

theorem clock_eq (ht : Times n t) (hc : 0 < c) (hi : i ≤ n) :
    (clock c t i : ℝ) = c * t i :=
  Real.coe_toNNReal _ (mul_nonneg hc.le (ht.range hi).1)

theorem clock_mono (ht : Times n t) (hc : 0 < c) (hij : i ≤ j) (hj : j ≤ n) :
    clock c t i ≤ clock c t j :=
  Real.toNNReal_mono (mul_le_mul_of_nonneg_left (ht.ordered i j hij hj) hc.le)

theorem clock_end (ht : Times n t) (c : ℝ) : clock c t n = c.toNNReal := by
  simp [clock,ht.finish]

theorem length_pos (hs : Strict n t) (hi : i < n) : 0 < lengths t i :=
  sub_pos.mpr (hs i hi)

/-- Compress the entire row into the first c units of Brownian time. -/
def factor (c : ℝ) (t : ℕ → ℝ) (i : ℕ) := √c * √(lengths t i)
def read (n : ℕ) (c : ℝ) (t : ℕ → ℝ) (ω : Paths) (j : Fin n) :=
  Bridge.delta observations (clock c t j) (clock c t (j.val+1)) ω / factor c t j

theorem factor_pos (hs : Strict n t) (hc : 0 < c) (hi : i < n) : 0 < factor c t i :=
  mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr (length_pos hs hi))

theorem factor_sq (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (hi : i < n) :
    (factor c t i)^2 = ((clock c t (i+1)-clock c t i : NNReal) : ℝ) := by
  rw [NNReal.coe_sub (clock_mono ht hc (Nat.le_succ i) hi),clock_eq ht hc hi,
    clock_eq ht hc hi.le,factor,mul_pow,Real.sq_sqrt hc.le,
    Real.sq_sqrt (length_pos hs hi).le,lengths,mul_sub]

theorem meas_read (n : ℕ) (c : ℝ) (t : ℕ → ℝ) : Measurable (read n c t) :=
  Measurable.of_eval fun _ => (Bridge.meas_delta _ _ _).div_const _

theorem read_law (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (i : Fin n) :
    law.map (fun ω => read n c t ω i) = normal := by
  have he := clock_mono ht hc (Nat.le_succ i.val) i.isLt
  have hu := Smoothing.scale (factor_sq ht hs hc i.isLt)
  let d := factor c t i
  have hm : Measurable (fun x : ℝ => x/d) := measurable_id.div_const _
  change law.map ((fun x : ℝ => x/d) ∘ Bridge.delta observations
    (clock c t i) (clock c t (i.val+1))) = _
  rw [← Measure.map_map hm (Bridge.meas_delta _ _ _),Smoothing.increment_law observations he,
    Smoothing.noise,← hu.map_eq,Measure.map_map hm hu.measurable]
  have h : ((fun x : ℝ => x/d) ∘ (fun x : ℝ => d*x)) = id := by
    ext x; exact mul_div_cancel_left₀ _ (factor_pos hs hc i.isLt).ne'
  rw [h,Measure.map_id]

theorem joint (ht : Times n t) (hs : Strict n t) (hc : 0 < c) :
    MeasurePreserving (read n c t) law (product n) := by
  let τ := fun i : Fin (n+1) => clock c t i
  have ht' : Monotone τ := fun _ j h => clock_mono ht hc h (Nat.le_of_lt_succ j.isLt)
  have hi : iIndepFun (fun (i : Fin n) ω => read n c t ω i) law :=
    ((motion observations).hasIndepIncrements n τ ht').comp
      (fun i x => x/factor c t i.val) (fun _ => measurable_id.div_const _)
  have he := hi.map_fun_eq_pi_map
    (fun i => ((measurable_pi_apply i).comp (meas_read n c t)).aemeasurable)
  refine ⟨meas_read _ _ _,he.trans ?_⟩
  apply congrArg Measure.pi
  exact funext (read_law ht hs hc)

end RegularCapacity.GridObservation
end

/-!
# Prefixes of normalized increments and their Brownian observation spaces
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridObservation

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical Brownian ProbabilityTheory
open Smoothing (normal)
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c : ℝ}
  {D X Y : Action.L2}

def take (n i : ℕ) (v : Vec n) (j : Fin n) :=
  if j.val < i then v j else 0

def part (n : ℕ) (c : ℝ) (t : ℕ → ℝ) (i : ℕ) := take n i ∘ read n c t

abbrev visible (n i : ℕ) := Bridge.sees (take n i)

abbrev observed (n : ℕ) (c : ℝ) (t : ℕ → ℝ) (i : ℕ) := Bridge.sees (part n c t i)

theorem meas_take (n i : ℕ) : Measurable (take n i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j.val < i
  · simpa only [take,ite_eq_left h] using measurable_pi_apply (X := fun _ : Fin n => ℝ) j
  simp only [take,ite_eq_right h]
  exact measurable_const

theorem visible_mono (n : ℕ) : Monotone (visible n) := by
  intro i j hij
  have he : take n i = take n i ∘ take n j := by
    ext v l
    by_cases h : l.val < i
    · simp [take,h,h.trans_le hij]
    simp [take,h]
  apply Measurable.comap_le
  rw [he]
  exact (meas_take n i).comp (Bridge.sees_meas _)

def source (n i : ℕ) : Information (Vec n) :=
  ⟨fun _ => visible n i,monotone_const,fun _ => (meas_take n i).comap_le⟩

def pulled (n : ℕ) (c : ℝ) (t : ℕ → ℝ) (i : ℕ) : Information Paths :=
  ⟨fun _ => observed n c t i,monotone_const,
    fun _ => ((meas_take n i).comp (meas_read n c t)).comap_le⟩

def S (n i : ℕ) := ((source n i).past (product n)).space 0

def T (n : ℕ) (c : ℝ) (t : ℕ → ℝ) (i : ℕ) := ((pulled n c t i).past law).space 0

def W (c : ℝ) (t : ℕ → ℝ) (i : ℕ) := Action.prior.space (clock c t i)

instance instSource (n i : ℕ) : (S n i).HasOrthogonalProjection :=
  ((source n i).past (product n)).project _

instance instPulled (n : ℕ) (c : ℝ) (t : ℕ → ℝ) (i : ℕ) :
    (T n c t i).HasOrthogonalProjection :=
  ((pulled n c t i).past law).project _

instance instPast (c : ℝ) (t : ℕ → ℝ) (i : ℕ) : (W c t i).HasOrthogonalProjection :=
  Action.prior.project _

theorem S_mono (n : ℕ) : Monotone (S n) := fun _ _ hij _ h =>
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp h).mono (visible_mono n hij))

def row (hn : 0 < n) := ladder (S := S n) hn (fun _ _ h _ => S_mono n h)

theorem obs_eq_comap (n : ℕ) (c : ℝ) (t : ℕ → ℝ) (i : ℕ) :
    observed n c t i = MeasurableSpace.comap (read n c t) (visible n i) := by
  rw [visible,Bridge.sees,MeasurableSpace.comap_comp]
  rfl

theorem part_known (ht : Times n t) (hc : 0 < c) (hi : i ≤ n) :
    observed n c t i ≤ info observations (clock c t i) := by
  apply Measurable.comap_le
  refine @Measurable.of_eval Paths (Fin n) _ (info observations (clock c t i)) _
    (part n c t i) fun j => ?_
  by_cases h : j.val < i
  · simp only [part,Function.comp_apply,take,ite_eq_left h,read]
    exact (Bridge.delta_known observations (clock_mono ht hc h.le hi)
      (clock_mono ht hc h hi)).div_const _
  simp only [part,Function.comp_apply,take,ite_eq_right h]
  exact measurable_const

theorem past_le (ht : Times n t) (hc : 0 < c) (hi : i ≤ n) : T n c t i ≤ W c t i :=
  fun _ h => mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp h).mono (part_known ht hc hi))

theorem future_reads (ht : Times n t) (hc : 0 < c) (i : ℕ) :
    Measurable[Bridge.sees (fun ω => (part n c t i ω,future observations (clock c t i) ω))]
      (read n c t) := by
  have hf := Bridge.sees_meas
    (fun ω => (part n c t i ω,future observations (clock c t i) ω))
  refine @Measurable.of_eval Paths (Fin n) _
    (Bridge.sees (fun ω => (part n c t i ω,future observations (clock c t i) ω))) _
    (read n c t) fun j => ?_
  by_cases h : j.val < i
  · have he : (fun ω => read n c t ω j) = (fun v : Vec n => v j) ∘ part n c t i := by
      ext ω; simp [part,take,h]
    rw [he]
    exact (measurable_pi_apply j).comp hf.fst
  exact ((Bridge.after_after observations (clock_mono ht hc (le_of_not_gt h) j.isLt.le)
    (clock_mono ht hc (Nat.le_succ _) j.isLt)).div_const _).mono hf.snd.comap_le le_rfl

end RegularCapacity.GridObservation
end
