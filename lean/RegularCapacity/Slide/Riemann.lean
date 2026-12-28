import RegularCapacity.Slide.Speed

/-!
# Uniform quadrature on translated intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}

variable {g : ℝ → ℝ}

theorem quadrature (hg : Continuous g) (hu : UniformContinuous g) (ha : 0 < a) :
    ∃ n : ℕ, 0 < n ∧ ∀ t : ℝ, (∫ y in t..t+a, g y) ≤
      a * (avg (fun i : Fin n => g (t + point a i)) + a) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu a ha
  obtain ⟨n,hn⟩ := exists_nat_gt (a/δ)
  have hp : (0:ℝ) < n := (div_pos ha hδ).trans hn
  have hn' : 0 < n := by exact_mod_cast hp
  have hw : a / n < δ := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  refine ⟨n,hn',?_⟩
  intro t
  let y (i : ℕ) := t + knot a n i
  have hm (i : ℕ) : y (i+1) = y i + a/n := by simp [y,step,add_assoc]
  have hi (i : ℕ) : IntervalIntegrable g volume (y i) (y (i+1)) :=
    hg.intervalIntegrable _ _
  have he := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := y) (fun i _ => hi i)
  rw [show y 0 = t by simp [y,first],show y n = t+a by rw [show y n = t+knot a n n from rfl,last hn']] at he
  rw [← he]
  refine le_trans (Finset.sum_le_sum (g := fun i => a/n * (g (y i) + a)) ?_) ?_
  · intro i _
    have ho : y i ≤ y (i+1) := by rw [hm];exact le_add_of_nonneg_right (div_pos ha hp).le
    refine (intervalIntegral.integral_mono_on ho (hi i)
      (intervalIntegrable_const (c := g (y i) + a)) ?_).trans_eq ?_
    · intro x hx
      have hh : dist x (y i) < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith only [hx.2,hm i,hw]
      have h := hd hh
      rw [Real.dist_eq] at h
      linarith only [(le_abs_self _).trans h.le]
    rw [intervalIntegral.integral_const,hm,add_sub_cancel_left,smul_eq_mul]
  rw [to_sum a (fun i => g (y i) + a) hn',avg_add _ (fun _ => a),avg_const hn']
  exact le_rfl

end RegularCapacity.Slide
end

/-!
# Almost constant integrated mass gives a lower bound on every interior mean
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}

def Regular (C : Clock) (a : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, |C.time t - t| ≤ a^2

def core (a : ℝ) := Ioc a (1-2*a)

theorem core_mem (ha : 0 ≤ a) (ht : t ∈ core a) : t ∈ Icc (0:ℝ) 1 :=
  ⟨ha.trans ht.1.le,ht.2.trans (by linarith)⟩

theorem core_sub (_ha : 0 ≤ a) (hr : r ∈ Icc 0 a) (ht : t ∈ core a) :
    t ∈ Ioc r (1-2*r) :=
  ⟨hr.2.trans_lt ht.1,ht.2.trans (by linarith [hr.2])⟩

theorem segment (C : Clock) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ y in Ioc s t, C.d y) = C.time t - C.time s := by
  let F (r : ℝ) := ∫ y in (0:ℝ)..r, C.d y
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : C.time r = F r := by
    rw [Warp.Clock.time,Projection.through,timeMeasure,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,min_eq_right hr.2]
    exact (intervalIntegral.integral_of_le hr.1).symm
  have hi (x y : ℝ) (h₁ : 0 ≤ x) (h₂ : x ≤ y) (h₃ : y ≤ 1) :
      IntervalIntegrable C.d volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₂).mpr
      (C.integrable.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc h₁ h₃) le_rfl))
  rw [he _ ⟨hs.trans hst,ht⟩,he _ ⟨hs,hst.trans ht⟩,← intervalIntegral.integral_of_le hst]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 s le_rfl hs (hst.trans ht)) (hi s t hs hst ht))

theorem lower (ha : 0 < a) (hc : Regular C a) (ht : t ∈ core a)
    (hg : Integrable g timeMeasure) (he : (∫ y, |C.d y - g y| ∂timeMeasure) ≤ a^2) :
    a - 3*a^2 ≤ ∫ y in t..t+a, g y := by
  have h₀ := (core_mem ha.le ht).1
  have h₁ : t+a ≤ 1 := by linarith only [ht.2,ha]
  have h₂ : t ≤ t+a := le_add_of_nonneg_right ha.le
  have hm : volume.restrict (Ioc t (t+a)) ≤ timeMeasure :=
    Measure.restrict_mono (Ioc_subset_Ioc h₀ h₁) le_rfl
  have hv : (∫ y in Ioc t (t+a), |C.d y - g y|) ≤ a^2 :=
    (integral_mono_measure hm (Eventually.of_forall fun _ => abs_nonneg _)
      (C.integrable.sub hg).abs).trans he
  have hd := (abs_integral_le_integral_abs (f := fun y => C.d y - g y)
    (μ := volume.restrict (Ioc t (t+a)))).trans hv
  rw [integral_sub (C.integrable.mono_measure hm) (hg.mono_measure hm),segment C h₀ h₂ h₁] at hd
  rw [intervalIntegral.integral_of_le h₂]
  linarith only [(abs_le.mp hd).2,(abs_le.mp (hc _ (core_mem ha.le ht))).2,
    (abs_le.mp (hc (t+a) ⟨h₀.trans h₂,h₁⟩)).1]

end RegularCapacity.Slide
end

/-!
# Composition of clocks and equal mixtures of nonnegative densities
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}

def move (B C : Clock) : Clock where
  d t := B.d t * C.d (B.time t)
  nonneg t := mul_nonneg (B.nonneg t) (C.nonneg _)
  measurable := B.measurable.mul (C.measurable.comp B.map.measurable)
  integrable := (B.substitute C.integrable).1
  total := (B.substitute C.integrable).2.trans C.total

theorem move_time (B C : Clock) (t : ℝ) : (move B C).time t = C.time (B.time t) :=
  B.initial C.integrable t

theorem avg_meas {f : Fin n → ℝ → ℝ} (h : ∀ i, Measurable (f i)) :
    Measurable (fun t => avg (fun i => f i t)) :=
  (Finset.measurable_fun_sum _ (fun i _ => h i)).div_const _

theorem avg_int {f : Fin n → ℝ → ℝ} (h : ∀ i, Integrable (f i) timeMeasure) :
    Integrable (fun t => avg (fun i => f i t)) timeMeasure :=
  (integrable_finsetSum _ (fun i _ => h i)).div_const _

theorem avg_integral {f : Fin n → ℝ → ℝ} (h : ∀ i, Integrable (f i) timeMeasure) :
    (∫ t, avg (fun i => f i t) ∂timeMeasure) =
    avg (fun i => ∫ t, f i t ∂timeMeasure) := by
  unfold avg
  rw [integral_div,integral_finsetSum _ (fun i _ => h i)]

theorem avg_nonneg {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (by positivity)

theorem avg_mul (r : ℝ) (f : Fin n → ℝ) :
    avg (fun i => r * f i) = r * avg f := by
  rw [avg,← Finset.mul_sum,avg,mul_div_assoc]

def mixture (hn : 0 < n) (F : Fin n → Clock) : Clock where
  d t := avg (fun i => (F i).d t)
  nonneg t := avg_nonneg fun i => (F i).nonneg t
  measurable := avg_meas (f := fun i => (F i).d) fun i => (F i).measurable
  integrable := avg_int (f := fun i => (F i).d) fun i => (F i).integrable
  total := by
    rw [avg_integral (f := fun i => (F i).d) fun i => (F i).integrable]
    simp only [Warp.Clock.total,avg_const hn]

def shifted (ha : a ∈ Icc (0:ℝ) (1/3)) (C : Clock) (i : Fin n) :=
  move (clock (valid ha i)) C

end RegularCapacity.Slide
end
