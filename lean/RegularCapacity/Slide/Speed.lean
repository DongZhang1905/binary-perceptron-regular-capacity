import RegularCapacity.Warp.Deviation

/-!
# A family of clocks translating the middle of the unit interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}

def bar (s : ℝ) := (Iic s).indicator (fun _ => (1:ℝ))

theorem bar_int (s : ℝ) : Integrable (bar s) timeMeasure :=
  (integrable_const _).indicator measurableSet_Iic

theorem bar_meas (s : ℝ) : Measurable (bar s) := measurable_const.indicator measurableSet_Iic

theorem bar_range (s t : ℝ) : bar s t ∈ Icc (0:ℝ) 1 := by
  by_cases h : t ≤ s <;> simp [bar,h]

theorem bar_mass (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t, bar s t ∂timeMeasure) = s := by
  rw [bar,integral_indicator measurableSet_Iic,Warp.Clock.mass hs]

theorem bar_part (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in Iic t, bar s x ∂timeMeasure) = min s t := by
  rw [bar,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Iic]
  exact Warp.Clock.mass ⟨le_min hs.1 ht.1,(min_le_left _ _).trans hs.2⟩

def speed (r t : ℝ) := 1/2 + bar r t + (1/2) * bar (1-2*r) t

theorem positive (r t : ℝ) : 0 < speed r t := by
  unfold speed
  linarith only [(bar_range r t).1,(bar_range (1-2*r) t).1]

theorem integrable (r : ℝ) : Integrable (speed r) timeMeasure :=
  ((integrable_const _).add (bar_int r)).add ((bar_int _).const_mul _)

theorem measurable (r : ℝ) : Measurable (speed r) :=
  (measurable_const.add (bar_meas r)).add (measurable_const.mul (bar_meas _))

theorem front (hr : r ∈ Icc (0:ℝ) (1/3)) : r ∈ Icc (0:ℝ) 1 :=
  ⟨hr.1,hr.2.trans (by norm_num)⟩

theorem back (hr : r ∈ Icc (0:ℝ) (1/3)) : 1-2*r ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [hr.2],by linarith [hr.1]⟩

theorem total (hr : r ∈ Icc (0:ℝ) (1/3)) : (∫ t, speed r t ∂timeMeasure) = 1 := by
  have hv : (∫ _ : ℝ, (1/2:ℝ) ∂timeMeasure) = 1/2 := by
    simp [timeMeasure,Measure.real]
  unfold speed
  erw [integral_add ((integrable_const _).add (bar_int _)) ((bar_int _).const_mul _),
    integral_add (integrable_const _) (bar_int _),hv,integral_const_mul,bar_mass (front hr),
    bar_mass (back hr)]
  ring

def clock (hr : r ∈ Icc (0:ℝ) (1/3)) : Clock :=
  ⟨speed r,fun t => (positive r t).le,measurable r,integrable r,total hr⟩

end RegularCapacity.Slide
end

/-!
# Uniform distortion and exact translation in the interior
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}

variable (hr : r ∈ Icc (0:ℝ) (1/3))

theorem cumulative (ht : t ∈ Icc (0:ℝ) 1) :
    (clock hr).time t = t/2 + min r t + (1/2) * min (1-2*r) t := by
  have hv : (∫ _ in Iic t, (1/2:ℝ) ∂timeMeasure) = t/2 := by
    have he := Warp.Clock.mass ht
    rw [setIntegral_const,smul_eq_mul,mul_one] at he
    rw [setIntegral_const,smul_eq_mul,he]
    ring
  change (∫ x in Iic t, speed r x ∂timeMeasure) = _
  unfold speed
  erw [integral_add ((integrable_const _).add (bar_int _).integrableOn)
    ((bar_int _).integrableOn.const_mul _),
    integral_add (integrable_const _) (bar_int _).integrableOn,hv,integral_const_mul,
    bar_part (front hr) ht,bar_part (back hr) ht]

theorem middle (ht : t ∈ Ioc r (1-2*r)) :
    (clock hr).time t = t+r ∧ (clock hr).d t = 1 := by
  have hv : t ∈ Icc (0:ℝ) 1 := ⟨hr.1.trans ht.1.le,ht.2.trans (back hr).2⟩
  constructor
  · rw [cumulative hr hv,min_eq_left ht.1.le,min_eq_right ht.2];ring
  change speed r t = _
  simp [speed,bar,not_le.mpr ht.1,ht.2]
  norm_num

theorem deviation : (clock hr).deviation ≤ 2*r := by
  let g t := 1/2 + bar r t - (1/2) * bar (1-2*r) t
  have h₁ : Integrable (fun t : ℝ => (1/2:ℝ) + bar r t) timeMeasure :=
    (integrable_const _).add (bar_int r)
  have h₂ := (bar_int (1-2*r)).const_mul (1/2 : ℝ)
  have hh : (∫ t, g t ∂timeMeasure) = 2*r := by
    have hv : (∫ _ : ℝ, (1/2:ℝ) ∂timeMeasure) = 1/2 := by
      simp [timeMeasure,Measure.real]
    unfold g
    rw [integral_sub h₁ h₂,integral_add (integrable_const _) (bar_int _),hv,
      integral_const_mul,bar_mass (front hr),bar_mass (back hr)]
    ring
  refine le_trans (integral_mono_ae (clock hr).dev_int (h₁.sub h₂) ?_) hh.le
  apply Eventually.of_forall
  intro t
  change |speed r t - 1| ≤ g t
  unfold speed g
  exact abs_le.mpr ⟨by linarith only [(bar_range r t).1],
    by linarith only [(bar_range (1-2*r) t).2]⟩

end RegularCapacity.Slide
end

/-!
# Equal-weight sample points for averaging over a short interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}

def avg (f : Fin n → ℝ) := (∑ i, f i) / (n:ℝ)

theorem avg_mono {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avg_add (f g : Fin n → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

theorem avg_sub (f g : Fin n → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg,Finset.sum_sub_distrib,sub_div]

theorem avg_const (hn : 0 < n) (c : ℝ) : avg (fun _ : Fin n => c) = c := by
  simp [avg,mul_div_cancel_left₀,hn.ne']

def knot (a : ℝ) (n i : ℕ) := (i:ℝ) * (a / n)

def point (a : ℝ) (i : Fin n) := knot a n i

theorem step (a : ℝ) (n i : ℕ) : knot a n (i+1) = knot a n i + a/n := by
  simp only [knot,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem first (a : ℝ) (n : ℕ) : knot a n 0 = 0 := by simp [knot]

theorem last (hn : 0 < n) (a : ℝ) : knot a n n = a := by
  rw [knot,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem point_mem (ha : 0 ≤ a) (i : Fin n) : point a i ∈ Icc 0 a := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  refine ⟨mul_nonneg (by positivity) (by positivity),?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (by positivity : 0 ≤ a / n)).trans_eq
    (last hn a)

theorem valid (ha : a ∈ Icc (0:ℝ) (1/3)) (i : Fin n) :
    point a i ∈ Icc (0:ℝ) (1/3) :=
  ⟨(point_mem ha.1 i).1,(point_mem ha.1 i).2.trans ha.2⟩

theorem to_sum (a : ℝ) (f : ℕ → ℝ) (_hn : 0 < n) :
    ∑ i ∈ Finset.range n, a / n * f i = a * avg (fun i : Fin n => f i) := by
  rw [← Finset.mul_sum,avg,Fin.sum_univ_eq_sum_range]
  ring

end RegularCapacity.Slide
end
