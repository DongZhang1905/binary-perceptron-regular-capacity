import RegularCapacity.Delay.Arc
import RegularCapacity.GridObservation.Equivalent
import RegularCapacity.Protection.Grid
import RegularCapacity.Exact.Success

/-!
# Sufficient separation of the row clock from the delayed column clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridEstimate

open MeasureTheory Filter Topology Set
open GridObservation GridGame Mesh Projection Canonical Protection
open scoped Real
variable {n i : ℕ} {r a : ℝ} {P Q : Columns.Path} {D : Action.L2}
variable {t : ℕ → ℝ} {x v : ℝ}

def Separated (n : ℕ) (t : ℕ → ℝ) (x v : ℝ) :=
  ∀ r ∈ Icc (0:ℝ) (1-δ x), ∃ i < n, (1-δ x)*t i ≤ r ∧ r ≤ Delay.moved v (t i)

theorem tail_at_cell (ht : Times n t)
    (h : Reduced n t a (1-δ x) P D) (ha : 0 < a)
    (hi : i < n) (hr : (1-δ x)*t i ≤ r) :
    a * ‖Action.prior.residual r D‖^2 ≤ capacityAt P.h (t i) := by
  have hv : 0 ≤ capacityAt P.h (t i) := integral_nonneg fun _ => sq_nonneg _
  suffices he : a * ‖Action.prior.residual r D‖^2 ≤ (1-δ x) * capacityAt P.h (t i) from
    he.trans (mul_le_of_le_one_left hv (sub_le_self _ (delta_pos _).le))
  rcases (Nat.zero_le i).eq_or_lt with rfl|hp
  · rw [ht.start]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (trivial_error Action.prior D r) 2)
      ha.le).trans h.2.2.2.1
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (later_error Action.prior D hr) 2)
    ha.le).trans (h.2.2.2.2 i hp hi)

def ratio (x v : ℝ) := v ^ 4 / q x ^ 4

theorem ratio_range (hv : v ∈ Ioc (0:ℝ) (q x)) : ratio x v ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (pow_pos hv.1 _) (pow_pos (q_pos x) _),
    (div_le_one (pow_pos (q_pos x) _)).mpr (pow_le_pow_left₀ hv.1.le hv.2 _)⟩

theorem ratio_eq (x v z : ℝ) : q x ^ 4 * (ratio x v * z) = v ^ 4 * z := by
  rw [ratio,← mul_assoc,mul_div_cancel₀ _ (pow_pos (q_pos x) 4).ne']

theorem eps_compare (hx : 16 ≤ x) (hv : v ∈ Ioc (0:ℝ) (q x)) (r : ℝ) :
    ε x ^ 2 * (1-r)^2/10 ≤ (1-v)^2 * (1-r)^2/10 := by
  have he : ε x ≤ 1-v := sub_le_sub_left hv.2 _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (eps_pos hx).le he 2)
      (sq_nonneg _)) (by norm_num)

theorem remaining (ht : Times n t) (hx : 16 ≤ x) (hv : v ∈ Ioc (0:ℝ) (q x))
    (h : Reduced n t a (1-δ x) P D) (ha : 0 < a) (hlag : Separated n t x v)
    (hd : Delay.Covers v P Q) (hr : r ∈ Icc (0:ℝ) (1-δ x)) :
    q x ^ 4 * (ratio x v * a * ‖Action.prior.residual r D‖^2) + ε x ^ 2 * (1-r)^2/10 ≤
      capacityAt Q.h r := by
  obtain ⟨i,hi,hl,hu⟩ := hlag r hr
  rw [mul_assoc (ratio x v),ratio_eq]
  apply le_trans _ (hd.2.2 (t i) (ht.range hi.le) r ⟨hr.1,hu⟩)
  exact add_le_add (mul_le_mul_of_nonneg_left (tail_at_cell ht h ha hi hl)
    (pow_nonneg hv.1.le _)) (eps_compare hx hv _)

theorem transfer (ht : Times n t) (hx : 16 ≤ x) (hv : v ∈ Ioc (0:ℝ) (q x))
    (ha : 0 < a) (ha' : a ≤ 2) (hlag : Separated n t x v)
    (h : Reduced n t a (1-δ x) P D) (hc : a/2 ≤ capacityAt P.h 0) :
    v^4 / denom x * a ≤ Canonical.value := by
  have hq : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans_lt (q_lt hx)⟩
  obtain ⟨Q,hQ⟩ := Delay.delay h.1 hq
  have hh : ∀ᵐ ω ∂law, 0 ≤ coord (1-δ x).toNNReal ω + D ω := by
    filter_upwards [h.2.1,Brownian.obs_eq observations (1-δ x).toNNReal] with ω hw he
    rwa [he]
  have hr := ratio_range hv
  have hp := mul_pos hr.1 ha
  have hu := (mul_le_of_le_one_left ha.le hr.2).trans ha'
  have htot := h.2.2.2.1.trans (mul_le_of_le_one_left
    (show 0 ≤ capacityAt P.h 0 from integral_nonneg fun _ => sq_nonneg _)
    (sub_le_self _ (delta_pos _).le))
  have he : v ^ 4 / denom x * a = adjusted x (ratio x v * a) := by
    rw [adjusted,div_mul_eq_mul_div,div_mul_eq_mul_div,ratio_eq]
  rw [he]
  apply (Canonical.natural_iff observations (adj_pos hx hp)).mp
  have hc' : ratio x v * a / 2 ≤ ratio x v * capacityAt P.h 0 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hc hr.1.le
  refine ⟨Q,hQ.1,protect observations (RegularCapacity.Positive.revealed observations)
    (RegularCapacity.Positive.endpoint_ae _) hx hp hu hh h.2.2.1 hc' ?_ ?_
      (fun _ => remaining ht hx hv h ha hlag hQ) ?_⟩
  · rw [mul_assoc];exact mul_le_mul_of_nonneg_left htot hr.1.le
  · rw [ratio_eq];exact hQ.initial hq
  intro r hr'
  exact (eps_compare hx hv _).trans
    (hQ.2.1 r ⟨(sub_nonneg.mpr (delta_lt hx).le).trans hr'.1,hr'.2⟩)

theorem general (ht : Times n t) (hs : Strict n t) (hx : 16 ≤ x)
    (hv : v ∈ Ioc (0:ℝ) (q x)) (hlag : Separated n t x v) :
    v^4 / denom x * A ht ≤ Canonical.value := by
  have hc := sub_pos.mpr (delta_lt hx)
  obtain ⟨P,D,h,hc'⟩ := compress ht hs hc
  exact transfer ht hx hv (grid_pos _) (bound _) hlag h hc'

end RegularCapacity.GridEstimate
end

/-!
# An explicit algebraic bound for the discretization gap
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}

theorem fourth (hu : u ∈ Icc (0:ℝ) 1) : 1-u^4 ≤ 4*(1-u) := by
  have h := hu.2
  have h₂ := pow_le_one₀ hu.1 h (n := 2)
  have h₃ := pow_le_one₀ hu.1 h (n := 3)
  have hm := mul_le_mul_of_nonneg_left
    (show 1+u+u^2+u^3 ≤ 4 by linarith) (sub_nonneg.mpr h)
  linarith only [hm]

theorem inverse_sq (hu : 0 ≤ u) : 1-2*u ≤ 1/(1+u)^2 := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg u,pow_nonneg hu 3]

theorem root_product (hx : 16 ≤ x) :
    √2 * √(log x) ≤ log x := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (log_pos hx).le
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (log_pos hx).le,sq]
  exact mul_le_mul_of_nonneg_right (by linarith [(logs hx).1]) (log_pos hx).le

theorem factor_width (hx : 16 ≤ x) : 1 - q x ^ 4 / denom x ≤ 16 * log x / x := by
  let y := √2 * buffer x
  have hy : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg _) (buffer_pos hx).le
  have hh : y ≤ 4 * log x / x := by
    rw [show y = √2 * buffer x from rfl,buffer_eq hx,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [root_product hx]) (positive hx).le
  have he := (fourth ⟨(q_pos x).le,(q_lt hx).le⟩).trans
    (mul_le_mul_of_nonneg_left (eps_upper x) (by norm_num))
  have hz : q x ^ 4 - 2*y ≤ q x ^ 4 / denom x := by
    have hl := mul_le_mul_of_nonneg_left (inverse_sq hy) (pow_nonneg (q_pos x).le 4)
    have ht := mul_le_mul_of_nonneg_right (pow_le_one₀ (q_pos x).le
      (q_lt hx).le (n := 4)) hy
    rw [← mul_div_assoc,mul_one] at hl
    change q x ^ 4 - 2*y ≤ q x ^ 4 / (1+y)^2
    linarith only [hl,ht]
  rw [show 16 * log x / x = 4*(2*log x/x) + 2*(4*log x/x) by ring]
  linarith only [hz,he,hh]

theorem absolute_gap (hx : 16 ≤ x) (ha : 0 ≤ u) (hb : u ≤ 2) :
    u - adjusted x u ≤ 32 * log x / x := by
  rw [adjusted,← one_sub_mul]
  have := log_pos hx
  have := positive hx
  exact (mul_le_mul (factor_width hx) hb ha (by positivity)).trans_eq (by ring)

theorem inverse_grid (hk : 1 ≤ u) : 16 ≤ (128*u)^2 ∧
    32 * log ((128*u)^2) / ((128*u)^2) ≤ 1 / (2*u) := by
  have hh : 0 < u := by linarith
  refine ⟨by nlinarith,?_⟩
  rw [Real.log_pow]
  push_cast
  have h := Real.log_le_sub_one_of_pos (show 0 < 128*u by positivity)
  field_simp
  linarith only [h]

end RegularCapacity.Protection
end

/-!
# Time discretization with explicit constants for the regular capacity
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridEstimate

open MeasureTheory Filter Topology Set
open GridObservation GridGame Mesh Projection Canonical Protection
open scoped Real
variable {n i : ℕ} {r a : ℝ} {P Q : Columns.Path} {D : Action.L2}

theorem partition (hn : 16 ≤ n) : Times n (geom n) where
  positive := by omega
  start := start hn
  finish := finish n
  ordered _ _ h _ := order hn h

theorem strict (hn : 16 ≤ n) : Strict n (geom n) := fun _ => increasing hn

theorem interval (hn : 16 ≤ n) : q n ∈ Ioo (0:ℝ) 1 := ⟨q_pos _,q_lt (size hn)⟩

theorem lower (hn : 16 ≤ n) : adjusted n (A (partition hn)) ≤ Canonical.value := by
  apply general (partition hn) (strict hn) (size hn) (v := q n) ⟨q_pos _,le_rfl⟩
  intro r hr
  obtain ⟨i,hi,hl,hu⟩ := locate hn hr
  exact ⟨i,hi,hl,hu.trans (lag hn hi)⟩

def finite (hn : 16 ≤ n) :=
  capacity (row (partition hn).positive) (geom n) (endpoint (partition hn) (strict hn))

theorem finite_eq (hn : 16 ≤ n) : finite hn = A (partition hn) :=
  gaussian_capacity _ _

theorem enclosure (hn : 16 ≤ n) :
    adjusted n (finite hn) ≤ Canonical.value ∧ Canonical.value ≤ finite hn := by
  rw [finite_eq]
  exact ⟨lower hn,grid_upper _⟩

/-- Both sides refer to the original game on a product of n independent
standard normals. The value in the middle is the regular capacity. -/
theorem discretization (hn : 16 ≤ n) :
    let qₙ := (n:ℝ)^((-2:ℝ)/n)
    let bₙ := 4*√(Real.log n)/n
    qₙ^4/(1+√2*bₙ)^2 * finite hn ≤ Exact.value ∧ Exact.value ≤ finite hn := by
  dsimp only
  rw [← q_explicit hn,← buffer_eq (size hn),Exact.equality]
  exact enclosure hn

theorem gap (hn : 16 ≤ n) :
    finite hn - adjusted n (finite hn) ≤ 32*Real.log n / n := by
  rw [finite_eq]
  exact absolute_gap (size hn) (grid_pos _).le (bound _)

def cells (k : ℕ) := (128*k)^2

theorem sufficient {k : ℕ} (hk : 0 < k) : 16 ≤ cells k := by
  unfold cells
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact_mod_cast (inverse_grid h).1

theorem width {k : ℕ} (hk : 0 < k) :
    finite (sufficient hk) - adjusted (cells k) (finite (sufficient hk)) ≤
      1/(2*(k:ℝ)) := by
  refine (gap (sufficient hk)).trans ?_
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  simpa only [cells,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using (inverse_grid h).2

theorem half_tolerance {k : ℕ} (hk : 0 < k) :
    Exact.value ≤ finite (sufficient hk) ∧
    finite (sufficient hk) ≤ Exact.value + 1/(2*(k:ℝ)) := by
  rw [Exact.equality]
  have h := enclosure (sufficient hk)
  exact ⟨h.2,by linarith only [h.1,width hk]⟩

end RegularCapacity.GridEstimate
end
