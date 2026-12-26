import RegularCapacity.Precision.Routine

/-!
# Normalized matrices from integer answers to raw entry queries
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ t : ℝ} {H W J : ℕ}
open RowTail
variable {r V U d : ℕ}

abbrev Answers (p q : ℕ) := Fin p → Fin q → ℤ

def Reads (X : Rect p q) (Y : Answers p q) :=
  ∀ i j, |(Y i j:ℝ) - (q:ℝ)^6*X i j| ≤ 1

def denom (q : ℕ) := Nat.sqrt (q^13)

theorem denom_size (q : ℕ) : q^6 ≤ denom q ∧ denom q ≤ q^13 := by
  refine ⟨Nat.le_sqrt.mpr ?_,Nat.sqrt_le_self _⟩
  rcases Nat.eq_zero_or_pos q with hz|hp
  · simp [hz]
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp (by decide)

theorem denom_close (q : ℕ) : |(q:ℝ)^6*√(q:ℝ) - denom q| ≤ 1 := by
  have he : ((q:ℝ)^6*√(q:ℝ))^2 = ((q^13:ℕ):ℝ) := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast;ring
  have hl : (denom q:ℝ)^2 ≤ ((q:ℝ)^6*√(q:ℝ))^2 := by
    rw [he,sq]
    exact_mod_cast Nat.sqrt_le (q^13)
  have hu : ((q:ℝ)^6*√(q:ℝ))^2 ≤ ((denom q:ℝ)+1)^2 := by
    rw [he,sq]
    exact_mod_cast (Nat.lt_succ_sqrt (q^13)).le
  have h₁ := le_of_sq_le_sq hl (by positivity)
  have h₂ := le_of_sq_le_sq hu (by positivity)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def clamp (q : ℕ) (m : ℤ) := if |m| ≤ (q:ℤ)^8 + 1 then m else 0

def observed (Y : Answers p q) : Extension.Mat p q :=
  of fun i j => (clamp q (Y i j):ℝ)/denom q

theorem clamp_bound (q : ℕ) (m : ℤ) : |clamp q m| ≤ (q:ℤ)^8+1 := by
  unfold clamp;split
  · assumption
  rw [abs_zero];positivity

theorem scaled_raw (hq : 0 < q) (X : Rect p q) (i : Fin p) (j : Fin q) :
    √(q:ℝ)*scaled q X i j = X i j := by
  rw [scaled,Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀
    (by positivity : √(q:ℝ) ≠ 0)];rfl

theorem Reads.small {X : Rect p q} {Y : Answers p q} (h : Reads X Y)
    (ha : Bound (scaled q X) K) (hk : √K ≤ q) (hq : 1 ≤ (q:ℝ)) (i : Fin p) (j : Fin q) :
    clamp q (Y i j) = Y i j := by
  have hq' : 0 < q := by exact_mod_cast (show 0 < (q:ℝ) by linarith)
  have hx : |X i j| ≤ (q:ℝ)^2 := by
    rw [← scaled_raw hq' X i j,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),sq]
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
      ((ha.entry i j).trans hk) (abs_nonneg _) (by positivity)
  have he : |(Y i j:ℝ)| ≤ (q:ℝ)^8+1 := by
    have ht := abs_add_le ((Y i j:ℝ)-(q:ℝ)^6*X i j) ((q:ℝ)^6*X i j)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ q^6)] at ht
    linarith only [ht,h i j,mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ q^6 by positivity)]
  exact ite_eq_left (by exact_mod_cast he)

end RegularCapacity.Precision
end

/-!
# Input normalization and clamping need only logarithmic bit precision
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ t : ℝ} {H W J : ℕ}
open RowTail
variable {r V U d : ℕ}

theorem denom_budget (hq : 2 ≤ (q:ℝ)) :
    (1+(q:ℝ))*q^3 ≤ denom q := by
  have hd : (q:ℝ)^6 ≤ denom q := by exact_mod_cast (denom_size q).1
  apply le_trans _ hd
  have he : 1+(q:ℝ) ≤ q^3 := (show 1+(q:ℝ) ≤ q^2 by nlinarith).trans
    (pow_le_pow_right₀ (by linarith) (by decide))
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring)

theorem Reads.close {X : Rect p q} {Y : Answers p q} (h : Reads X Y)
    (ha : Bound (scaled q X) K) (hk : √K ≤ q) (hq : 2 ≤ (q:ℝ)) :
    Close (scaled q X) (observed Y) := by
  have hq' : 0 < q := by exact_mod_cast (show 0 < (q:ℝ) by linarith)
  have hd : 0 < (denom q:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < q^6) (denom_size q).1)
  intro i j
  rw [observed,of_apply,h.small ha hk (by linarith)]
  have he : |(Y i j : ℝ) - scaled q X i j*denom q| ≤ 1+q := by
    have hm := mul_le_mul (denom_close q) ((ha.entry i j).trans hk)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul,one_mul] at hm
    have hs := h i j
    rw [← scaled_raw hq' X i j] at hs
    rw [show (Y i j:ℝ) - scaled q X i j*denom q =
      ((Y i j:ℝ) - (q:ℝ)^6*(√(q:ℝ)*scaled q X i j)) +
      ((q:ℝ)^6*√(q:ℝ)-denom q)*scaled q X i j by ring]
    exact (abs_add_le _ _).trans (add_le_add hs hm)
  rw [show (Y i j:ℝ)/denom q - scaled q X i j =
    ((Y i j:ℝ)-scaled q X i j*denom q)/denom q by field_simp,abs_div,Nat.abs_cast]
  apply (div_le_div_of_nonneg_right he hd.le).trans
  rw [div_le_div_iff₀ hd (by positivity),one_mul,Nat.cast_pow]
  exact denom_budget hq

theorem reads_exist (X : Rect p q) : ∃ Y : Answers p q, Reads X Y := by
  refine ⟨fun i j => ⌊(q:ℝ)^6*X i j⌋,fun i j => ?_⟩
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((q:ℝ)^6*X i j)],
    by linarith [Int.floor_le ((q:ℝ)^6*X i j)]⟩

end RegularCapacity.Precision
end

/-!
# Uniform success for all admissible integer oracle answers
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ t : ℝ} {H W J : ℕ}
open RowTail
variable {r V U d : ℕ}

def Works (b ε δ : ℝ) (s : Routine k) (F : Extension.Inputs k) (z : Raw k p q) : Prop :=
  ∀ Y : Answers p q, Reads z.2 Y → ∀ f : Tape k p q, AccurateSeed δ z.1 f →
    (∀ i, b ≤ (scaled q z.2 *ᵥ s.compute (observed Y) f) i) ∧
    gap (F p q z) (s.compute (observed Y) f) < ε*√(q:ℝ)

theorem discrete (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ ε > 0, ∃ δ > 0, ∃ k : ℕ, ∃ s : Routine k, ∃ L : ℝ, ∃ F : Extension.Inputs k,
      Extension.Regular L F ∧ ∀ᶠ w in typical k a, Works b ε δ s F w.2 := by
  obtain ⟨b,hb,hi⟩ := uniform ha h
  refine ⟨b,hb,fun ε he => ?_⟩
  obtain ⟨δ,hd,k,s,L,F,hF,hP⟩ := hi ε he
  refine ⟨δ,hd,k,s,L,F,hF,?_⟩
  have hn : Tendsto (fun w : Space k => (w.1.2:ℝ)) (typical k a) atTop :=
    (tendsto_natCast_atTop_atTop.comp (n_top a)).comp high_dim
  filter_upwards [hP,raw_bound k a,hn.eventually (eventually_ge_atTop (√(level a))),
    hn.eventually (eventually_ge_atTop 2)] with w hw hA hq hq'
  exact fun Y hy f hf => hw _ f (hy.close hA hq hq') hf

end RegularCapacity.Precision
end
