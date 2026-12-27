import RegularCapacity.Lattice.Value
import RegularCapacity.HeightGame.State
import RegularCapacity.Width.Poly

/-!
# Numerator and denominator budgets for a finite rational sum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Width
variable {ι κ α β : Type} {j k m n q t u l : ℕ} {x y : ℚ}

def Small (t : ℕ) (x : ℚ) := Fits t (x:ℝ)

theorem zero (t : ℕ) : Small t 0 := by simp only [Small,Rat.cast_zero];exact zeros _ _

theorem one (t : ℕ) : Small t 1 := by simp only [Small,Rat.cast_one];exact ones _ _

theorem num (k : ℕ) : Small k (k:ℚ) := by simpa [Small] using Width.nat k

theorem two : Small 2 2 := by simpa using num 2
theorem three : Small 3 3 := by simpa using num 3

theorem Small.mono (h : Small t x) (htu : t ≤ u) : Small u x := Fits.mono h htu

theorem Small.mul (hx : Small t x) (hy : Small u y) : Small (t+u) (x*y) := by
  rw [Small,Rat.cast_mul]
  exact Fits.mul hx hy

theorem Small.div (hx : Small t x) (hy : Small u y) : Small (t+u) (x/y) := by
  rw [Small,Rat.cast_div]
  exact Fits.div hx hy

theorem Small.add (hx : Small t x) (hy : Small u y) : Small (t+u+1) (x+y) := by
  rw [Small,Rat.cast_add]
  exact Fits.add hx hy

theorem Small.sub (hx : Small t x) (hy : Small u y) : Small (t+u+1) (x-y) := by
  rw [Small,Rat.cast_sub]
  exact Fits.sub hx hy

theorem Small.neg (hx : Small t x) : Small t (-x) := by rw [Small,Rat.cast_neg];exact Fits.neg hx

theorem Small.pow (hx : Small t x) (k : ℕ) : Small (k*t) (x^k) := by
  rw [Small,Rat.cast_pow]
  exact Fits.pow hx k

theorem partial_sum {f : α → ℚ} (h : ∀ i, Small t (f i)) (s : Finset α) :
    Small (s.card*(t+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul]
    exact ((h i).add ih).mono (by omega)

theorem sum [Fintype α] {f : α → ℚ} (h : ∀ i, Small t (f i)) :
    Small (Fintype.card α*(t+1)) (∑ i, f i) := partial_sum h Finset.univ

end RegularCapacity.BitLP
end

/-!
# Widths of the reduced numerator and denominator
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Width
variable {ι κ α β : Type} {j k m n q t u l : ℕ} {x y : ℚ}

theorem Small.reduced (h : Small t x) : x.num.natAbs ≤ 2^t ∧ x.den ≤ 2^t := by
  obtain ⟨d,hd,hb,hx⟩ := h
  obtain ⟨⟨z,hz⟩,hu⟩ := hx ()
  have he : Rat.divInt z d = x := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.divInt_eq_div,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,
      Int.cast_natCast,div_eq_iff (by positivity)]
    exact hz.symm
  have hden : x.den ≤ d := by
    apply Nat.le_of_dvd hd
    rw [← he]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  refine ⟨?_,hden.trans (by exact_mod_cast hb)⟩
  have hnum : (x.num:ℝ) = (x:ℝ)*x.den := by
    have hd' := x.den_pos
    rw [Rat.cast_def x,div_mul_cancel₀ _ (by positivity)]
  have hn : |(x.num:ℝ)| ≤ (2:ℝ)^t := by
    rw [hnum,abs_mul,Nat.abs_cast]
    rw [abs_mul,Nat.abs_cast] at hu
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hden) (abs_nonneg _)).trans hu
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
  exact_mod_cast hn

def digits (n : ℕ) := n.log2 + 1
def size (x : ℚ) := 1 + digits x.num.natAbs + digits x.den

theorem digit_bound (h : n ≤ 2^t) : digits n ≤ t+1 := by
  by_cases e : n = 0
  · simp [e,digits]
  have hh := (Nat.log2_lt (k := t+1) e).mpr (h.trans_lt
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _)))
  unfold digits
  omega

theorem Small.size (h : Small t x) : BitLP.size x ≤ 2*t+3 := by
  have hn := digit_bound h.reduced.1
  have hd := digit_bound h.reduced.2
  unfold BitLP.size
  omega

end RegularCapacity.BitLP
end

/-!
# Bit bounds for the rational Gaussian input table
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Width
variable {ι κ α β : Type} {j k m n q t u l : ℕ} {x y : ℚ}
open NormalGrid

def location (q : ℕ) := (2*NormalGrid.size q+1+NormalGrid.size q+1)+gran q
def powered (q : ℕ) := degree q * (2*location q + 2 + degree q + 1)
def normalized (q : ℕ) := 4 + (256+2*q) + 1
def denominator (q : ℕ) := normalized q + 2*NormalGrid.size q*(powered q+1)
def table (q : ℕ) := 1 + powered q + denominator q

theorem edge_bound (hj : j ≤ 2*NormalGrid.size q+1) : Small (location q) (edge q j) :=
  (((num j).mono hj).sub (num _)).div (num _)

theorem representative_bound (q : ℕ) (j : Bin q) : Small (location q) (representative q j) := by
  have hh : j.val < 2*NormalGrid.size q := j.isLt
  unfold representative
  split <;> apply edge_bound <;> omega

theorem value_bound (q : ℕ) (i : Symbol q) : Small (location q) (value q i) := by
  cases i with
  | none => exact zero _
  | some j => exact representative_bound q j

theorem power_bound (q : ℕ) (j : Bin q) : Small (powered q) (power q j) := by
  have hs := (((representative_bound q j).pow 2).div two).div (num (degree q))
  have he := (one 0).sub hs
  rw [zero_add] at he
  exact he.pow _

theorem total_bound (q : ℕ) :
    Small (2*NormalGrid.size q*(powered q+1)) (total q) := by
  have hh := sum (power_bound q)
  rw [show Fintype.card (Bin q) = _ from Fintype.card_fin _] at hh
  exact hh

theorem normalizer (q : ℕ) : Small (normalized q) (factor q) := by
  have h₂ : Small 256 256 := by simpa using num 256
  have h₄ : Small 4 4 := by simpa using num 4
  exact ((one 0).add (h₄.mul ((one 0).div (h₂.mul ((num q).pow 2))))).mono
    (by unfold normalized;omega)

theorem probability (q : ℕ) (i : Symbol q) : Small (table q) (prob q i) := by
  cases i with
  | none =>
    exact ((one 0).sub ((one 0).div (normalizer q))).mono
      (by unfold table denominator;omega)
  | some j =>
    exact ((power_bound q j).div ((normalizer q).mul (total_bound q))).mono
      (by unfold table denominator;omega)

end RegularCapacity.BitLP
end

/-!
# Widths for grid values, time nodes and innovation coefficients
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Width
variable {ι κ α β : Type} {j k m n q t u l : ℕ} {x y : ℚ}

open RegularCapacity.Lattice

theorem point_bound (q k u : ℕ) (i : Index k q) :
    Small (k*q+q+u+1) (point u i) :=
  (((num i.val).mono (Nat.le_of_lt_succ i.isLt)).div (num q)).sub (num u)

theorem reciprocal (q : ℕ) : Small q (step q) := by
  simpa only [Lattice.step,zero_add] using ((one 0).div (num q))

theorem root_bound (hq : 0 < q) {b : ℚ} (hb : (b:ℝ) ∈ Icc 0 1) :
    Small (q+q) (Lattice.factor q b) := by
  have hh := (Lattice.approx hq hb).1.2
  rw [Lattice.factor,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    div_le_one (by positivity)] at hh
  have he : root q b ≤ q := by exact_mod_cast hh
  exact ((num (root q b)).mono he).div (num q)

theorem time_bound {i : ℕ} (hi : i ≤ n) :
    Small (n*(m+1)+1) (RationalGame.mesh m n i) := by
  unfold RationalGame.mesh
  split
  · have he := (one 0).sub (((one 0).sub (reciprocal m)).pow i)
    rw [zero_add,zero_add] at he
    exact he.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
  exact one _

open RationalGrid

theorem length_bound (hm : 16 ≤ m) (hq : 0 < q) (i : Fin (cut hm+1)) :
    Small (q+q) (coefficients q _ (RationalGame.mesh m (cut hm+1)) i) := by
  apply root_bound hq
  have he := grid_eq hm
  rw [Rat.cast_sub,congrFun he (i.val+1),congrFun he i.val]
  exact ⟨sub_nonneg.mpr (strict hm _ i.isLt).le,
    (sub_le_self _ ((times hm).range i.isLt.le).1).trans ((times hm).range i.isLt).2⟩

end RegularCapacity.BitLP
end
