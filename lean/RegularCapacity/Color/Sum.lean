import RegularCapacity.Color.Level

/-!
# Summing all stage losses by a telescoping bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Color

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair
open scoped Real
variable {p q : ℕ} {A : Extension.Mat p q} {x y z v u : Vec q}
  {P : Vec q → Vec q} {S T : Finset (Fin q)} {R : Finset (Fin p)}
variable {h K k β η D M t : ℝ}
variable {w : Vec p}
variable {E : ℝ} {n : ℕ}
variable {B C : ℝ} {d j : ℕ}

def tail (j d : ℕ) : ℝ :=
  if j ≤ d then (((d:ℝ)-j)*(d+1) + (2*d+4))/2^d
  else (2*(j:ℝ)+4)/2^j

theorem tail_pos (j d : ℕ) : 0 ≤ tail j d := by
  unfold tail
  split
  next h =>
    have he : 0 ≤ (d:ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr h)
    positivity
  positivity

theorem tail_zero (d : ℕ) : tail 0 d ≤ ((d:ℝ)+2)^2/2^d := by
  rw [tail,ite_eq_left (Nat.zero_le d)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem tail_step (j d : ℕ) :
    height j/(2:ℝ)^max j d + tail (j+1) d ≤ tail j d := by
  rcases lt_or_ge j d with h|h
  · rw [height,tail,tail,ite_eq_left (show j+1 ≤ d by omega),ite_eq_left h.le,
      max_eq_right h.le,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith [Nat.cast_le (α := ℝ) |>.mpr h.le]
  have hh : tail j d = (2*(j:ℝ)+4)/2^j := by
    rcases h.eq_or_lt with rfl|hh
    · simp [tail]
    simp [tail,not_le.mpr hh]
  rw [hh,height,tail,ite_eq_right (show ¬j+1 ≤ d by omega),max_eq_left h,pow_succ,Nat.cast_succ]
  apply le_of_eq
  field_simp
  ring

def loss (B C : ℝ) (d : ℕ) := (limit B+1)*C*(((d:ℝ)+2)^2/2^d)

theorem total_loss (hB : 1 ≤ B) (hC : 0 < C) (d m : ℕ) :
    (∑ j ∈ Finset.range m, budget B C j d) ≤ loss B C d := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : (∑ j ∈ Finset.range m, height j/(2:ℝ)^max j d) + tail m d ≤ tail 0 d := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith only [tail_step m d,ih]
  rw [loss]
  simp only [budget,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold limit;positivity)
  exact ((le_add_of_nonneg_right (tail_pos m d)).trans ht).trans (tail_zero d)

end RegularCapacity.Color
end

/-!
# All stages, with the initial vector fixed in each projection
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Color

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair
open scoped Real
variable {p q : ℕ} {A : Extension.Mat p q} {x y z v u : Vec q}
  {P : Vec q → Vec q} {S T : Finset (Fin q)} {R : Finset (Fin p)}
variable {h K k β η D M t : ℝ}
variable {w : Vec p}
variable {E : ℝ} {n : ℕ}
variable {B C : ℝ} {d j : ℕ}

def walk (A : Extension.Mat p q) (u : Vec q) (B C : ℝ) (d : ℕ) : ℕ → Vec q
  | 0 => u
  | j+1 => if 32 ≤ width q j then stage A u B C d j (walk A u B C d j)
    else walk A u B C d j

structure Path (A : Extension.Mat p q) (u : Vec q) (B C : ℝ) (d j : ℕ) (x : Vec q) : Prop where
  cube : InBox x
  fixed : Agrees (active (1/q) u) x u
  orth : u ⬝ᵥ x = energy u
  count : ((active (1/q) x).card:ℝ) ≤ max 32 (width q j)
  margins : ∀ i, -(∑ l ∈ Finset.range j, budget B C l d) ≤ A i ⬝ᵥ (x-u)

theorem Data.walk (ha : Data A u B C d) (j : ℕ) : Path A u B C d j (Color.walk A u B C d j) := by
  induction j with
  | zero =>
    rw [Color.walk]
    refine ⟨ha.start,fun _ _ => rfl,(energy_dot _).symm,?_,fun _ => by simp⟩
    apply le_trans _ (le_max_right _ _)
    simpa [width] using Nat.cast_le (α := ℝ) |>.mpr
      (Finset.card_le_univ (active (1/(q:ℝ)) u))
  | succ j ih =>
    rw [Color.walk]
    split
    next hk =>
      have hs := ih.count
      rw [max_eq_right hk] at hs
      obtain ⟨hx,hf,he,hc,hm⟩ := ha.stage hk hs ih.orth ih.cube
      refine ⟨hx,fun i hi => (hf i fun hh => hi (ih.fixed.subset hh)).trans (ih.fixed i hi),
        he,hc.trans (le_max_right _ _),?_⟩
      intro i
      rw [Finset.sum_range_succ]
      specialize hm i
      rw [dotProduct_sub] at hm ⊢
      have hi := ih.margins i
      rw [dotProduct_sub] at hi
      linarith only [hi,hm]
    next hk =>
      have hs := ih.count
      rw [max_eq_left (not_le.mp hk).le] at hs
      refine ⟨ih.cube,ih.fixed,ih.orth,hs.trans (le_max_left _ _),fun i => ?_⟩
      rw [Finset.sum_range_succ]
      have hb : 0 < B := zero_lt_one.trans_le ha.bp
      have hc := ha.cp
      have hh : 0 ≤ budget B C j d := by unfold budget limit height;positivity
      linarith only [ih.margins i,hh]

theorem Data.end_walk (ha : Data A u B C d) :
    let x := Color.walk A u B C d q
    InBox x ∧ Agrees (active (1/q) u) x u ∧ energy (x-u) ≤ q - energy u ∧
      (active (1/q) x).card ≤ 32 ∧ ∀ i, -loss B C d ≤ A i ⬝ᵥ (x-u) := by
  have he : width q q ≤ 32 := by
    rw [width,div_le_iff₀ (by positivity)]
    have ht := height_le q
    unfold height at ht;linarith [Nat.cast_nonneg (α := ℝ) q]
  have hx := ha.walk q
  have hc := hx.count
  rw [max_eq_left he] at hc
  have hn := energy_sandwich hx.cube hx.orth
  exact ⟨hx.cube,hx.fixed,hn.2.2.le.trans (sub_le_sub_right hn.2.1 _),
    by exact_mod_cast hc,fun i => (neg_le_neg (total_loss ha.bp ha.cp _ _)).trans (hx.margins i)⟩

end RegularCapacity.Color
end

/-!
# Completing the remaining coordinates by signs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Color

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair
open scoped Real
variable {p q : ℕ} {A : Extension.Mat p q} {x y z v u : Vec q}
  {P : Vec q → Vec q} {S T : Finset (Fin q)} {R : Finset (Fin p)}
variable {h K k β η D M t : ℝ}
variable {w : Vec p}
variable {E : ℝ} {n : ℕ}
variable {B C : ℝ} {d j : ℕ}

def Small (A : Extension.Mat p q) (t : ℝ) : Prop := ∀ i j, |A i j| ≤ t

theorem sign_error (hx : InBox x) (i : Fin q) : |(Readout.sign x - x) i| = 1 - |x i| := by
  rw [Pi.sub_apply,Readout.sign]
  have hi := hx i
  split
  next h =>
    rw [abs_of_nonneg h] at hi ⊢
    exact abs_of_nonneg (sub_nonneg.mpr hi)
  next h =>
    rw [abs_of_neg (not_le.mp h)] at hi ⊢
    rw [abs_of_nonpos (by linarith : -1 - x i ≤ 0)]
    ring

theorem split_mask (S : Finset (Fin q)) (x : Vec q) : x = mask S x + mask Sᶜ x := by
  ext i
  by_cases hi : i ∈ S <;> simp [mask,hi]

theorem frozen_gap (hx : InBox x) (hh : 0 ≤ h) :
    length (mask (active h x)ᶜ (Readout.sign x - x)) ≤ √(q:ℝ)*h := by
  apply length_error hh
  intro j
  by_cases hj : j ∈ active h x
  · simpa [mask,hj] using hh
  simp only [mask,Finset.mem_compl,hj,not_false_eq_true,ite_true,sign_error hx]
  rw [active_iff] at hj
  linarith

theorem active_gap (hx : InBox x) (hc : (active h x).card ≤ 32) :
    length (mask (active h x) (Readout.sign x - x)) ≤ 6 := by
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  rw [mask_energy]
  calc
    _ ≤ ∑ _ ∈ active h x, (1:ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => sq_le_sq.mpr ?_
      rw [sign_error hx,abs_one]
      exact sub_le_self _ (abs_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith [show ((active h x).card:ℝ) ≤ 32 by exact_mod_cast hc]

theorem root_ratio (hq : 0 < q) :
    √(q:ℝ)*(1/q) = 1/√(q:ℝ) := by field_simp;rw [Real.sq_sqrt (Nat.cast_nonneg _)]

theorem snap_distance (hx : InBox x) (hc : (active (1/q) x).card ≤ 32) (hq : 0 < q) :
    gap (Readout.sign x) x ≤ 7 := by
  rw [gap,split_mask (active (1/q) x) (Readout.sign x - x)]
  apply (energy_triangle _ _).trans
  have hs := frozen_gap hx (by positivity : 0 ≤ 1/(q:ℝ))
  rw [root_ratio hq] at hs
  have hh : 1 ≤ √(q:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  apply (add_le_add (active_gap hx hc) hs).trans
  linarith only [one_div_le_one_div_of_le zero_lt_one hh]

end RegularCapacity.Color
end
