import RegularCapacity.RowLP.Forward
import RegularCapacity.RationalGame.Mesh

/-!
# Rational state grids and a measurable rounding map
-/
set_option autoImplicit false
section
namespace RegularCapacity.Lattice

open MeasureTheory Filter Topology Set
open FlowLP Mesh GridGame
open scoped Real
variable {q k u n m : ℕ} {t : ℕ → ℝ} {x : ℝ}

abbrev Index (k q : ℕ) := Fin (k*q+1)

def point (u : ℕ) (j : Index k q) := (j.val:ℚ)/q-u

def zeroAt (q : ℕ) (h : u ≤ k) : Index k q := ⟨u*q,Nat.lt_succ_of_le (Nat.mul_le_mul_right q h)⟩

def cap (k q j : ℕ) : Index k q := ⟨min j (k*q),Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def encode (k q u : ℕ) (x : ℝ) := cap k q ⌊(x+u)*q⌋₊

theorem measurable (k q u : ℕ) : Measurable (encode k q u) :=
  (measurable_of_countable (cap k q)).comp
    (Monotone.measurable (f := fun x : ℝ => ⌊(x+u)*q⌋₊)
      (fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))))

theorem origin (q : ℕ) (h : u ≤ k) : encode k q u 0 = zeroAt q h := by
  ext
  simp [encode,cap,zeroAt,← Nat.cast_mul,Nat.mul_le_mul_right q h]

theorem cast (u : ℕ) (j : Index k q) :
    (point u j:ℝ) = (j.val:ℝ)/q-u := by simp [point]

theorem scale (hq : 0 < q) (hu : u ≤ k) : (point u (zeroAt q hu):ℝ) = 0 := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  simp [cast,zeroAt,hp]

theorem range (hq : 0 < q) (u : ℕ) (j : Index k q) :
    (point u j:ℝ) ∈ Icc (-(u:ℝ)) (k-u) := by
  have hp : (0:ℝ) < q := by positivity
  have hu : (j.val:ℝ)/q ≤ k := (div_le_iff₀ hp).mpr
    (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
  rw [cast]
  exact ⟨by linarith only [show 0 ≤ (j.val:ℝ)/q by positivity],by gcongr⟩

theorem no_cap (hx : x ≤ (k:ℝ)-u) (q : ℕ) :
    (encode k q u x).val = ⌊(x+u)*q⌋₊ := by
  apply min_eq_left
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem near (hq : 0 < q) (hx : x ∈ Icc (-(u:ℝ)) (k-u)) :
    |(point u (encode k q u x):ℝ)-x| ≤ 1/(q:ℝ) := by
  have hp : (0:ℝ) < q := by positivity
  have ha : 0 ≤ x+u := by linarith only [hx.1]
  rw [cast,no_cap hx.2,abs_le]
  have h₁ := Nat.floor_le (mul_nonneg ha hp.le)
  have h₂ := Nat.lt_floor_add_one ((x+u)*q)
  generalize ⌊(x+u)*q⌋₊ = j at *
  constructor <;> field_simp <;> linarith only [h₁,h₂]

theorem net (hq : 0 < q) (h : u ≤ k) :
    Net (fun j => (point u j:ℝ)) (zeroAt q h) (encode k q u)
      (1/(q:ℝ)) (Icc (-(u:ℝ)) (k-u)) :=
  ⟨measurable _ _ _,origin q h,scale hq h,range hq u,fun _ => near hq⟩

theorem rows (hq : 0 < q) (m : ℕ) :
    Net (fun j => (point 0 j:ℝ)) (zeroAt q (Nat.zero_le m)) (encode m q 0)
      (1/(q:ℝ)) (Icc 0 (m:ℝ)) := by simpa using net hq (Nat.zero_le m)

theorem columns (hq : 0 < q) :
    Signed (fun j => (point 1 j:ℝ)) (zeroAt q (show 1 ≤ 2 by decide)) (encode 2 q 1)
      (1/(q:ℝ)) := by
  refine ⟨by simpa [show (2:ℝ)-1 = 1 by norm_num] using net hq (show 1 ≤ 2 by decide),?_⟩
  intro x hx
  rw [cast,no_cap (by rcases hx with rfl|rfl <;> norm_num : x ≤ (2:ℕ)-(↑(1:ℕ):ℝ))]
  have hp : (q:ℝ) ≠ 0 := by positivity
  rcases hx with rfl|rfl
  · rw [Nat.cast_one,one_add_one_eq_two,show (2:ℝ)*q = ↑(2*q) by push_cast;rfl,
      Nat.floor_natCast]
    push_cast
    field_simp;ring
  · simp

end RegularCapacity.Lattice
end

/-!
# Computing the scaled square roots by integer arithmetic
-/
set_option autoImplicit false
section
namespace RegularCapacity.Lattice

open MeasureTheory Filter Topology Set
open FlowLP Mesh GridGame
open scoped Real
variable {q k u n m : ℕ} {t : ℕ → ℝ} {x : ℝ}
open GridObservation

def root (q : ℕ) (b : ℚ) := Nat.sqrt ⌊(q:ℚ)^2*b⌋₊
def factor (q : ℕ) (b : ℚ) := (root q b:ℚ)/q

theorem root_bounds (q : ℕ) {b : ℚ} (hb : (0:ℝ) ≤ b) :
    (root q b:ℝ) ≤ q * √(b:ℝ) ∧ q * √(b:ℝ) < (root q b:ℝ)+1 := by
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hd : 0 ≤ (q:ℚ)^2*b := by positivity
  have hlo : ((root q b:ℚ))^2 ≤ (q:ℚ)^2*b :=
    le_trans (by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr (Nat.sqrt_le' _)) (Nat.floor_le hd)
  have hhi : (q:ℚ)^2*b < ((root q b:ℚ)+1)^2 := by
    have hx : (q:ℚ)^2*b < (↑((root q b).succ^2):ℚ) :=
      (Nat.floor_lt hd).mp (Nat.lt_succ_sqrt' _)
    push_cast at hx
    exact hx
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt hb]
    exact_mod_cast hlo
  rw [← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt hb]
  exact_mod_cast hhi

theorem approx (hq : 0 < q) {b : ℚ} (hb : (b:ℝ) ∈ Icc 0 1) :
    (factor q b:ℝ) ∈ Icc 0 1 ∧ |√(b:ℝ) - (factor q b:ℝ)| ≤ 1/(q:ℝ) := by
  have hp : (0:ℝ) < q := by positivity
  rw [factor,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  obtain ⟨hl,hr⟩ := root_bounds q hb.1
  have h : (root q b:ℝ)/q ≤ √(b:ℝ) := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  refine ⟨⟨by positivity,h.trans (Real.sqrt_le_one.mpr hb.2)⟩,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h),sub_le_iff_le_add,← add_div,le_div_iff₀ hp,
    mul_comm,add_comm]
  exact hr.le

def coefficients (q n : ℕ) (s : ℕ → ℚ) (l : Fin n) := factor q (s (l.val+1) - s l.val)

theorem coeff (hq : 0 < q) (s : ℕ → ℚ) (ht : Times n t)
    (hs : Strict n t) (he : ∀ i, (s i:ℝ) = t i) :
    RowLP.Coeff t (fun i => (coefficients q n s i:ℝ)) (1/(q:ℝ)) := by
  have hv (i : Fin n) : ((s (i.val+1) - s i.val:ℚ):ℝ) ∈ Icc 0 1 := by
    rw [Rat.cast_sub,he,he]
    exact ⟨sub_nonneg.mpr (hs i.val i.isLt).le,
      (sub_le_self _ (ht.range i.isLt.le).1).trans (ht.range i.isLt).2⟩
  refine ⟨fun i => (approx hq (hv i)).1,fun i => ?_⟩
  have h := (approx hq (hv i)).2
  rw [Rat.cast_sub,he,he] at h
  exact h

theorem mesh_coeff (hm : 16 ≤ m) (hq : 0 < q) :
    RowLP.Coeff (RationalGrid.nodes m (RationalGrid.cut hm))
      (fun i => (coefficients q (RationalGrid.cut hm+1)
        (RationalGame.mesh m (RationalGrid.cut hm+1)) i:ℝ)) (1/(q:ℝ)) := by
  exact coeff hq _ (RationalGrid.times hm) (RationalGrid.strict hm)
    (fun i => by rw [← RationalGame.size_eq hm,RationalGame.nodes hm])

end RegularCapacity.Lattice
end
