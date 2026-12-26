import RegularCapacity.Repair.Robust

/-!
# A bounded number of vertex steps in place of a general LP solver
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}
variable {α δ : ℝ}

def objective (A : Extension.Mat p q) (v : Vec q) (d θ : ℝ) (z : Vec q) :=
  energy (short A d (mix θ v z))

def next (A : Extension.Mat p q) (v : Vec q) (d θ α δ : ℝ) (z : Vec q) :=
  if objective A v d θ z < δ^2 then z else mix α z (vertex A d (mix θ v z))

def iterate (A : Extension.Mat p q) (v : Vec q) (d θ α δ : ℝ) : ℕ → Vec q
  | 0 => v
  | n+1 => next A v d θ α δ (iterate A v d θ α δ n)

def output (A : Extension.Mat p q) (v : Vec q) (d θ α δ : ℝ) (n : ℕ) :=
  mix θ v (iterate A v d θ α δ n)

theorem mix_self (v : Vec q) (θ : ℝ) : mix θ v v = v := by
  rw [mix,← add_smul,sub_add_cancel,one_smul]

structure Step (A : Extension.Mat p q) (v : Vec q) (d θ α δ K : ℝ) : Prop where
  room : Room A v d θ 0
  center : InBox v
  nonneg : 0 ≤ θ
  upper : θ ≤ 1
  op_nonneg : 0 ≤ K
  op : Bound A K
  step_nonneg : 0 ≤ α
  step_le : α ≤ 1
  size : α*K*(4*q) ≤ δ^2

theorem Room.weaken (h : Room A v d θ t) (ht : 0 ≤ t) : Room A v d θ 0 := by
  intro u hu
  obtain ⟨z,hz,he⟩ := h _ hu
  exact ⟨z,hz,(mul_le_mul_of_nonneg_right ht (length_nonneg _)).trans he⟩

theorem Step.box (h : Step A v d θ α δ K) (n : ℕ) :
    InBox (iterate A v d θ α δ n) := by
  induction n with
  | zero => exact h.center
  | succ n ih =>
    rw [iterate,next]
    split
    · exact ih
    exact ih.mix_mem (box_sign _) h.step_nonneg h.step_le

theorem Step.fall (h : Step A v d θ α δ K) (hz : InBox z)
    (he : δ^2 ≤ objective A v d θ z) :
    objective A v d θ (next A v d θ α δ z) + α*δ^2 ≤ objective A v d θ z := by
  rw [next,ite_eq_right (not_lt.mpr he),objective,mix_switch]
  exact h.room.decrease le_rfl h.center h.nonneg h.upper h.op_nonneg h.op h.step_nonneg
    h.size (h.center.mix_mem hz h.nonneg h.upper) he

theorem Step.progress (h : Step A v d θ α δ K) (n : ℕ) :
    objective A v d θ (iterate A v d θ α δ n) < δ^2 ∨
      objective A v d θ (iterate A v d θ α δ n) + n*(α*δ^2) ≤ energy (short A d v) := by
  induction n with
  | zero => right;simp [objective,iterate,mix_self]
  | succ n ih =>
    rw [iterate]
    rcases ih with ih|ih
    · left;rw [next,ite_eq_left ih];exact ih
    rcases lt_or_ge (objective A v d θ (iterate A v d θ α δ n)) (δ^2) with hl|hl
    · left;rw [next,ite_eq_left hl];exact hl
    right
    push_cast
    linarith only [ih,h.fall (h.box n) hl]

end RegularCapacity.Repair
end

/-!
# Every constraint is satisfied after a quadratic number of steps
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}
variable {α δ : ℝ}

theorem short_floor (hδ : 0 < δ) (h : energy (short A d x) < δ^2) :
    ∀ i, d-δ ≤ (A *ᵥ x) i := by
  intro i
  have ht := (coord_bound (short A d x) i).trans_lt (Real.sqrt_lt' hδ |>.mpr h)
  have he : d - (A *ᵥ x) i ≤ short A d x i := le_max_left _ _
  linarith only [he,le_abs_self (short A d x i),ht]

theorem Step.finish (h : Step A v d θ α δ K) (hδ : 0 < δ) {n : ℕ}
    (hn : energy (short A d v) < n*(α*δ^2)) :
    let x := Repair.output A v d θ α δ n
    InBox x ∧ gap x v ≤ 2*θ*√(q:ℝ) ∧ ∀ i, d-δ ≤ (A *ᵥ x) i := by
  refine ⟨h.center.mix_mem (h.box n) h.nonneg h.upper,mix_gap h.center (h.box n) h.nonneg,
    short_floor hδ ?_⟩
  rcases h.progress n with hh|hh
  · exact hh
  exact False.elim ((not_le.mpr hn) ((le_add_of_nonneg_left (energy_nonneg _)).trans hh))

theorem short_le (hA : Bound A K) (hk : 0 ≤ K) (hv : InBox v) (d : ℝ) :
    energy (short A d v) ≤ 2*(p:ℝ)*d^2 + 2*K*q := by
  have hv' := pow_le_pow_left₀ (length_nonneg v) hv.length_le 2
  rw [length_sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hv'
  have ht : energy (short A d v) ≤ ∑ i, (2*d^2 + 2*(A *ᵥ v) i ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    simp only [short,Empirical.deficit]
    rcases le_total (d-(A *ᵥ v) i) 0 with h|h
    · rw [max_eq_right h];norm_num;positivity
    rw [max_eq_left h];nlinarith [sq_nonneg (d + (A *ᵥ v) i)]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at ht
  have hm := (hA v).trans (mul_le_mul_of_nonneg_left hv' hk)
  unfold energy at hm
  linarith only [ht,hm]

end RegularCapacity.Repair
end

/-!
# A dimension-uniform choice of the iteration parameters
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}
variable {α δ : ℝ}

def solve (C J : ℕ) (d θ δ : ℝ) (A : Extension.Mat p q) (v : Vec q) :=
  Repair.output A v d θ (1/(C*(q:ℝ))) δ (J*q^2)

theorem solve_parameters (K B d : ℝ) (hδ : 0 < δ) :
    ∃ C J : ℕ, 0 < C ∧ 4*K ≤ C*δ^2 ∧
      2*B*d^2 + 2*K < J*δ^2/(C:ℝ) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max 0 (4*K/δ^2))
  obtain ⟨hC₁,hC₂⟩ := max_lt_iff.mp hC
  obtain ⟨J,hJ⟩ := exists_nat_gt ((2*B*d^2 + 2*K)*C/δ^2)
  exact ⟨C,J,by exact_mod_cast hC₁,((div_lt_iff₀ (by positivity)).mp hC₂).le,
    (lt_div_iff₀ hC₁).mpr ((div_lt_iff₀ (by positivity)).mp hJ)⟩

theorem solve_spec {C J : ℕ} {B₀ : ℝ} (hc : 0 < C) (hc' : 4*K ≤ C*δ^2)
    (hj : 2*B₀*d^2 + 2*K < J*δ^2/(C:ℝ)) (hk : 0 ≤ K) (hδ : 0 < δ)
    (hp : (p:ℝ) ≤ B₀*q) (hq : 0 < q) (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (hA : Bound A K) (hv : InBox v) (h : Room A v d θ 0) :
    let x := solve C J d θ δ A v
    InBox x ∧ gap x v ≤ 2*θ*√(q:ℝ) ∧ ∀ i, d-δ ≤ (A *ᵥ x) i := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hs : Step A v d θ (1/(C*(q:ℝ))) δ K := by
    refine ⟨h,hv,ht,hu,hk,hA,by positivity,?_,?_⟩
    · exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc) (by exact_mod_cast hq)) |>.trans
          (by norm_num)
    field_simp
    linarith only [hc']
  apply hs.finish hδ
  refine (short_le hA hk hv d).trans_lt ?_
  push_cast
  calc
    _ ≤ (2*B₀*d^2 + 2*K)*q := by linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg d)]
    _ < J*δ^2/(C:ℝ)*q := mul_lt_mul_of_pos_right hj hq'
    _ = _ := by field_simp

end RegularCapacity.Repair
end

/-!
# Integer denominators throughout the descent
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}
variable {α δ : ℝ}

def Grid (D : ℕ) (x : Vec q) : Prop := ∀ i, ∃ m : ℤ, x i * (D:ℝ) = m

theorem grid_sign (D : ℕ) (x : Vec q) : Grid D (Readout.sign x) := by
  intro i
  unfold Readout.sign
  split
  · exact ⟨D,by simp⟩
  exact ⟨-(D:ℤ),by simp⟩

variable {D H U : ℕ}

theorem Grid.multiple (h : Grid D x) (H : ℕ) : Grid (D*H) x := by
  intro i
  obtain ⟨m,hm⟩ := h i
  exact ⟨m*H,by rw [Nat.cast_mul,← mul_assoc,hm];push_cast;rfl⟩

theorem Grid.mix_mem (hx : Grid D x) (hy : Grid D y) (ht : 0 < H) (U : ℕ) :
    Grid (D*H) (mix ((U:ℝ)/H) x y) := by
  intro i
  obtain ⟨m,hm⟩ := hx i
  obtain ⟨n,hn⟩ := hy i
  refine ⟨((H:ℤ)-U)*m+U*n,?_⟩
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  rw [← hm,← hn]
  field_simp

theorem Grid.bounded (hx : Grid D x) (hs : InBox x) (j : Fin q) :
    ∃ m : ℤ, |m| ≤ D ∧ x j * (D:ℝ) = m := by
  obtain ⟨m,hm⟩ := hx j
  refine ⟨m,?_,hm⟩
  have h : |(m:ℝ)| ≤ D := by
    rw [← hm,abs_mul,Nat.abs_cast]
    exact mul_le_of_le_one_left (by positivity) (hs _)
  exact_mod_cast h

theorem Grid.iteration (h : Grid D v) (A : Extension.Mat p q) (θ d δ : ℝ)
    (ht : 0 < H) (n : ℕ) :
    Grid (D*H^n) (iterate A v d θ (1/H) δ n) := by
  induction n with
  | zero => simpa [iterate] using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,iterate,next]
    split
    · exact ih.multiple _
    simpa only [Nat.cast_one] using! ih.mix_mem (grid_sign _ _) ht 1

theorem Grid.solution (h : Grid D v) (A : Extension.Mat p q) (d δ : ℝ)
    (ht : 0 < H) (U C J : ℕ) (hc : 0 < C) (hq : 0 < q) :
    Grid (D*(C*q)^(J*q^2)*H) (solve C J d ((U:ℝ)/H) δ A v) := by
  have hi := h.iteration A ((U:ℝ)/H) d δ (Nat.mul_pos hc hq) (J*q^2)
  rw [Nat.cast_mul] at hi
  exact (h.multiple _).mix_mem hi ht U

end RegularCapacity.Repair
end
