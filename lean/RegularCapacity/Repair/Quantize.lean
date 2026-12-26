import RegularCapacity.Repair.Iteration

/-!
# Uniform deterministic entry and matrix errors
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

variable {D : ℕ}
def roundDown (D : ℕ) (r : ℝ) := (⌊r*D⌋:ℝ)/(D:ℝ)
def rounded (D : ℕ) (A : Extension.Mat p q) : Extension.Mat p q := of fun i j => roundDown D (A i j)
def mesh (D : ℕ) (v : Vec q) : Vec q := fun i => roundDown D (v i)

theorem mesh_grid (hd : 0 < D) (v : Vec q) : Grid D (mesh D v) := by
  intro i
  exact ⟨⌊v i*D⌋,div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)⟩

theorem mesh_row (hd : 0 < D) (A : Extension.Mat p q) (i : Fin p) :
    Grid D (rounded D A i) := mesh_grid hd (A i)

theorem round_error (hd : 0 < D) (r : ℝ) : |roundDown D r - r| ≤ 1/(D:ℝ) := by
  rw [roundDown,show (⌊r*D⌋:ℝ)/(D:ℝ) - r = (⌊r*D⌋-r*D)/(D:ℝ) by field_simp,
    abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one (r*D)],by linarith [Int.floor_le (r*D)]⟩) (by positivity)

theorem mesh_box (hd : 0 < D) (hv : InBox v) : InBox (mesh D v) := by
  intro j
  rw [mesh,roundDown,abs_le]
  have hd' : 0 < (D:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp (hv j)
  constructor
  · rw [le_div_iff₀ hd',neg_one_mul]
    have h : (-(D:ℤ)) ≤ ⌊v j*D⌋ := Int.le_floor.mpr (by
      push_cast;linarith only [mul_le_mul_of_nonneg_right hl hd'.le])
    exact_mod_cast h
  rw [div_le_iff₀ hd',one_mul]
  exact (Int.floor_le _).trans (mul_le_of_le_one_left hd'.le hu)

theorem length_error {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, |x j| ≤ r) :
    length x ≤ √(q:ℝ)*r := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin q, r^2 := Finset.sum_le_sum fun j _ => sq_le_sq.mpr
      ((h j).trans (le_abs_self _))
    _ = _ := by simp

theorem mesh_diff (hd : 0 < D) (v : Vec q) : gap (mesh D v) v ≤ √(q:ℝ)*(1/D) :=
  length_error (by positivity) fun j => round_error hd (v j)

end RegularCapacity.Repair
end

/-!
# Perturbation estimates for rounded entries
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

variable {D : ℕ}

theorem frob_error (hd : 0 < D) (A : Extension.Mat p q) :
    normF (rounded D A - A) ≤ √(p:ℝ) * √(q:ℝ) * (1/D) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [frobSq]
  calc
    _ ≤ ∑ _ : Fin q, (√(p:ℝ)*(1/D))^2 := by
      apply Finset.sum_le_sum
      intro j _
      have he : length ((rounded D A - A)ᵀ j) ≤ √(p:ℝ)*(1/D) :=
        length_error (by positivity) fun i => round_error hd (A i j)
      rw [← length_sq]
      exact pow_le_pow_left₀ (length_nonneg _) he _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_pow _ _ 2,mul_pow _ _ 2,mul_pow _ _ 2,Real.sq_sqrt (Nat.cast_nonneg q)]
      ring

theorem perturb_bound (hA : Bound A K) (hk : 0 ≤ K) (h : normF (B-A) ≤ 1) :
    Bound B ((√K+1)^2) := by
  intro v
  have hi : length (B *ᵥ v) ≤ (√K+1)*length v := by
    rw [show B *ᵥ v = A *ᵥ v + (B-A) *ᵥ v by rw [sub_mulVec];abel,add_mul,one_mul]
    exact (energy_triangle _ _).trans (add_le_add (bounded hA hk _)
      ((Obstruction.action _ _).trans (mul_le_of_le_one_left (length_nonneg _) h)))
  have hs := pow_le_pow_left₀ (length_nonneg _) hi 2
  rw [length_sq,mul_pow,length_sq] at hs
  exact hs

theorem margin_perturb (h : normF (B-A)*√(q:ℝ) ≤ ξ) (hx : InBox x)
    (hb : ∀ i, d ≤ (B *ᵥ x) i) : ∀ i, d-ξ ≤ (A *ᵥ x) i := by
  intro i
  have hu := ((Obstruction.action (B-A) x).trans
    (mul_le_mul_of_nonneg_left hx.length_le (Real.sqrt_nonneg _))).trans h
  have he := (coord_bound _ i).trans hu
  rw [sub_mulVec,Pi.sub_apply] at he
  linarith only [hb i,abs_le.mp he |>.2]

end RegularCapacity.Repair
end

/-!
# A finite correction theorem with precision and iteration budgets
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

variable {D C J : ℕ} {B₀ : ℝ}

def correctionPoint (C J D : ℕ) (d θ δ : ℝ) (A : Extension.Mat p q) (v : Vec q) :=
  solve C J d θ δ (rounded D A) (mesh D v)

structure Plan (B₀ K d δ : ℝ) (C J : ℕ) : Prop where
  pos : 0 < C
  step : 4*(√K+1)^2 ≤ C*δ^2
  steps : 2*B₀*d^2 + 2*(√K+1)^2 < J*δ^2/(C:ℝ)

theorem plan (B₀ K d : ℝ) (hδ : 0 < δ) :
    ∃ C J, Plan B₀ K d δ C J := by
  obtain ⟨C,J,hc,ht,hj⟩ := solve_parameters ((√K+1)^2) B₀ d hδ
  exact ⟨C,J,hc,ht,hj⟩

structure Accuracy (p q D : ℕ) (K γ δ : ℝ) : Prop where
  positive : 0 < D
  norm : √(p:ℝ)*√(q:ℝ)*(1/D) ≤ 1
  margin : √(p:ℝ)*√(q:ℝ)*(1/D)*√(q:ℝ) ≤ δ
  budget : √(p:ℝ)*√(q:ℝ)*(1/D) + √K*(1/D) ≤ γ

theorem Accuracy.transfer (h : Accuracy p q D K γ δ) (hk : 0 ≤ K) (hA : Bound A K)
    (ht : 0 ≤ θ) (hu : θ ≤ 1) (hv : InBox v) (hr : Room A v d θ (γ*√(q:ℝ))) :
    Room (rounded D A) (mesh D v) d θ 0 := by
  apply (hr.rounded hA hk (mesh_box h.positive hv) ht hu (rounded D A) d).weaken
  rw [sub_nonneg,sub_self,abs_zero,zero_mul,add_zero]
  refine (add_le_add (mul_le_mul_of_nonneg_right (frob_error h.positive A) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (mesh_diff h.positive v) (Real.sqrt_nonneg _))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.budget (Real.sqrt_nonneg (q:ℝ))]

theorem Plan.spec (hc : Plan B₀ K d δ C J) (hb : Budget κ c b d θ γ)
    (ha : Accuracy p q D K γ δ) (hδ : 0 < δ) (hk : 0 ≤ K) (hA : Bound A K)
    (hp : (p:ℝ) ≤ B₀*q) (hq : 0 < q) (hs : SmallBall A κ c) (hv : InBox v)
    (he : length (Empirical.deficit b (A *ᵥ v)) ≤ γ*√(q:ℝ)) :
    let x := correctionPoint C J D d θ δ A v
    InBox x ∧ gap x v ≤ (2*θ + 1/D)*√(q:ℝ) ∧ ∀ i, d-δ-δ ≤ (A *ᵥ x) i := by
  have hr := ha.transfer hk hA hb.nonneg hb.upper hv (hb.room hs he)
  have hf := frob_error ha.positive A
  have ho := perturb_bound hA hk (hf.trans ha.norm)
  obtain ⟨hx,hg,hm⟩ := solve_spec hc.pos hc.step hc.steps (sq_nonneg _) hδ hp hq
    hb.nonneg hb.upper ho (mesh_box ha.positive hv) hr
  refine ⟨hx,(triangle _ (mesh D v) _).trans ?_,?_⟩
  · exact (add_le_add hg (mesh_diff ha.positive v)).trans_eq (by ring)
  exact margin_perturb ((mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)).trans ha.margin) hx hm

end RegularCapacity.Repair
end

/-!
# Cubic or finer denominators suffice for the correction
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

theorem Plan.grid {C J D H : ℕ} {B₀ : ℝ} (hc : Plan B₀ K d δ C J)
    (hd : 0 < D) (hh : 0 < H) (hq : 0 < q) (A : Extension.Mat p q) (v : Vec q) :
    Grid (D*(C*q)^(J*q^2)*H) (correctionPoint C J D d (1/H) δ A v) := by
  simpa only [Nat.cast_one] using!
    (mesh_grid hd v).solution (rounded D A) d δ hh 1 C J hc.pos hq

theorem fine {B₀ : ℝ} {D : ℕ} (hq : 1 ≤ (q:ℝ)) (hD : (q:ℝ)^3 ≤ D)
    (hp : (p:ℝ) ≤ B₀*q) (hk : √B₀+√K ≤ γ*q)
    (hs : √B₀ ≤ (q:ℝ)) (hm : √B₀ ≤ δ*q) : Accuracy p q D K γ δ := by
  have hq' : 0 < (q:ℝ) := by linarith
  have hd' : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD
  have hd₂ : (q:ℝ)^2 ≤ D := (pow_le_pow_right₀ hq (by decide : 2 ≤ 3)).trans hD
  have hb : 0 ≤ B₀ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg p).trans hp) hq'
  have hu : √(p:ℝ)*√(q:ℝ) ≤ √B₀*q := by
    have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg (q:ℝ))
    rw [Real.sqrt_mul hb,mul_assoc,Real.mul_self_sqrt hq'.le] at hh
    exact hh
  have ht := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (show 0 < (q:ℝ)^3 by positivity) hD) (show 0 ≤ √(p:ℝ)*√(q:ℝ) by positivity)
  have hc : √(p:ℝ)*√(q:ℝ)*(1/D) ≤ √B₀/(q:ℝ)^2 := by
    apply (ht.trans (mul_le_mul_of_nonneg_right hu (by positivity))).trans_eq
    field_simp
  have he : √(p:ℝ)*√(q:ℝ)*(1/D) ≤ √B₀/q := hc.trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hq' (by nlinarith))
  refine ⟨by exact_mod_cast hd',he.trans ((div_le_one hq').mpr hs),?_,?_⟩
  · have hx : √(q:ℝ) ≤ q := Real.sqrt_le_iff.mpr ⟨hq'.le,by nlinarith⟩
    refine (mul_le_mul hc hx (Real.sqrt_nonneg _) (by positivity)).trans ?_
    field_simp
    simpa only [mul_comm] using hm
  · have hx : √K*(1/D) ≤ √K/q := by
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hq'
        ((show (q:ℝ) ≤ q^2 by nlinarith).trans hd₂)
    refine (add_le_add he hx).trans ?_
    rw [← add_div];exact (div_le_iff₀ hq').mpr hk

end RegularCapacity.Repair
end

/-!
# Uniformity in the aspect ratio and an explicit denominator bound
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

theorem fine_eventually (B₀ K : ℝ) (hg : 0 < γ) (hd : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ p D : ℕ, (p:ℝ) ≤ B₀*q → q^3 ≤ D → Accuracy p q D K γ δ := by
  have ht : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((√B₀+√K)/γ)),
    ht.eventually (eventually_ge_atTop (√B₀)),ht.eventually (eventually_ge_atTop (√B₀/δ))]
    with q hq hk hs hm
  intro p D hp hD
  exact fine hq (by exact_mod_cast hD) hp ((div_le_iff₀' hg).mp hk) hs ((div_le_iff₀' hd).mp hm)

theorem grid_exponent (q C J H : ℕ) :
    q^3*(C*q)^(J*q^2)*H ≤ 2^(q*3 + (C+q)*(J*q^2) + H) := by
  have h (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self).le
  rw [pow_add,pow_add,pow_mul 2 q,pow_mul 2 (C+q)]
  apply Nat.mul_le_mul _ (h H)
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (h q) _)
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul (h C) (h q)).trans_eq (pow_add _ _ _).symm) _

theorem near_sign_energy (h : ∀ j, |v j| = 1) (hg : gap x v ≤ θ*√(q:ℝ)) :
    (q:ℝ) - energy x ≤ 2*θ*q := by
  have ht := near_length v x
  rw [Extension.sign_length h,gap_comm] at ht
  have he : (1-θ)*√(q:ℝ) ≤ length x := by linarith
  have hh := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (q:ℝ))
  rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hh
  have hs := sq_nonneg (length x - √(q:ℝ))
  rw [sub_sq,length_sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  linarith

end RegularCapacity.Repair
end
