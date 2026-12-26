import RegularCapacity.Attainment.Seed

/-!
# Robustness of the initializer under simultaneous data and seed errors
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}

def Nearby (A B : Extension.Mat p q) (e f : Tape k p q) (δ : ℝ) :=
  Extension.Change e f A B (δ*√(q:ℝ))

theorem protected_region (hr : Extension.Region K M e A) (hk : 0 ≤ K)
    (hd : Nearby A B e f δ) (ht : δ ≤ 1) (hn : normF (B-A) ≤ 1) :
    Extension.Region ((√K+1)^2) (M+1) f B := by
  refine ⟨hr.aspect.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.sqrt_nonneg _)),perturb_bound hr.op hk hn,fun s j => ?_⟩
  have he := near_length (seed f s j) (seed e s j)
  rw [gap_comm] at he
  linarith only [he,hd.aux s j,hr.seed_bound s j,mul_le_mul_of_nonneg_right ht
    (Real.sqrt_nonneg (q:ℝ))]

theorem grow_region (hr : Extension.Region K M e A) :
    Extension.Region ((√K+1)^2) (M+1) e A := by
  have hk : K ≤ (√K+1)^2 := by
    rcases le_total 0 K with h|h
    · rw [add_sq,Real.sq_sqrt h];linarith [Real.sqrt_nonneg K]
    exact h.trans (sq_nonneg _)
  exact ⟨hr.aspect.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.sqrt_nonneg _)),hr.op.mono hk,fun s j =>
      (hr.seed_bound s j).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))⟩

theorem sign_perturb (x y : Vec q) :
    gap (Readout.sign x) (Readout.sign y) ≤ 2*(gap (Readout.sign x) x + gap x y) := by
  have h : gap (Readout.sign y) y ≤ gap y (Readout.sign x) := by
    have hs := rms_residual 1 y (Readout.sign x) (fun j => by
      unfold Readout.sign;split <;> simp)
    rw [← residual_eq] at hs
    simpa only [rms,gap,Real.sqrt_one,div_one] using hs
  have ht := triangle (Readout.sign x) y (Readout.sign y)
  rw [gap_comm y (Readout.sign y)] at ht
  linarith only [ht,h,triangle (Readout.sign x) x y,gap_comm y (Readout.sign x)]

end RegularCapacity.Precision
end

/-!
# Program constants and signed readout stability
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}

def estimate (a : ℝ) (P : Code k .col) (L : ℝ) :=
  0 ≤ L ∧ ∀ {p q} {A B : Extension.Mat p q} {e f : Tape k p q} {δ : ℝ},
    Extension.Region (level a) (Extension.radius a) e A →
    Nearby A B e f δ → δ ≤ 1 → normF (B-A) ≤ 1 →
      gap (eval f B P) (eval e A P) ≤ L*(δ*√(q:ℝ))

theorem sensitivity (a : ℝ) (P : Code k .col) : ∃ L, estimate a P L := by
  obtain ⟨J,L,ht⟩ := Extension.estimate (sq_nonneg (√(level a)+1))
    (show 1 ≤ Extension.radius a+1 by linarith [Extension.radius_one a]) P
  refine ⟨L,ht.lip_nonneg,?_⟩
  intro p q A B e f δ hr hd hu hn
  rw [gap_comm]
  exact ht.lip (grow_region hr) (protected_region hr (level_nonneg _) hd hu hn) hd

theorem sign_stability {P : Code k .col} (hL : estimate a P L) (hq : 0 < q)
    (hr : Extension.Region (level a) (Extension.radius a) e A)
    (hd : Nearby A B e f δ) (ht : δ ≤ 1) (hn : normF (B-A) ≤ 1)
    (hx : rms q (residual (eval e A P)) < ε) :
    gap (Readout.sign (eval f B P)) (Readout.sign (eval e A P)) ≤
      2*(ε + L*δ)*√(q:ℝ) := by
  rw [gap_comm]
  apply (sign_perturb _ _).trans
  rw [← residual_eq] at hx
  have hy := (div_lt_iff₀ (by positivity : 0 < √(q:ℝ))).mp hx
  have he := hL.2 hr hd ht hn
  rw [gap_comm] at he
  simp only [gap] at he ⊢
  linarith only [hy,he]

theorem deficit_stability (ha : Bound A K) (hk : 0 ≤ K)
    (hs : gap x y ≤ D*√(q:ℝ)) (he : length (Empirical.deficit b (A *ᵥ y)) ≤ ε*√(q:ℝ)) :
    length (Empirical.deficit b (A *ᵥ x)) ≤ (√K*D+ε)*√(q:ℝ) := by
  have hh := deficit_bound hk ha b 1 x y
  simp only [rms,Real.sqrt_one,div_one] at hh
  rw [gap] at hs
  rw [add_mul,mul_assoc]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) he)

end RegularCapacity.Precision
end

/-!
# Input errors uniform over all discretizations of the observed matrix
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ r t : ℝ} {H W J : ℕ}

def Close (A B : Extension.Mat p q) :=
  ∀ i j, |B i j - A i j| ≤ 1/((q^3 : ℕ):ℝ)

theorem Close.norm (h : Close A B) :
    normF (B-A) ≤ √(p:ℝ)*√(q:ℝ)*(1/((q^3:ℕ):ℝ)) := by
  have hn : ∀ j, length ((B-A)ᵀ j) ≤ √(p:ℝ)*(1/((q^3:ℕ):ℝ)) :=
    fun j => length_error (by positivity) fun i => h i j
  have hi : energy (fun j => length ((B-A)ᵀ j)) = frobSq (B-A) := by
    rw [energy,frobSq];simp only [length_sq]
  rw [normF,← hi]
  refine (length_error (by positivity : 0 ≤ √(p:ℝ)*(1/((q^3:ℕ):ℝ))) ?_).trans_eq (by ring)
  intro j
  rw [abs_of_nonneg (length_nonneg _)];exact hn j

theorem Close.rows (h : Close A B) (ha : Color.Rows A C) (hc : 0 < C)
    (hq : 0 < q) : Color.Rows B (2*(C+1)) := by
  intro j S hs i
  rw [Color.mask_energy]
  have hd : ∀ l, (B i l)^2 ≤ 2*(A i l)^2 + 2*(1/((q^3:ℕ):ℝ))^2 := by
    intro l
    have he := sq_le_sq.mpr ((h i l).trans (le_abs_self _))
    nlinarith [sq_nonneg (B i l-2*A i l)]
  have he := Finset.sum_le_sum (s := S) (fun l _ => hd l)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at he
  have hm := ha j S hs i
  rw [Color.mask_energy] at hm
  have ht : S.card*(2*(1/((q^3:ℕ):ℝ))^2) ≤ 2*Color.height j/4^j := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    rw [Color.width]
    have hh : (q:ℝ) ≤ ((q^3:ℕ):ℝ)^2 := by
      push_cast
      rw [← pow_mul]
      exact (pow_one _).ge.trans (pow_le_pow_right₀ (by exact_mod_cast hq) (by decide))
    field_simp
    exact hh.trans (le_mul_of_one_le_right (sq_nonneg _) (Color.height_one j))
  apply he.trans
  have hp : (2*C^2+2) ≤ (2*(C+1))^2 := by nlinarith
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (Color.height_pos j).le) (show (0:ℝ) ≤ 4^j by positivity)
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) ht).trans
    (le_trans (le_of_eq (by ring)) hu)

end RegularCapacity.Precision
end

/-!
# Uniform recovery using only a perturbed design
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ r t : ℝ} {H W J : ℕ}

theorem repair (p₀ : Plan D K t δ W J) (hb : Budget κ c b t θ γ)
    (ha : Accuracy p q (q^3) K γ δ) (hδ : 0 < δ) (hk : 0 ≤ K) (hA : Bound A K)
    (hp : (p:ℝ) ≤ D*q) (hq : 0 < q) (hs : SmallBall A κ c) (hv : InBox v)
    (he : length (Empirical.deficit b (A *ᵥ v)) ≤ γ*√(q:ℝ)) (h : Close A B) :
    let x := solve W J t θ δ B v
    InBox x ∧ gap x v ≤ 2*θ*√(q:ℝ) ∧ ∀ i, t-δ ≤ (B *ᵥ x) i := by
  have hf := h.norm
  have ho := perturb_bound hA hk (hf.trans ha.norm)
  apply solve_spec p₀.pos p₀.step p₀.steps (sq_nonneg _) hδ hp hq hb.nonneg hb.upper ho hv
  apply ((hb.room hs he).rounded hA hk hv hb.nonneg hb.upper B t).weaken
  rw [sub_nonneg,sub_self,abs_zero,zero_mul,add_zero,gap,sub_self,
    show length (0 : Vec q) = 0 by simp [length,energy],mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right
    ((hf.trans (le_add_of_nonneg_right (by positivity))).trans ha.budget) (Real.sqrt_nonneg _)

theorem table_gap (hA : Close A B) (hq : 0 < q) (ha : Accuracy p q (q^3) K γ δ)
    (hd : δ ≤ ε) (he : ∀ s j, gap (seed e s j) (seed f s j) ≤ ε*√(q:ℝ)) :
    Nearby A B e f ε := by
  have hp : 0 ≤ δ := le_trans (by positivity) ha.margin
  have hn := hp.trans hd
  refine ⟨by positivity,?_,he⟩
  rw [Obstruction.flip]
  exact (mul_le_mul_of_nonneg_right hA.norm (Real.sqrt_nonneg _)).trans
    (ha.margin.trans (hd.trans (le_mul_of_one_le_right hn
      (Real.one_le_sqrt.mpr (by exact_mod_cast hq)))))

theorem transfer_margin (hA : Close A B) (ha : Accuracy p q (q^3) K γ δ)
    (hx : InBox x) (hm : ∀ i, t ≤ (B *ᵥ x) i) : ∀ i, t-δ ≤ (A *ᵥ x) i :=
  margin_perturb ((mul_le_mul_of_nonneg_right hA.norm (Real.sqrt_nonneg _)).trans ha.margin) hx hm

end RegularCapacity.Precision
end
