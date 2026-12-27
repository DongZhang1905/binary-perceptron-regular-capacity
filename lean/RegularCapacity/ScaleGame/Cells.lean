import RegularCapacity.Truncated.Forward

/-!
# Perspective estimates for one coordinate of the quadratic row problem
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame
open scoped Real InnerProductSpace
variable {n : ℕ} {x y z a b c s r e D ε h ζ : ℝ}

def H (s e : ℝ) := (s+e/s)/2
def J (s e : ℝ) := (1-e/s^2)/2

theorem major (hs : 0 < s) (a : ℝ) : a ≤ H s (a^2) := by
  unfold H
  field_simp
  nlinarith only [sq_nonneg (a-s)]

theorem scaled (he : 0 < ε) (ha : 0 ≤ a) : H (max ε a) (a^2) ≤ a + ε := by
  rcases le_total ε a with h|h
  · rw [max_eq_right h,H,sq,mul_div_cancel_right₀ _ (he.trans_le h).ne']
    linarith
  rw [max_eq_left h,H]
  have h' : a^2/ε ≤ a := (div_le_iff₀ he).mpr (by nlinarith)
  linarith

theorem cost (he : 0 < ε) (hs : ε ≤ s) (ha : a^2 ≤ e+ζ) (hz : ζ ≤ 2*ε^2) :
    a ≤ H s e + ε := by
  have hpos := he.trans_le hs
  refine (major hpos a).trans ?_
  have h : (a^2-e)/s ≤ 2*ε := (div_le_iff₀ hpos).mpr
    (by nlinarith only [ha,hz,mul_le_mul_of_nonneg_left hs he.le])
  rw [sub_div] at h
  unfold H
  linarith only [h]

theorem tangent_id (hs : 0 < s) (hr : 0 < r) (h e c b : ℝ) :
    2*s*(h*(H s e - H r (b^2) - J s e*(s-r)) - (H s e - H s (c^2))) =
      c^2 - (1-2*h+h*r/s)*e - h*s/r*b^2 := by
  unfold H J
  field_simp
  ring

theorem square (hs : 0 < s) (hr : 0 < r) (hh : 0 ≤ h)
    (hc : 0 ≤ c) (hcomb : c ≤ (1-h)*a + h*b) :
    c^2 ≤ (1-2*h+h*r/s)*a^2 + h*s/r*b^2 + h^2*(a-b)^2 := by
  have he : 2*a*b ≤ (r/s)*a^2+(s/r)*b^2 := by
    field_simp
    nlinarith only [sq_nonneg (r*a-s*b)]
  refine (pow_le_pow_left₀ hc hcomb 2).trans ?_
  rw [mul_div_assoc h r s,mul_div_assoc h s r]
  linarith only [mul_le_mul_of_nonneg_left he hh]

theorem tangent (he : 0 < ε) (hs : s ∈ Icc ε D) (hr : r ∈ Icc ε D)
    (ha : a ∈ Icc (0:ℝ) D) (hb : b ∈ Icc (0:ℝ) D) (hh : h ∈ Icc (0:ℝ) (1/2))
    (hd : h*D ≤ ε) (ht : h*D^2 ≤ ε^2/2)
    (hc : 0 ≤ c) (hcomb : c ≤ (1-h)*a+h*b) (hcost : a^2 ≤ e+ζ)
    (hz : ζ ≤ h*ε^2/4) :
    h*(H s e - H r (b^2) - J s e*(s-r)) ≤ H s e - H s (c^2) + h*ε/2 := by
  have hs' := he.trans_le hs.1
  have hr' := he.trans_le hr.1
  have hf : 1-2*h+h*r/s ∈ Icc (0:ℝ) 2 := by
    have h₁ : 0 ≤ h*r/s := div_nonneg (mul_nonneg hh.1 hr'.le) hs'.le
    have h₂ : h*r/s ≤ 1 := (div_le_one hs').mpr
      ((mul_le_mul_of_nonneg_left hr.2 hh.1).trans (hd.trans hs.1))
    exact ⟨by linarith only [hh.2,h₁],by linarith only [hh.1,h₂]⟩
  have hu : (a-b)^2 ≤ D^2 := sq_le_sq.mpr <|
    (abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩).trans
      (le_abs_self _)
  have h₁ := mul_le_mul (show a^2-e ≤ h*ε^2/4 from (sub_le_iff_le_add'.mpr hcost).trans hz)
    hf.2 hf.1 (div_nonneg (mul_nonneg hh.1 (sq_nonneg _)) (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg h)
  have h₃ := mul_le_mul_of_nonneg_left ht hh.1
  have h₄ := mul_le_mul_of_nonneg_left hs.1 (mul_nonneg hh.1 he.le)
  rw [← sub_le_iff_le_add',← mul_le_mul_iff_right₀ (by linarith : 0 < 2*s),
    tangent_id hs' hr']
  linarith only [square hs' hr' hh.1 hc hcomb,h₁,h₂,h₃,h₄]

end RegularCapacity.ScaleGame
end

/-!
# Weighted perspective bounds on the simplex
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame Mesh Truncated
open scoped Real InnerProductSpace
variable {n : ℕ} {t : ℕ → ℝ} {b D ε h ζ L : ℝ}
  {S R W V E G A C : Fin n → ℝ}

def scales (n : ℕ) (ε D : ℝ) := {S : Fin n → ℝ | ∀ i, S i ∈ Icc ε D}
def heights (S E : Fin n → ℝ) := fun i => H (S i) (E i)
def slopes (S W E : Fin n → ℝ) := fun i => W i * J (S i) (E i)
def costVector (b : ℝ) (S E G : Fin n → ℝ) := b • heights S E - G
def squares (A : Fin n → ℝ) := fun i => (A i)^2
def raised (ε : ℝ) (A : Fin n → ℝ) := fun i => max ε (A i)

theorem unit (hw : W ∈ simplex n) (a : ℝ) : W ⬝ᵥ (fun _ => a) = a := by
  rw [dotProduct,← Finset.sum_mul,hw.2,one_mul]

theorem compare (hw : W ∈ simplex n) {v : ℝ} (h : ∀ i, A i ≤ C i + v) :
    W ⬝ᵥ A ≤ W ⬝ᵥ C + v := by
  have hl : W ⬝ᵥ A ≤ W ⬝ᵥ (C + fun _ => v) := price_mono hw.1 h
  rwa [dotProduct_add,unit hw] at hl

theorem avg (hw : W ∈ simplex n) {v : ℝ} (h : ∀ i, A i ≤ v) : W ⬝ᵥ A ≤ v :=
  (show W ⬝ᵥ A ≤ W ⬝ᵥ fun _ => v from price_mono hw.1 h).trans_eq (unit hw v)

theorem at_comparator (he : 0 < ε) (ha : ∀ i, 0 ≤ A i) (hw : W ∈ simplex n) :
    W ⬝ᵥ heights (raised ε A) (squares A) ≤ W ⬝ᵥ A + ε :=
  compare hw (fun i => scaled he (ha i))

theorem tangent_sum (he : 0 < ε) (hs : S ∈ scales n ε D) (hr : R ∈ scales n ε D)
    (hw : W ∈ simplex n) (ha : ∀ i, A i ∈ Icc (0:ℝ) D)
    {B : Fin n → ℝ} (hb : ∀ i, B i ∈ Icc (0:ℝ) D)
    (hh : h ∈ Ioc (0:ℝ) (1/2)) (hd : h*D ≤ ε) (ht : h*D^2 ≤ ε^2/2)
    (hc : ∀ i, 0 ≤ C i) (hcomb : ∀ i, C i ≤ (1-h)*A i+h*B i)
    (hcost : ∀ i, A i ^ 2 ≤ E i+h*ε^2/4)
    (hopt : W ⬝ᵥ heights S E ≤ W ⬝ᵥ heights S (squares C) + h*ε/2) :
    W ⬝ᵥ heights S E - W ⬝ᵥ heights R (squares B) ≤ slopes S W E ⬝ᵥ (S-R) + ε := by
  let P := fun i => J (S i) (E i) * (S i-R i)
  have hP : W ⬝ᵥ P = slopes S W E ⬝ᵥ (S-R) := by
    simp only [dotProduct,P,slopes,Pi.sub_apply,mul_assoc]
  have htest : W ⬝ᵥ (h • (heights S E - heights R (squares B) - P)) ≤
      W ⬝ᵥ (heights S E - heights S (squares C)) + h*ε/2 := by
    exact compare hw fun i => tangent he (hs i) (hr i) (ha i) (hb i) ⟨hh.1.le,hh.2⟩
      hd ht (hc i) (hcomb i) (hcost i) le_rfl
  rw [dotProduct_smul,smul_eq_mul,dotProduct_sub,dotProduct_sub,dotProduct_sub,hP] at htest
  apply le_of_mul_le_mul_left _ hh.1
  linarith only [htest,hopt]

end RegularCapacity.ScaleGame
end
