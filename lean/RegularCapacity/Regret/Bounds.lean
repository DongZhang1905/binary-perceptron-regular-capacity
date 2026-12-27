import RegularCapacity.Regret.Level

/-!
# A common bound for both directions up to the boundary of the simplex
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regret

open MeasureTheory Filter Topology Set
open GridGame
open scoped Real
variable {n j k : ℕ} {α β γ K R D ε δ : ℝ}
  {x y z v w g p q : Fin n → ℝ} {C : Set (Fin n → ℝ)}
  {X G : ℕ → Fin n → ℝ}

open ScaleGame

def majorant (ε D : ℝ) := D^2 / ε^2
def Kmax (n : ℕ) (ε D : ℝ) := 10*n*majorant ε D
def radius (n : ℕ) (D : ℝ) := 2+n*D
def tick (n : ℕ) (ε D : ℝ) := ε / (n*(1+radius n D))
def rate (n : ℕ) (ε D : ℝ) := ε / Kmax n ε D ^ 2

variable {S W E G : Fin n → ℝ} {b h : ℝ}
theorem basic (hp : Setting ε D h) : D ≤ majorant ε D := by
  have hs := hp.pos
  rw [majorant,le_div_iff₀ (by positivity)]
  have he := pow_le_one₀ hs.le hp.small (n := 2)
  nlinarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans hp.large),
    hp.large,sq_nonneg (D-1)]

theorem bounded (hp : Setting ε D h) {s e : ℝ} (hs : s ∈ Icc ε D) (he : e ∈ Icc 0 (D^2)) :
    |J s e| ≤ majorant ε D ∧ |H s e| ≤ majorant ε D := by
  have h0 := hp.pos.trans_le hs.1
  have h₁ := hp.large.trans (basic hp)
  have h₂ : e/s^2 ≤ majorant ε D :=
    div_le_div₀ (sq_nonneg _) he.2 (pow_pos hp.pos _) (pow_le_pow_left₀ hp.pos.le hs.1 _)
  have h₃ : e/s ≤ majorant ε D :=
    div_le_div₀ (sq_nonneg _) he.2 (pow_pos hp.pos _) ((pow_le_of_le_one hp.pos.le hp.small
      (by decide : (2:ℕ) ≠ 0)).trans hs.1)
  have hz := div_nonneg he.1 (sq_nonneg s)
  have hn := div_nonneg he.1 h0.le
  unfold J H
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith [hs.2,basic hp]⟩⟩

theorem bound_down (hp : Setting ε D h) (hb : b ∈ Icc (0:ℝ) 2)
    (hs : S ∈ scales n ε D) (hw : W ∈ simplex n) (he : ∀ i, E i ∈ Icc 0 (D^2))
    (i : Fin n) : |(b • slopes S W E) i| ≤ 4 * majorant ε D := by
  have hi := simplex_bound hw i
  have h₁ := hp.large.trans (basic hp)
  rw [Pi.smul_apply,smul_eq_mul,slopes,abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hi.1]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) hi.2).trans (bounded hp (hs i) (he i)).1) hb.1) ?_
  exact mul_le_mul_of_nonneg_right (by linarith [hb.2]) (by linarith)

theorem bound_up (hp : Setting ε D h) (hb : b ∈ Icc (0:ℝ) 2)
    (hs : S ∈ scales n ε D) (he : ∀ i, E i ∈ Icc 0 (D^2)) (hg : ∀ i, |G i| ≤ 2)
    (i : Fin n) : |(-costVector b S E G) i| ≤ 4 * majorant ε D := by
  have h₁ := hp.large.trans (basic hp)
  rw [Pi.neg_apply,abs_neg,costVector,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hb.1,heights]
  have hh := mul_le_mul hb.2 (bounded hp (hs i) (he i)).2 (abs_nonneg _) (by norm_num)
  linarith only [hh,h₁,hg i]

end RegularCapacity.Regret
end

/-!
# Explicit floor rounding and its contribution to the regret inequalities
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regret

open MeasureTheory Filter Topology Set
open GridGame
open scoped Real
variable {n j k : ℕ} {α β γ K R D ε δ : ℝ}
  {x y z v w g p q : Fin n → ℝ} {C : Set (Fin n → ℝ)}
  {X G : ℕ → Fin n → ℝ}
open ScaleGame
variable {h b : ℝ}

def quant (δ : ℝ) (p : Fin n → ℝ) := fun i => (⌊p i / δ⌋ : ℝ)*δ

theorem quant_error (hδ : 0 < δ) (p : Fin n → ℝ) (i : Fin n) : |p i-quant δ p i| ≤ δ := by
  have hlo := (le_div_iff₀ hδ).mp (Int.floor_le (p i/δ))
  have hup := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p i/δ))
  rw [quant,abs_le]
  constructor <;> linarith

theorem mesh (hp : Setting ε D h) (hn : 0 < n) :
    tick n ε D ∈ Ioc (0:ℝ) 1 ∧ n * (tick n ε D * D) ≤ ε := by
  have hD := zero_lt_one.trans_le hp.large
  have he := hp.pos
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : D ≤ n*D := le_mul_of_one_le_left hD.le hN
  unfold tick radius
  refine ⟨⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩,?_⟩
  · nlinarith only [hp.small,hN,mul_nonneg (show (0:ℝ) ≤ n*n by positivity) hD.le]
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : ε*D ≤ ε*(1+(2+n*D)) := mul_le_mul_of_nonneg_left (by linarith) he.le
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ) by positivity)]

theorem bounded_square (hp : Setting ε D h) (hn : 0 < n)
    (hv : ∀ i, |p i| ≤ 4 * majorant ε D) :
    square (quant (tick n ε D) p) ≤ Kmax n ε D ^ 2 := by
  have hh := hp.large.trans (basic hp)
  have hm := (mesh hp hn).1
  have he : ∀ i, |quant (tick n ε D) p i| ≤ 10*majorant ε D := by
    intro i
    have hd := (quant_error hm.1 p i).trans hm.2
    have hu := abs_sub (p i) (p i-quant (tick n ε D) p i)
    rw [sub_sub_cancel] at hu
    linarith only [hu,hv i,hd,hh]
  refine (energy he).trans ?_
  have hN : (n:ℝ) ≤ n^2 := by
    exact_mod_cast (show n ≤ n^2 from Nat.le_self_pow (by decide : 2 ≠ 0) _)
  unfold Kmax
  linarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg (majorant ε D))]

theorem update (hp : Setting ε D h) (hn : 0 < n) (hc : Side C D) (hx : x ∈ C)
    (hv : ∀ i, |p i| ≤ 4 * majorant ε D)
    (hy : Projects C (x-γ • quant (tick n ε D) p) y) : Update C γ (Kmax n ε D) ε x p y := by
  obtain ⟨hδ,hδ'⟩ := mesh hp hn
  refine ⟨_,hy,bounded_square hp hn hv,fun z hz => ?_⟩
  exact (rounding (v := x-z) (quant_error hδ.1 p) (hc x hx z hz)).trans (add_le_add le_rfl hδ')

end RegularCapacity.Regret
end
