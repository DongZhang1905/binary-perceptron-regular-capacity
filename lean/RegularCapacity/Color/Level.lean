import RegularCapacity.Color.Invariant

/-!
# Geometric schedule of scales and rational parameters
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

def width (q j : ℕ) : ℝ := (q:ℝ)/4^j
def height (j : ℕ) : ℝ := j+1
def coeff (C : ℝ) (j d : ℕ) : ℝ := (2:ℝ)^max j d/C
def rate (q j d : ℕ) : ℝ := 16*height j*4^max j d/q
def limit (B : ℝ) := 16+32*B+4
def guardLevel (B C : ℝ) (j d : ℕ) := limit B * height j / coeff C j d
def budget (B C : ℝ) (j d : ℕ) := (limit B+1)*C*(height j/(2:ℝ)^max j d)
def steps (q : ℕ) := 33*q^3

def Rows (A : Extension.Mat p q) (C : ℝ) :=
  ∀ (j : ℕ) (S : Finset (Fin q)), (S.card:ℝ) ≤ width q j →
    ∀ i, energy (mask S (A i)) ≤ C^2*height j/4^j

theorem height_pos (j : ℕ) : 0 < height j := by unfold height;positivity
theorem height_le (j : ℕ) : height j ≤ (4:ℝ)^j := by
  induction j with
  | zero => simp [height]
  | succ j ih =>
    unfold height at *
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem height_one (j : ℕ) : 1 ≤ height j := by
  unfold height;exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem width_succ (q j : ℕ) : width q (j+1) = width q j/4 := by
  rw [width,width,pow_succ,div_div]

theorem width_min (q j d : ℕ) : min (width q j) (width q d) = width q (max j d) := by
  have h (x y : ℕ) (hxy : x ≤ y) : width q y ≤ width q x :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hxy)
  rcases le_total j d with h₁|h₁
  · rw [max_eq_right h₁,min_eq_right (h _ _ h₁)]
  rw [max_eq_left h₁,min_eq_left (h _ _ h₁)]

theorem rate_pos (hq : 0 < q) (j d : ℕ) : 0 < rate q j d := by
  unfold rate height;positivity

theorem coeff_pos (hC : 0 < C) (j d : ℕ) : 0 < coeff C j d := by
  unfold coeff;positivity

theorem scalar_budget (hC : 0 < C) (B : ℝ) (j d : ℕ) :
    guardLevel B C j d + 1/coeff C j d ≤ budget B C j d := by
  rw [guardLevel,← add_div]
  have hh := height_one j
  refine (div_le_div_of_nonneg_right (show limit B * height j + 1 ≤ (limit B+1)*height j by
    linarith) (coeff_pos hC j d).le).trans_eq ?_
  rw [budget,coeff]
  field_simp

end RegularCapacity.Color
end

/-!
# Checking the protection threshold and the time bound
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

theorem exp_power (j : ℕ) : (4:ℝ)^j ≤ Real.exp (4*(j:ℝ)) := by
  rw [mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 4]) _

theorem dominate (hB : 1 ≤ B) (j : ℕ) :
    32*B*4^j*Real.exp (16*height j) ≤ Real.exp (limit B*height j) := by
  have hb : 0 ≤ 32*B := by linarith
  have ht : 32*B*4^j ≤ Real.exp (32*B*(height j)+4*height j) := by
    rw [Real.exp_add]
    apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
    · linarith only [Real.add_one_le_exp (32*B*height j),
        mul_le_mul_of_nonneg_left (height_one j) hb]
    exact (exp_power j).trans (Real.exp_le_exp.mpr (by unfold height;linarith))
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,limit];congr 1;ring

theorem threshold (hq : 0 < q) (hB : 1 ≤ B) (hC : 0 < C) (j d : ℕ) :
    2*(B*q)*Real.exp (rate q j d*min (width q j) (width q d)) ≤
      width q j/16*Real.exp (coeff C j d*guardLevel B C j d) := by
  have hh : rate q j d*min (width q j) (width q d) = 16*height j := by
    rw [width_min,rate,width];field_simp
  rw [hh,guardLevel,mul_div_cancel₀ _ (coeff_pos hC j d).ne']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (dominate hB j)
    (by unfold width;positivity))
  unfold width;field_simp;norm_num

theorem duration (hq : 0 < q) (j d : ℕ) :
    (q:ℝ)+1/rate q j d < steps q * ((1/(q:ℝ))^2/16) := by
  have he : 1/rate q j d ≤ q := by
    rw [one_div,rate,inv_div]
    apply div_le_self (by positivity)
    have hn : 1 ≤ (4:ℝ)^max j d := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith [height_one j]) hn
  have h : (steps q:ℝ)*((1/(q:ℝ))^2/16) = 33*(q:ℝ)/16 := by
    unfold steps;push_cast;field_simp
  rw [h]
  linarith [show 0 < (q:ℝ) by positivity]

end RegularCapacity.Color
end

/-!
# Curvature bounds on each coordinate subset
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

theorem coeff_sq (C : ℝ) (j d : ℕ) : coeff C j d ^ 2 = 4^max j d / C^2 := by
  rw [coeff,div_pow,← pow_mul,mul_comm (max j d),pow_mul]
  norm_num

theorem level_prod (hq : 0 < q) (j d : ℕ) :
    rate q j d*width q j/16 = height j*4^max j d/4^j := by
  unfold rate width;field_simp

theorem Rows.restricted (ha : Rows A C) (hq : 0 < q) (hC : 0 < C) (j d : ℕ)
    (S : Finset (Fin q)) (hs : (S.card:ℝ) ≤ width q j) (i : Fin p) :
    coeff C j d ^ 2 * energy (mask S (A i)) ≤ rate q j d*width q j/16 := by
  apply (mul_le_mul_of_nonneg_left (ha j S hs i) (sq_nonneg (coeff C j d))).trans_eq
  rw [coeff_sq,level_prod hq];field_simp

theorem step_size (hq : 0 < q) (hd : (4:ℝ)^d ≤ q) (h : 32 ≤ width q j) :
    (1/(q:ℝ))^2*(rate q j d*width q j/16) ≤ 1 := by
  have hj : (4:ℝ)^j ≤ q := by
    have he : (1:ℝ) ≤ width q j := by linarith
    rw [width,one_le_div (by positivity)] at he
    exact he
  have hm : (4:ℝ)^max j d ≤ q := by
    rcases le_total j d with hh|hh
    · rw [max_eq_right hh];exact hd
    rw [max_eq_left hh];exact hj
  have hu : height j*4^max j d/4^j ≤ (q:ℝ) := by
    rw [div_le_iff₀ (by positivity),mul_comm (q:ℝ)]
    exact mul_le_mul (height_le j) hm (by positivity) (by positivity)
  rw [level_prod hq]
  apply (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
  field_simp
  exact_mod_cast hq

end RegularCapacity.Color
end

/-!
# Instantiating the partial coloring phase at any admissible level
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

structure Data (A : Extension.Mat p q) (u : Vec q) (B C : ℝ) (d : ℕ) : Prop where
  aspect : (p:ℝ) ≤ B*q
  bp : 1 ≤ B
  cp : 0 < C
  start : InBox u
  rows : Rows A C
  residual : (q:ℝ) - energy u ≤ width q d
  big : (4:ℝ)^d ≤ q

theorem Data.pos (ha : Data A u B C d) : 0 < q := by
  exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (4:ℝ)^d) ha.big)

theorem Data.phase (ha : Data A u B C d) (hk : 32 ≤ width q j) :
    Phase A u (1/q) (width q j) (width q d) (coeff C j d) (rate q j d) (B*q)
      (guardLevel B C j d) := by
  have hq := ha.pos
  have hb : 0 < B := zero_lt_one.trans_le ha.bp
  have hc := coeff_pos ha.cp j d
  refine ⟨by positivity,hk,hc,rate_pos hq _ _,by positivity,?_,ha.aspect,step_size hq ha.big hk,
    ha.rows.restricted hq ha.cp _ _,ha.residual,threshold hq ha.bp ha.cp j d⟩
  unfold guardLevel limit height;positivity

def stage (A : Extension.Mat p q) (u : Vec q) (B C : ℝ) (d j : ℕ) (z : Vec q) :=
  (run A u z (1/q) (width q j) (coeff C j d) (rate q j d) (B*q)
    (guardLevel B C j d) (steps q)).1

theorem Data.stage (ha : Data A u B C d) (hk : 32 ≤ width q j)
    (hs : ((active (1/q) z).card:ℝ) ≤ width q j) (hu : u ⬝ᵥ z = energy u) (hz : InBox z) :
    let x := Color.stage A u B C d j z
    InBox x ∧ Agrees (active (1/q) z) x z ∧ u ⬝ᵥ x = energy u ∧
      ((active (1/q) x).card:ℝ) ≤ width q (j+1) ∧
      ∀ i, -budget B C j d ≤ A i ⬝ᵥ (x-z) := by
  obtain ⟨hx,hf,he,hc,hm⟩ := (ha.phase hk).end_stage hs hu hz (duration ha.pos j d)
  rw [width_succ]
  refine ⟨hx,hf,he,hc,fun i => ?_⟩
  exact le_trans (by linarith only [scalar_budget ha.cp B j d]) (hm i)

end RegularCapacity.Color
end
