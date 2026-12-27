import RegularCapacity.HeightGame.Project

/-!
# The common denominators of the iterates grow at most linearly in bit length
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeightGame

open MeasureTheory Filter Topology Set
open GridGame ScaleGame Regret Width
open Minor (Whole)
variable {n j k t u : ℕ} {ε D δ b h : ℝ} {x y z p : Fin n → ℝ}

variable {s w e g : ℕ → Fin n → ℝ}

def gain (n t : ℕ) := 5*t + n + 1

theorem next (hn : 0 < n) (hs : Setting ε D h) (hb : Budget n t ε D)
    (hload : b ∈ Icc (0:ℝ) 2) (hx : x ∈ scales n ε D) (hy : y ∈ simplex n)
    (he : ∀ i, z i ∈ Icc 0 (D^2)) (hg : ∀ i, |p i| ≤ 2)
    (hx' : Sized u x) (hy' : Sized u y) :
    Sized (u + gain n t) (nextScale b ε D x y z) ∧
      Sized (u + gain n t) (nextWeight b ε D x y z p) := by
  have h1 := shift hn hs hb (bound_down hs hload hx hy he) hx'
  have h2 := shift hn hs hb (bound_up hs hload hx he hg) hy'
  constructor
  · exact (clip_height h1 hb.lower hb.upper).mono (by unfold gain;omega)
  exact (water_height hn h2).mono (by unfold gain;omega)

theorem trajectory (hn : 0 < n) (hs : Setting ε D h) (hb : Budget n t ε D)
    (hload : b ∈ Icc (0:ℝ) 2) (hr : Run j b ε D s w e g)
    (he : ∀ k < j, ∀ i, e k i ∈ Icc 0 (D^2)) (hg : ∀ k < j, ∀ i, |g k i| ≤ 2)
    (hs0 : Sized u (s 0)) (hw0 : Sized u (w 0)) (hk : k ≤ j) :
    Sized (u+k*gain n t) (s k) ∧ Sized (u+k*gain n t) (w k) := by
  induction k with
  | zero => simpa using And.intro hs0 hw0
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    obtain ⟨hx,hy⟩ := ih hk'
    obtain ⟨ha,hb'⟩ := Regret.valid hs hn hr hk'
    rw [Nat.succ_mul,← Nat.add_assoc,hr.scale _ hk,hr.weight _ hk]
    exact next hn hs hb hload ha hb' (he k hk) (hg k hk) hx hy

theorem objective (hx : Sized u x) (hy : Sized u y) (i : Fin n) :
    Fits (u+(2+u)) (weights x y i) :=
  (hy.get i).div ((show Fits 2 (2:ℝ) by simpa using Width.nat 2).mul (hx.get i))

theorem all_weights (hn : 0 < n) (hs : Setting ε D h) (hb : Budget n t ε D)
    (hload : b ∈ Icc (0:ℝ) 2) (hr : Run j b ε D s w e g)
    (he : ∀ k < j, ∀ i, e k i ∈ Icc 0 (D^2)) (hg : ∀ k < j, ∀ i, |g k i| ≤ 2)
    (hs0 : Sized u (s 0)) (hw0 : Sized u (w 0)) (hk : k ≤ j) (i : Fin n) :
    Fits (2*(u+j*gain n t)+2) (weights (s k) (w k) i) := by
  obtain ⟨hx,hy⟩ := trajectory hn hs hb hload hr he hg hs0 hw0 hk
  have h := Nat.mul_le_mul_right (gain n t) hk
  exact (objective hx hy i).mono (by omega)

end RegularCapacity.HeightGame
end

/-!
# Explicit bit bounds for the fixed parameters of a scan
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeightGame

open MeasureTheory Filter Topology Set
open GridGame ScaleGame Regret Width
open Minor (Whole)
variable {n j k t u : ℕ} {ε D δ b h : ℝ} {x y z p : Fin n → ℝ}

theorem num (k : ℕ) : Fits k (k:ℝ) := Width.nat k

theorem one : Fits 0 (1:ℝ) := ones Unit 0

theorem two : Fits 2 (2:ℝ) := by simpa using num 2

theorem ten : Fits 10 (10:ℝ) := by simpa using num 10

theorem sixteen : Fits 16 (16:ℝ) := by simpa using num 16

def parameter (n t : ℕ) := 10*t+2*n+20

theorem fixed (n : ℕ) (he : Fits t ε) (hd : Fits t D) : Budget n (parameter n t) ε D := by
  have hn := num n
  have hm : Fits (2*t+2*t) (majorant ε D) := (hd.pow 2).div (he.pow 2)
  have hk : Fits (10+n+(2*t+2*t)) (Kmax n ε D) := (ten.mul hn).mul hm
  have hr : Fits (2+(n+t)+1) (radius n D) := two.add (hn.mul hd)
  refine ⟨(he.div (hk.pow 2)).mono (by unfold parameter;omega),
    (he.div (hn.mul (one.add hr))).mono (by unfold parameter;omega),?_,
    he.mono (by unfold parameter;omega),hd.mono (by unfold parameter;omega)⟩
  have hv : Fits (parameter n t) (10*majorant ε D) :=
    (ten.mul hm).mono (by unfold parameter;omega)
  exact (le_abs_self _).trans (Sized.bound hv ())

def inputSize (m : ℕ) := 10*m+20

theorem threshold (m : ℕ) : Fits (inputSize m) (ScaleGame.tolerance m) :=
  ((one.div ((num m).pow 9)).div sixteen).mono (by unfold inputSize;omega)

theorem extent (m : ℕ) : Fits (inputSize m) ((16:ℝ)*m+3) :=
  ((sixteen.mul (num m)).add (show Fits 3 (3:ℝ) by simpa using num 3)).mono
    (by unfold inputSize;omega)

theorem standard (n m : ℕ) :
    Budget n (parameter n (inputSize m)) (ScaleGame.tolerance m) ((16:ℝ)*m+3) :=
  fixed n (threshold m) (extent m)

end RegularCapacity.HeightGame
end

/-!
# Bounding iteration counts by an explicit polynomial in the requested precision
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeightGame

open MeasureTheory Filter Topology Set
open GridGame ScaleGame Regret Width
open Minor (Whole)
variable {n j k t u : ℕ} {ε D δ b h : ℝ} {x y z p : Fin n → ℝ}

def iterations (n m : ℕ) :=
  let u := 16*m^9
  let d := 16*m+3
  (2+n*d)^2 * (10*n*(d^2*u^2))^2 * u^2

theorem inverse (m : ℕ) : (tolerance m)⁻¹ = 16*(m:ℝ)^9 := by
  rw [tolerance,one_div,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_inv]

theorem count (n m : ℕ) :
    Regret.rounds n (tolerance m) (16*m+3) = iterations n m := by
  have he : radius n (16*m+3)^2 * Kmax n (tolerance m) (16*m+3)^2 /
      tolerance m ^ 2 = (iterations n m : ℝ) := by
    unfold Regret.radius Kmax majorant iterations
    simp only [div_eq_mul_inv,← inv_pow,inverse]
    push_cast
    rfl
  rw [Regret.rounds,he,Nat.ceil_natCast]

theorem total (m : ℕ) (hm : 16 ≤ m) :
    Regret.rounds (RationalGrid.cut hm+1) (tolerance m) (16*m+3) ≤ iterations (m^2+2) m := by
  rw [count]
  have := RationalGrid.polynomial hm
  unfold iterations
  dsimp only
  gcongr


theorem trial (m : ℕ) (hi : k ≤ 4*m) : Fits (4*m+(2+m)) (RationalScan.point m k) :=
  ((num k).mono hi).div (two.mul (num m))

end RegularCapacity.HeightGame
end
