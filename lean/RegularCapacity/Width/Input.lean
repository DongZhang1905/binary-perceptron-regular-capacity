import RegularCapacity.Width.Walk

/-!
# Finite rational constants, tables and clamped queries
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}
variable {S : Finset (Fin q)} {R : Finset (Fin p)} {w : Vec p}
  {B C h η β M K : ℝ} {z : Vec q}
open Readout Precision
variable {e : Tape k p q} {s : Side} {r H W J V U : ℕ} {α δ θ : ℝ}

theorem rat (r : ℚ) : Fits (r.num.natAbs + r.den) r := by
  have ht : (r.den:ℝ) ≤ 2^(r.num.natAbs+r.den) := by
    exact_mod_cast (show r.den ≤ 2^(r.num.natAbs+r.den) from
      (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le))
  refine ⟨r.den,r.den_pos,ht,fun _ => ?_⟩
  have hp : (r:ℝ) * r.den = r.num := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  rw [hp]
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast (show r.num.natAbs ≤ 2^(r.num.natAbs+r.den) from
    (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le)

theorem rationals [Fintype ι] (F : ι → ℚ) : ∃ t, Sized t (fun i => (F i:ℝ)) := by
  classical
  have hs (I : Finset ι) : ∃ t, Sized t (fun i => if i ∈ I then (F i:ℝ) else 0) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0,by simpa using zeros ι 0⟩
    | @insert i I hi ih =>
      obtain ⟨u,h⟩ := ih
      have hh : Sized ((F i).num.natAbs + (F i).den) (fun j : ι => if j = i then (F i:ℝ) else 0) :=
        ((rat _).repeat ι).keep fun j => by split <;> simp
      refine ⟨u+((F i).num.natAbs+(F i).den)+1,?_⟩
      convert h.add hh using 1
      funext j
      by_cases hj : j = i <;> simp [hj,hi]
  simpa using hs Finset.univ

def Seeds (t : ℕ) (e : Tape k p q) := ∀ s j, Sized t (seed e s j)

theorem seed_size (T : Bits.Table m) :
    ∃ t, ∀ (k p q : ℕ) (ω : Bits.Coins m k p q), Seeds t (Bits.tape T ω) := by
  obtain ⟨t,ht⟩ := rationals T
  refine ⟨t,fun k p q ω s j => ?_⟩
  cases s
  · exact ht.index (fun i => Bits.number _ (ω.1 j i))
  exact ht.index (fun i => Bits.number _ (ω.2 j i))

def input (q : ℕ) := q^8+1+q^13

theorem observed_size (Y : Answers p q) : MatrixSize (input q) (observed Y) := by
  have h : Sized (q^8+1) (fun ij : Fin p × Fin q => (clamp q (Y ij.1 ij.2) : ℝ)) := by
    apply Sized.integral
    intro ij
    refine ⟨⟨_,rfl⟩,?_⟩
    have hh : |(clamp q (Y ij.1 ij.2):ℝ)| ≤ ((q^8+1:ℕ):ℝ) := by
      exact_mod_cast clamp_bound q _
    exact hh.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := q^8+1)).le)
  have hd := (nat (denom q)).mono (denom_size q).2
  simp only [MatrixSize,observed,of_apply,div_eq_mul_inv]
  exact h.mul (hd.inv.repeat _)

end RegularCapacity.Width
end

/-!
# The initializer under finite queries and arbitrary tape values
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}
variable {S : Finset (Fin q)} {R : Finset (Fin p)} {w : Vec p}
  {B C h η β M K : ℝ} {z : Vec q}
open Readout Precision
variable {e : Tape k p q} {s : Side} {r H W J V U : ℕ} {α δ θ : ℝ}

def program (p q t : ℕ) : {s : Side} → Code k s → ℕ
  | _,.one => 0
  | _,.aux _ => t
  | _,.add a b => program p q t a + program p q t b + 1
  | _,.scale r a => (r.num.natAbs+r.den)+program p q t a
  | _,.pos a => program p q t a
  | _,.mul a => t+program p q t a+q
  | _,.trans a => t+program p q t a+p

theorem positive (h : Sized t x) : Sized t (relu x) := by
  apply h.keep
  intro i
  exact max_choice _ _

theorem eval_size (hA : MatrixSize t A) (he : Seeds t e) (P : Code k s) :
    Sized (program p q t P) (eval e A P) := by
  induction P with
  | one => exact ones _ _
  | aux j => exact he _ _
  | add a b h₁ h₂ => exact h₁.add h₂
  | scale r a h => exact h.scale (rat _)
  | pos a h => exact positive h
  | mul a h => exact hA.mv h
  | trans a h => exact hA.transpose.mv h

theorem sign (x : Vec q) : Sized 0 (Readout.sign x) := by
  apply Sized.integral
  intro i
  refine ⟨?_,by rw [sign_abs,pow_zero]⟩
  unfold Readout.sign
  split
  · exact Minor.one
  exact Minor.one.neg

theorem input_program (P : Code k .col) (T : Bits.Table m) :
    ∃ u, ∀ (p q : ℕ) (Y : Answers p q) (ω : Bits.Coins m k p q),
      Sized (program p q (input q+u) P) (eval (Bits.tape T ω) (observed Y) P) := by
  obtain ⟨u,hu⟩ := seed_size T
  exact ⟨u,fun p q Y ω => eval_size (A := observed Y)
    (Sized.mono (observed_size Y) (Nat.le_add_right _ _)) (fun s j =>
      (hu _ _ _ ω s j).mono (Nat.le_add_left _ _)) P⟩

end RegularCapacity.Width
end

/-!
# Bit costs of the correction iterations on all inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}
variable {S : Finset (Fin q)} {R : Finset (Fin p)} {w : Vec p}
  {B C h η β M K : ℝ} {z : Vec q}
open Readout Precision
variable {e : Tape k p q} {s : Side} {r H W J V U : ℕ} {α δ θ : ℝ}

theorem mix_size (ht : Fits t θ) (hx : Sized u x) (hy : Sized n y) :
    Sized (2*t+u+n+2) (mix θ x y) :=
  ((hx.scale (Width.one.sub ht)).add (hy.scale ht)).mono (by omega)

theorem next_size (hα : Fits t α) (hy : Sized u y)
    (A : Extension.Mat p q) (v : Vec q) (b θ δ : ℝ) :
    Sized (u+(2*t+2)) (Repair.next A v b θ α δ y) := by
  rw [Repair.next]
  split
  · exact hy.mono (Nat.le_add_right _ _)
  exact (mix_size hα hy (Width.sign _)).mono (by omega)

theorem iteration (hα : Fits t α) (hv : Sized 0 v)
    (A : Extension.Mat p q) (b θ δ : ℝ) (n : ℕ) :
    Sized (n*(2*t+2)) (Repair.iterate A v b θ α δ n) := by
  induction n with
  | zero => simpa only [zero_mul,Repair.iterate] using hv
  | succ n ih =>
    rw [Nat.succ_mul,Repair.iterate];exact next_size hα ih _ _ _ _ _

def descent (W J H q : ℕ) := 2*H + J*q^2*(2*(W+q)+2)+2

theorem shift_size (hv : Sized 0 v) (A : Extension.Mat p q) (r H W J : ℕ) :
    Sized (descent W J H q) (shift r H W J A v) := by
  have h := iteration (Width.one.div ((nat W).mul (nat q))) hv A (4/r) (1/H) (1/r) (J*q^2)
  exact (mix_size (Width.one.div (nat H)) hv h).mono (by simp only [descent,zero_add,add_zero];omega)

theorem short_size (ha : MatrixSize t A) (hb : Fits t b) (hx : Sized u x) :
    Sized (t+(t+u+q)+1) (short A b x) :=
  ((hb.repeat _).sub (ha.mv hx)).keep fun _ => max_choice _ _

theorem checks (ha : MatrixSize t A) (hv : Sized 0 v) (hb : Fits t b) (ht : Fits t θ)
    (hα : Fits t α) (δ : ℝ) (n : ℕ) :
    let y := Repair.iterate A v b θ α δ n
    let z := mix θ v y
    let e := 16*(t+n*(2*t+2)+p+q+1)
    Sized e y ∧ Sized e z ∧ Fits e (objective A v b θ y) ∧ Sized e (Aᵀ *ᵥ short A b z) := by
  have hi := iteration hα hv A b θ δ n
  have hz := mix_size ht hv hi
  have hs := short_size ha hb hz
  have he := hs.energy
  rw [Fintype.card_fin] at he
  exact ⟨hi.mono (by omega),hz.mono (by omega),he.mono (by omega),
    (ha.transpose.mv hs).mono (by omega)⟩

end RegularCapacity.Width
end
