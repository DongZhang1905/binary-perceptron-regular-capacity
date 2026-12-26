import RegularCapacity.Width.Input

/-!
# Nonnegative bivariate polynomial resource bounds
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

inductive Poly : (ℕ → ℕ → ℕ) → Prop
  | const (c : ℕ) : Poly (fun _ _ => c)
  | rows : Poly (fun p _ => p)
  | cols : Poly (fun _ q => q)
  | add {f g : ℕ → ℕ → ℕ} : Poly f → Poly g → Poly (fun p q => f p q + g p q)
  | mul {f g : ℕ → ℕ → ℕ} : Poly f → Poly g → Poly (fun p q => f p q * g p q)
  | pow {f : ℕ → ℕ → ℕ} (c : ℕ) : Poly f → Poly (fun p q => f p q ^ c)

theorem Poly.bound {f : ℕ → ℕ → ℕ} (hf : Poly f) : ∃ c r : ℕ, ∀ p q, f p q ≤ c*(p+q+1)^r := by
  induction hf with
  | const c => exact ⟨c,0,by simp⟩
  | rows => exact ⟨1,1,fun p q => by simp;omega⟩
  | cols => exact ⟨1,1,fun p q => by simp;omega⟩
  | add _ _ ih jh =>
    obtain ⟨c,r,h⟩ := ih
    obtain ⟨d,s,i⟩ := jh
    refine ⟨c+d,r+s,fun p q => (Nat.add_le_add (h p q) (i p q)).trans ?_⟩
    rw [add_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  | mul _ _ ih jh =>
    obtain ⟨c,r,h⟩ := ih
    obtain ⟨d,s,i⟩ := jh
    refine ⟨c*d,r+s,fun p q => (Nat.mul_le_mul (h p q) (i p q)).trans ?_⟩
    rw [pow_add,mul_mul_mul_comm]
  | pow c _ ih =>
    obtain ⟨d,s,i⟩ := ih
    refine ⟨d^c,s*c,fun p q => (Nat.pow_le_pow_left (i p q) c).trans ?_⟩
    rw [pow_mul,mul_pow]

theorem input_poly : Poly fun _ q => input q := by
  unfold input
  exact ((Poly.cols.pow 8).add (.const 1)).add (.pow 13 .cols)

theorem program_poly {f : ℕ → ℕ → ℕ} (hf : Poly f) (P : Code k s) :
    Poly fun p q => program p q (f p q) P := by
  induction P with
  | one => exact .const _
  | aux => exact hf
  | add _ _ h i => exact .add (.add h i) (.const _)
  | scale _ _ h => exact .add (.const _) h
  | pos _ h => exact h
  | mul _ h => exact .add (.add hf h) .cols
  | trans _ h => exact .add (.add hf h) .rows

theorem low : Poly (fun _ q => descent W J H q) := by
  unfold descent
  repeat' first | exact Poly.cols | apply Poly.const | apply Poly.add | apply Poly.mul

end RegularCapacity.Width
end

/-!
# Uniform arithmetic heights for a fixed program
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

variable {F : ℕ → ℕ → ℕ}

theorem Poly.gram (hf : Poly F) : Poly fun p q => bits q (F p q) := by
  unfold bits
  exact .mul (.add (.mul .cols (.const _)) (.mul (.add hf (.const _)) (.const _))) .cols

theorem Poly.capacity (hf : Poly F) (d : ℕ) :
    Poly fun p q => Width.capacity q (F p q) d := by
  have hx : Poly (fun p q => Width.fixed q (F p q) d) :=
    .add (.add hf (.mul (.const _) (.add .cols (.const _)))) (.const _)
  have hz := (hx.add hx).gram
  have h₁ : Poly (fun p q => factor q (Width.fixed q (F p q) d)) :=
    .add hx (.add hx (.add (.add hx hz) .cols))
  exact .mul (.mul (.const _) (.pow 3 .cols)) (.add (.mul (.const _) h₁) (.const _))

theorem Poly.rounding (hf : Poly F) (d : ℕ) :
    Poly fun p q => testBits p q (work q (F p q) d) := by
  have hh : Poly (fun p q => Width.height q (F p q) d) :=
    .add hf (.mul (.add .cols (.const _)) (hf.capacity d))
  have hr : Poly (fun p q => rateBits q (F p q) d) :=
    .add (.const _) (.mul (.const _) (.add (.add .cols hf) (.const _)))
  have hw := ((hf.add hh).add hr).add (hf.add hf).gram
  exact .mul (.const _) (.add (.add (.add .rows .cols) hw) (.const _))

def repairBase (s : Routine k) (q : ℕ) := input q + 4 + s.r + s.H + s.W + q

def repairBits (s : Routine k) (p q : ℕ) :=
  let t := repairBase s q
  16*(t + s.J*q^2*(2*t+2) + p+q+1)

def roundBase (s : Routine k) (q : ℕ) :=
  input q + q^3 + 1 + q^3 + descent s.W s.J s.H q + s.V + (2+(s.U+0+1))

theorem repair_poly (s : Routine k) : Poly (repairBits s) := by
  have h : Poly (fun _ q => repairBase s q) :=
    .add (.add (.add (.add (.add input_poly (.const _)) (.const _)) (.const _)) (.const _)) .cols
  have h₁ := (Poly.const s.J).mul (.pow 2 .cols)
  have h₂ := h₁.mul (((Poly.const 2).mul h).add (.const 2))
  exact .mul (.const _) (.add (.add (.add (.add h h₂) .rows) .cols) (.const _))

theorem round_poly (s : Routine k) : Poly (fun _ q => roundBase s q) :=
  .add (.add (.add (.add (.add (.add input_poly (.pow 3 .cols)) (.const _)) (.pow 3 .cols))
    low) (.const _)) (.const _)

end RegularCapacity.Width
end
