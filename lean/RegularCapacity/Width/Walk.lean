import RegularCapacity.Width.Inverse

/-!
# All stages, including the internal weights and intermediate steps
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

theorem Fits.pow (ha : Fits t a) (n : ℕ) : Fits (n*t) (a^n) := by
  induction n with
  | zero => rw [pow_zero];exact ones _ _
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact ih.mul ha

theorem one : Fits 0 1 := ones _ _
theorem two : Fits 2 2 := by simpa using nat 2
theorem four : Fits 4 4 := by simpa using nat 4

def fixed (q t d : ℕ) := t+2*(q+d)+1

theorem stage_coeff (hC : Fits t C) (hj : j ≤ q) :
    Fits (fixed q t d) (coeff C j d) := by
  exact ((two.pow (max j d)).div hC).mono (by unfold fixed;omega)

def capacity (q t d : ℕ) := steps q * growth q (fixed q t d)

theorem stage_size (hA : MatrixSize t A) (hx : Sized t x) (hC : Fits t C)
    (hz : Sized u z) (B : ℝ) (hj : j ≤ q) (d : ℕ) :
    Sized (u+capacity q t d) (stage A x B C d j z) := by
  have ht : t ≤ fixed q t d := by unfold fixed;omega
  have hh : Fits (fixed q t d) (1/(q:ℝ)) :=
    (one.div (nat q)).mono (by unfold fixed;omega)
  exact (run_size (Sized.mono hA ht) (hx.mono ht) hh (stage_coeff hC hj)
    hz _ _ _ _ _).1

theorem walk_size (hA : MatrixSize t A) (hx : Sized t x) (hC : Fits t C)
    (B : ℝ) (d : ℕ) (hj : j ≤ q) :
    Sized (t+j*capacity q t d) (walk A x B C d j) := by
  induction j with
  | zero => simpa only [walk,zero_mul,add_zero] using hx
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,walk]
    split
    · exact stage_size hA hx hC (ih (by omega)) B (by omega) d
    exact (ih (by omega)).mono (Nat.le_add_right _ _)

def height (q t d : ℕ) := t+(q+1)*capacity q t d

theorem all_weights (hA : MatrixSize t A) (hx : Sized t x) (hC : Fits t C)
    (B : ℝ) (d : ℕ) (hj : j ≤ q) (hn : n ≤ steps q) :
    let z := walk A x B C d j
    let s := Color.run A x z (1/q) (width q j) (coeff C j d) (rate q j d)
      (B*q) (guardLevel B C j d) n
    Sized (height q t d) s.1 ∧ Sized (height q t d) s.2 := by
  have ht : t ≤ fixed q t d := by unfold fixed;omega
  have hh : Fits (fixed q t d) (1/(q:ℝ)) :=
    (one.div (nat q)).mono (by unfold fixed;omega)
  have hs := run_size (A := A) (Sized.mono hA ht) (hx.mono ht) hh
    (stage_coeff (d := d) hC hj) (walk_size hA hx hC B d hj)
    (width q j) (rate q j d) (B*q) (guardLevel B C j d) n
  have hu : t+j*capacity q t d+n*growth q (fixed q t d) ≤ height q t d := by
    rw [height,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      (Nat.mul_le_mul_right _ hn)
  exact ⟨hs.1.mono hu,hs.2.mono hu⟩

end RegularCapacity.Width
end

/-!
# Height of every scalar in the direction tests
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

theorem Sized.energy (hf : Sized t f) [Fintype ι] : Fits (t+t+Fintype.card ι) (Spectral.energy f) := by
  rw [energy_dot];exact hf.dot hf

theorem Sized.sq (hf : Sized t f) : Sized (t+t) (fun i => f i ^ 2) := by
  simp only [_root_.sq];exact hf.mul hf

theorem Sized.cost (hw : Sized t w) (hm : Fits t M) :
    Fits (t+(t+p)+1) (potential M w) := by
  simpa only [Fintype.card_fin] using! hm.add hw.total

def testBits (p q t : ℕ) := 12*(p+q+t+1)

theorem tests_small (ha : MatrixSize t A) (hy : Sized t y) (hz : Sized t z)
    (hw : Sized t w) (hv : Sized t v) (he : Fits t η) (hb : Fits t β) (hm : Fits t M) :
    let e := testBits p q t
    Sized e (A *ᵥ (y-z)) ∧
    Fits e (curve A w η v) ∧
    Fits e (β * potential M w * (energy v - 1/16)) ∧
    Fits e (-slope A w η v) ∧
    Fits e (2*β*potential M w*(y ⬝ᵥ v)) := by
  have h₁ := (ha.mv hv).scale he
  have h₂ := (hw.mul h₁).total
  have h₃ := (hw.mul h₁.sq).total
  have h₄ := hw.cost hm
  have h₅ : Fits 8 (1/16) := by
    convert one.div (two.pow 4) using 1
    norm_num
  have h₆ := (hb.mul h₄).mul (hv.energy.sub h₅)
  have h₇ := ((two.mul hb).mul h₄).mul (hy.dot hv)
  simp only [Fintype.card_fin] at h₂ h₃ h₆ h₇
  exact ⟨(ha.mv (hy.sub hz)).mono (by unfold testBits;omega),
    h₃.mono (by unfold testBits;omega),h₆.mono (by unfold testBits;omega),
    h₂.neg.mono (by unfold testBits;omega),h₇.mono (by unfold testBits;omega)⟩

end RegularCapacity.Width
end

/-!
# Bit bounds for the stage parameters and the common comparison budget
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

def rateBits (q t d : ℕ) := 60+10*(q+t+d)

theorem rates (hB : Fits t B) (hC : Fits t C) (hj : j ≤ q) (d : ℕ) :
    let e := rateBits q t d
    Fits e (1/(q:ℝ)) ∧ Fits e (width q j) ∧ Fits e (coeff C j d) ∧
    Fits e (rate q j d) ∧ Fits e (B*q) ∧ Fits e (guardLevel B C j d) := by
  have h₁ : Fits 16 16 := by simpa using nat 16
  have h₂ : Fits 32 32 := by simpa using nat 32
  have hl := (h₁.add (h₂.mul hB)).add four
  have ht := (nat j).add one
  have he := stage_coeff (d := d) hC hj
  refine ⟨(one.div (nat q)).mono ?_,((nat q).div (four.pow j)).mono ?_,he.mono ?_,
    ((((h₁.mul ht).mul (four.pow (max j d))).div (nat q))).mono ?_,
    (hB.mul (nat q)).mono ?_,((hl.mul ht).div he).mono ?_⟩ <;>
    simp only [rateBits,Width.fixed] <;> omega

theorem column_size (hA : MatrixSize t A) (hx : Sized u x)
    (S : Finset (Fin q)) (R : Finset (Fin p)) (j : Fin q) :
    Sized (bits q (t+u)) (project A x S R (Color.unit j)) := by
  have hm := pivot_size hA hx S R 0
  simpa only [MatrixSize,List.drop_zero,eliminate_eq,Minor.columns,of_apply] using!
    Sized.index hm (fun i : Fin q => (i,j))

def work (q t d : ℕ) := t + Width.height q t d + rateBits q t d + bits q (t+t)

theorem tests_per_step (hA : MatrixSize t A) (hx : Sized t x)
    (hB : Fits t B) (hC : Fits t C) (hj : j ≤ q) (hn : n ≤ steps q) (d : ℕ)
    (S : Finset (Fin q)) (R : Finset (Fin p)) (i : Fin q) :
    let z := walk A x B C d j
    let s := Color.run A x z (1/q) (width q j) (coeff C j d) (rate q j d)
      (B*q) (guardLevel B C j d) n
    let v := project A x S R (Color.unit i)
    let e := testBits p q (work q t d)
    Sized e (A *ᵥ (s.1-z)) ∧
    Fits e (curve A s.2 (coeff C j d) v) ∧
    Fits e (rate q j d * potential (B*q) s.2 * (energy v - 1/16)) ∧
    Fits e (-slope A s.2 (coeff C j d) v) ∧
    Fits e (2*rate q j d*potential (B*q) s.2*(s.1 ⬝ᵥ v)) := by
  have hs := all_weights hA hx hC B d hj hn
  have hr := rates hB hC hj d
  have hz := walk_size hA hx hC B d hj
  have hu : t+j*capacity q t d ≤ Width.height q t d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hv := column_size hA hx S R i
  have ht : t ≤ work q t d := by unfold work;omega
  have hw : Width.height q t d ≤ work q t d := by unfold work;omega
  have hb : rateBits q t d ≤ work q t d := by unfold work;omega
  exact tests_small (Sized.mono hA ht) (hs.1.mono hw) (hz.mono (hu.trans hw)) (hs.2.mono hw)
    (hv.mono (by unfold work;omega)) (hr.2.2.1.mono hb)
    (hr.2.2.2.1.mono hb) (hr.2.2.2.2.1.mono hb)

end RegularCapacity.Width
end
