import RegularCapacity.Width.Common

/-!
# Division, floor and matrix products
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}

theorem Fits.inv (ha : Fits t a) : Fits t a⁻¹ := by
  by_cases h : a = 0
  · rw [h,_root_.inv_zero];exact zeros _ _
  obtain ⟨e,he,hb,hw⟩ := ha
  obtain ⟨⟨z,hz⟩,hi⟩ := hw ()
  have hp : z ≠ 0 := by
    intro hz'
    rw [hz',Int.cast_zero] at hz
    exact (mul_ne_zero h (by positivity)) hz
  have heq : (z.natAbs:ℝ) = |a * e| := by
    rw [hz,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  refine ⟨z.natAbs,Int.natAbs_pos.mpr hp,heq.le.trans hi,fun _ => ?_⟩
  rw [heq]
  rcases le_total 0 (a*e) with h₀|h₀
  · rw [abs_of_nonneg h₀,inv_mul_cancel_left₀ h,Nat.abs_cast]
    exact ⟨⟨e,by simp⟩,hb⟩
  rw [abs_of_nonpos h₀,mul_neg,inv_mul_cancel_left₀ h,abs_neg,Nat.abs_cast]
  exact ⟨⟨-(e:ℤ),by simp⟩,hb⟩

theorem Fits.div (ha : Fits t a) (hb : Fits u b) : Fits (t+u) (a/b) := by
  rw [div_eq_mul_inv];exact ha.mul hb.inv

theorem Sized.bound (hf : Sized t f) (i : ι) : |f i| ≤ 2^t := by
  obtain ⟨D,hD,_,hh⟩ := hf
  have hb := (hh i).2
  rw [abs_mul,Nat.abs_cast] at hb
  exact (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hD : (1:ℝ) ≤ D)).trans hb

theorem Sized.floor (hf : Sized t f) : Sized (t+1) (fun i => (⌊f i⌋:ℝ)) := by
  apply Sized.integral
  intro i
  refine ⟨⟨_,rfl⟩,?_⟩
  have h := abs_le.mp (hf.bound i)
  rw [pow_succ]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (f i),one_pow t],
    by linarith [Int.floor_le (f i),one_pow t]⟩

theorem MatrixSize.transpose (h : MatrixSize t A) : MatrixSize t Aᵀ :=
  Sized.index h Prod.swap

theorem MatrixSize.row (h : MatrixSize t A) (i : Fin p) : Sized t (A i) :=
  Sized.index h (fun j => (i,j))

theorem MatrixSize.mv (h : MatrixSize t A) (hx : Sized u x) :
    Sized (t+u+q) (A *ᵥ x) := by
  simpa only [Fintype.card_fin] using!
    ((Sized.mul h (hx.index Prod.snd)).sum (fun i j => (i,j)))

theorem MatrixSize.round (h : MatrixSize t A) (hd : Fits u (D:ℝ)) :
    MatrixSize (t+u+1+u) (rounded D A) := by
  have hi := (Sized.mul h (hd.repeat _)).floor.mul (hd.inv.repeat _)
  simp only [MatrixSize,rounded,of_apply,roundDown,div_eq_mul_inv]
  simpa only [mul_comm] using! hi

end RegularCapacity.Width
end

/-!
# Heights of all projection entries, including singular elimination steps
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

theorem shared (hA : MatrixSize t A) (hx : Sized u x) :
    ∃ D : ℕ, 0 < D ∧ OnGrid D (2^(t+u)) x ∧ ∀ i, OnGrid D (2^(t+u)) (A i) := by
  obtain ⟨D,hD,_,ha,hy⟩ := joint hA hx
  refine ⟨D,hD,⟨fun i => (hy i).1,fun i => ?_⟩,fun i => ⟨fun j => (ha (i,j)).1,fun j => ?_⟩⟩
  · push_cast;exact (hy i).2
  push_cast;exact (ha (i,j)).2

theorem pivot_size (hA : MatrixSize t A) (hx : Sized u x)
    (S : Finset (Fin q)) (R : Finset (Fin p)) (n : ℕ) :
    MatrixSize (bits q (t+u)) (eliminate S ((tests A x R).drop n)) := by
  obtain ⟨D,hD,hy,ha⟩ := shared hA hx
  obtain ⟨e,he,hb,hz⟩ := all_pivots hD hy ha S R n
  have hh : (e:ℝ) ≤ 2^bits q (t+u) := by exact_mod_cast hb
  refine ⟨e,he,hh,fun ij => ?_⟩
  obtain ⟨z,h₁,h₂⟩ := hz ij.1 ij.2
  refine ⟨⟨z,h₂⟩,?_⟩
  rw [h₂]
  exact (show |(z:ℝ)| ≤ e by exact_mod_cast h₁).trans hh

theorem move_size (hA : MatrixSize t A) (hx : Sized u x)
    (S : Finset (Fin q)) (R : Finset (Fin p)) (w : Vec p) (η β M : ℝ) (y : Vec q) :
    Sized (bits q (t+u)) (Color.direction A x S R w η β M y) := by
  obtain ⟨D,hD,hy,ha⟩ := shared hA hx
  obtain ⟨e,he,hb,hg,hi⟩ := step_bound hD hy ha S R w η β M y
  have hh : (e:ℝ) ≤ 2^bits q (t+u) := by exact_mod_cast hb
  refine ⟨e,he,hh,fun i => ⟨hg i,?_⟩⟩
  rw [abs_mul,Nat.abs_cast]
  exact (mul_le_of_le_one_left (by positivity) (hi i)).trans hh

theorem pivot_work {P : Square q} (hP : MatrixSize t P) (hx : Sized u x) :
    let v := P *ᵥ x
    let e := energy v
    let b := t+u+q
    Sized b v ∧ Fits (b+b+q) e ∧ Sized (b+b+b+q) (fun j => v j / e) := by
  dsimp only
  have hv := hP.mv hx
  have he : Fits (t+u+q+(t+u+q)+q) (energy (P *ᵥ x)) := by
    rw [energy_dot]
    simpa only [Fintype.card_fin] using! hv.dot hv
  refine ⟨hv,he,?_⟩
  simpa only [div_eq_mul_inv,add_assoc] using! hv.mul (he.inv.repeat _)

end RegularCapacity.Width
end

/-!
# Additive growth per update, with arbitrary sign and protection choices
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

def factor (q t : ℕ) := t+(t+(t+bits q (t+t)+q))
def growth (q t : ℕ) := 3*factor q t+2

theorem penalties (hA : MatrixSize t A) (hh : Fits t h) (he : Fits t η)
    (hv : Sized (bits q (t+t)) v) :
    Sized (growth q t) (fun i => Color.penalty (h*(η*(A i ⬝ᵥ v)))) := by
  have hi : Sized (factor q t) (fun i => h*(η*(A i ⬝ᵥ v))) :=
    ((hA.mv hv).scale he).scale hh
  have hm := ((ones _ 0).sub hi).add (hi.mul hi)
  simp only [Color.penalty,sq]
  exact hm.mono (by unfold growth;omega)

theorem update (hA : MatrixSize t A) (hx : Sized t x) (hh : Fits t h) (he : Fits t η)
    (z : Vec q) (k β M D : ℝ) (s : Vec q × Vec p) (hy : Sized u s.1) (hw : Sized u s.2) :
    let s' := advance A x z h k η β M D s
    Sized (u+growth q t) s'.1 ∧ Sized (u+growth q t) s'.2 := by
  unfold advance
  dsimp only
  split
  · have hv := move_size hA hx (active h s.1) (Color.guard A z s.1 D) s.2 η β M s.1
    exact ⟨(hy.add (hv.scale hh)).mono (by unfold growth factor;omega),
      hw.mul (penalties hA hh he hv)⟩
  exact ⟨hy.mono (Nat.le_add_right _ _),hw.mono (Nat.le_add_right _ _)⟩

theorem run_size (hA : MatrixSize t A) (hx : Sized t x) (hh : Fits t h) (he : Fits t η)
    (hz : Sized u z) (k β M D : ℝ) (n : ℕ) :
    let s := Color.run A x z h k η β M D n
    Sized (u+n*growth q t) s.1 ∧ Sized (u+n*growth q t) s.2 := by
  induction n with
  | zero =>
    simp only [zero_mul,add_zero,Color.run,Function.iterate_zero,id_eq]
    exact ⟨hz,ones _ _⟩
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    unfold Color.run
    rw [Function.iterate_succ_apply']
    exact update hA hx hh he z k β M D _ ih.1 ih.2

end RegularCapacity.Width
end
