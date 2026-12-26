import RegularCapacity.Register.Adjust

/-!
# Bounded iteration with a fixed copy of the starting point
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}
variable {f g : Ω → ι → ℝ} {U : Ω → Extension.Mat p q}
  {X Y Z V : Ω → Vec q} {W : Ω → Vec p} {P : Ω → Square q}
open scoped Classical
variable {F G : Ω → Prop}
variable {S : Ω → Finset (Fin q)} {R : Ω → Finset (Fin p)}
  {b η β M h D : Wire Ω}
variable {w : Ω → Vec q × Vec p}
variable {c g : ℝ}

def innerCost (p q t : ℕ) := p + steps q * advanceCost p q t

def iter (U : Ω → Extension.Mat p q) (X Z : Ω → Vec q) (c g : ℝ) (d j n : ℕ) (ω : Ω) :=
  Color.run (U ω) (X ω) (Z ω) (1/q) (width q j) (coeff g j d) (rate q j d)
    (c*q) (guardLevel c g j d) n

theorem stage_cost [Nonempty Ω] (ha : Have A U) (hx : All A X) (hz : All A Z)
    (hs : ∀ ω, Stages t (U ω) (X ω) c g d) (hj : j ≤ q)
    (he : ∀ ω, Z ω = walk (U ω) (X ω) c g d j) :
    ∃ B, Run A (innerCost p q t) B ∧ All B (fun ω => stage (U ω) (X ω) c g d j (Z ω)) := by
  have hA (ω : Ω) := (hs ω).1
  have hX (ω : Ω) := (hs ω).2.1
  have hb (ω : Ω) (n : ℕ) (hn : n ≤ steps q) := (hs ω).2.2.2.2.2 j hj n hn
  have hu (ω : Ω) : Sized t (Z ω) := (he ω).symm ▸ (hb ω 0 (Nat.zero_le _)).1
  have h₁ : Batch A 1 (fun _ => (1 : Vec p)) := fun _ => one A
  obtain ⟨B,hB,hW⟩ := h₁.save_vec
  let ready (i : ℕ) (C : Bank Ω) :=
    All C (fun ω => (iter U X Z c g d j i ω).1) ∧ All C (fun ω => (iter U X Z c g d j i ω).2)
  have hi : ready 0 B := ⟨hz.extend hB.subset,hW⟩
  have hloop : ∀ i < steps q, ∀ C, B ⊆ C → ready i C →
      ∃ D, Run C (advanceCost p q t) D ∧ ready (i+1) D := by
    intro i hn C hC h
    have hsub := hB.subset.trans hC
    have hY (ω : Ω) : Sized t (iter U X Z c g d j i ω).1 := by
      unfold iter;rw [he];exact (hb ω i hn.le).2.1
    have hV (ω : Ω) : Sized t (iter U X Z c g d j i ω).2 := by
      unfold iter;rw [he];exact (hb ω i hn.le).2.2.1
    obtain ⟨ω⟩ := (inferInstance : Nonempty Ω)
    obtain ⟨_,_,_,ht,hk,hη,hβ,hm,hD,_⟩ := hb ω i hn.le
    have hr := advance_code ((ha.extend hsub).read hA) ((hx.extend hsub).read hX)
        ((hz.extend hsub).read hu) (h.1.read hY) (h.2.read hV)
        (.literal ht) (.literal hk) (.literal hη) (.literal hβ) (.literal hm) (.literal hD) hA hX
    simpa only [ready,iter,single,Color.run,Function.iterate_succ_apply'] using! hr
  obtain ⟨C,hC,hg⟩ := Run.loop hi (steps q) (advanceCost p q t) hloop
  exact ⟨C,by simpa only [mul_one,innerCost] using hB.then_do hC,hg.1⟩

end RegularCapacity.Register
end

/-!
# All stages and the final sign snap
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}
variable {f g : Ω → ι → ℝ} {U : Ω → Extension.Mat p q}
  {X Y Z V : Ω → Vec q} {W : Ω → Vec p} {P : Ω → Square q}
open scoped Classical
variable {F G : Ω → Prop}
variable {S : Ω → Finset (Fin q)} {R : Ω → Finset (Fin p)}
  {b η β M h D : Wire Ω}
variable {w : Ω → Vec q × Vec p}
variable {c g : ℝ}

def finishCost (p q t : ℕ) := q * innerCost p q t + q*(t+1+5)

theorem finish_poly {f : ℕ → ℕ → ℕ} (hf : Poly f) :
    Poly fun p q => finishCost p q (f p q) := by
  have hi := Poly.rows.add (((Poly.const 33).mul (.pow 3 .cols)).mul (poly_advance hf))
  exact .add (.mul .cols hi) (.mul .cols (.add (.add hf (.const _)) (.const _)))

theorem finish_code [Nonempty Ω] (ha : Have A U) (hx : All A X)
    (hs : ∀ ω, Stages t (U ω) (X ω) c g d) :
    ∃ B, Run A (finishCost p q t) B ∧
      All B (fun ω => finish (U ω) (X ω) c g d) := by
  let start (j : ℕ) (ω : Ω) := walk (U ω) (X ω) c g d j
  let ready (j : ℕ) (B : Bank Ω) := All B (start j)
  have hi : ready 0 A := hx
  have hw : ∀ j < q, ∀ B, A ⊆ B → ready j B →
      ∃ C, Run B (innerCost p q t) C ∧ ready (j+1) C := by
    intro j hj B hB h
    by_cases hh : 32 ≤ width q j
    · obtain ⟨C,hC,hg⟩ := stage_cost (ha.extend hB) (hx.extend hB)
        (show All B (start j) from h) hs hj.le (fun _ => rfl)
      refine ⟨C,hC,?_⟩
      simpa only [ready,start,walk,ite_eq_left hh] using! hg
    exact ⟨B,Run.nil.relax (Nat.zero_le _),by
      simpa only [ready,start,walk,ite_eq_right hh] using! h⟩
  obtain ⟨B,hB,h⟩ := Run.loop hi q (innerCost p q t) hw
  have hn (ω : Ω) : Sized t (start q ω) :=
    ((hs ω).2.2.2.2.2 q le_rfl 0 (Nat.zero_le _)).1
  obtain ⟨C,hC,hg⟩ := (All.read h hn).sign.save_vec
  exact ⟨C,hB.then_do hC,hg⟩

def roundCost (p q t : ℕ) := p*q*(t+1+(q^3+1)+1+1+(q^3+1)+2)

theorem rounding (ha : ArrayCost A (t+1) U) :
    ∃ B, Run A (roundCost p q t) B ∧ Have B (fun ω => rounded (q^3) (U ω)) := by
  have hr := nat A (q^3)
  have hh : ArrayCost A (t+1+(q^3+1)+1+1+(q^3+1)+2)
      (fun ω => rounded (q^3) (U ω)) := fun i j => ((ha i j).mul hr).floor.div hr
  exact hh.save

theorem round_poly {f : ℕ → ℕ → ℕ} (hf : Poly f) :
    Poly fun p q => roundCost p q (f p q) := by
  have h := ((Poly.cols.pow 3).add (.const 1))
  have hh := ((((hf.add (.const 1)).add h).add (.const 1)).add (.const 1)).add h
  exact .mul (.mul .rows .cols) (.add hh (.const _))

end RegularCapacity.Register
end

/-!
# Composing the assignment traces of all three phases
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}
variable {f g : Ω → ι → ℝ} {U : Ω → Extension.Mat p q}
  {X Y Z V : Ω → Vec q} {W : Ω → Vec p} {P : Ω → Square q}
open scoped Classical
variable {F G : Ω → Prop}
variable {S : Ω → Finset (Fin q)} {R : Ω → Finset (Fin p)}
  {b η β M h D : Wire Ω}
variable {w : Ω → Vec q × Vec p}
variable {c g : ℝ}
open Readout Precision
variable {E : Ω → Tape k p q}

def coreCost (s : Routine k) (p q t : ℕ) :=
  q*(initial p q (t+1) s.program+5) + repairCost s p q t +
    roundCost p q t + finishCost p q t

theorem core_poly {f : ℕ → ℕ → ℕ} (hf : Poly f) (s : Routine k) :
    Poly fun p q => coreCost s p q (f p q) := by
  have hi := Poly.cols.mul ((initial_poly (hf.add (.const 1)) s.program).add (.const 5))
  exact .add (.add (.add hi (Register.repair_poly hf s)) (Register.round_poly hf))
    (finish_poly hf)

def Safe (s : Routine k) (t : ℕ) (U : Ω → Extension.Mat p q) (E : Ω → Tape k p q) :=
  ∀ ω, let v := roundedSigns s.program (E ω) (U ω)
       let z := shift s.r s.H s.W s.J (U ω) v
       Correction t s (U ω) v ∧ Stages t (rounded (q^3) (U ω)) z s.V (2*(s.U+1)) s.d

theorem core [Nonempty Ω] (s : Routine k) (ha : ArrayCost A (t+1) U)
    (he : ∀ l j, Batch A (t+1) (fun ω => seed (E ω) l j)) (hs : Safe s t U E) :
    ∃ B, Run A (coreCost s p q t) B ∧ All B (fun ω => s.compute (U ω) (E ω)) := by
  obtain ⟨B,hB,hv⟩ := sign_init ha he s.program
  obtain ⟨C,hC,hz⟩ := correct s (ha.extend hB.subset) hv
    (fun _ => Width.sign _) (fun ω => (hs ω).1)
  have hr := hB.then_do hC
  obtain ⟨D,hD,hm⟩ := rounding (ha.extend hr.subset)
  obtain ⟨J,hJ,hy⟩ := finish_code hm (hz.extend hD.subset)
    (c := s.V) (g := 2*(s.U+1)) (d := s.d) (t := t) (fun ω => (hs ω).2)
  exact ⟨J,(hr.then_do hD).then_do hJ,hy⟩

end RegularCapacity.Register
end
