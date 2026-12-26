import RegularCapacity.Register.Stage

/-!
# Finite decoding from individual bit registers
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
open Bits
variable {T : Bits.Table m} {l : Ω → Bits.Word m}

def Digits (A : Bank Ω) (l : Ω → Bits.Word m) :=
  ∀ i, flag (fun ω => l ω i = true) ∈ A

theorem mismatches (h : Digits A l) (v : Bits.Word m) :
    Flags A 3 (fun ω => Finset.univ.filter fun i => l ω i ≠ v i) := by
  intro i
  have hh : Test A 1 (fun ω => l ω i = true) :=
    Expr.read (h i) (flag_fits _)
  cases hv : v i
  · exact (hh.mono (by decide)).congr fun ω => by simp [hv]
  exact hh.neg.congr fun ω => by simp [hv]

theorem matches_word (h : Digits A l) (v : Bits.Word m) :
    Test A (m*(3+1)+1+1+3) (fun ω => l ω = v) := by
  refine ((mismatches h v).card.le (zero _)).congr fun ω => ?_
  have hi (n : ℕ) : (n:ℝ) ≤ 0 ↔ n = 0 := by norm_cast;omega
  simp only [hi,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter,Finset.mem_univ,true_and,not_not]
  exact funext_iff.symm

def lookupCost (m t : ℕ) := Fintype.card (Bits.Word m)*(m*(3+1)+1+1+3+(t+1)+1+2+1)+1

theorem lookup_cost (h : Digits A l) (ht : ∀ i, Fits t (T i:ℝ)) :
    Expr A (lookupCost m t) (fun ω => (T (number m (l ω)):ℝ)) := by
  have hh : Batch A (m*(3+1)+1+1+3+(t+1)+1+2)
      (fun ω v => if l ω = v then (T (number m v):ℝ) else 0) := by
    intro v
    exact ((matches_word h v).ite (.literal (ht (number m v))) (zero _)).congr fun ω => by
      by_cases hv : l ω = v <;> simp [hv]
  exact hh.total.congr fun ω => by simp

theorem table_width (T : Bits.Table m) : ∃ t, ∀ i, Fits t (T i:ℝ) := by
  obtain ⟨t,ht⟩ := rationals T
  exact ⟨t,fun i => ht.get i⟩

end RegularCapacity.Register
end

/-!
# The only input registers are clamped integers and individual coin flips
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
open Bits
variable {T : Bits.Table m} {l : Ω → Bits.Word m}

abbrev Input (m k p q : ℕ) := Answers p q × Coins m k p q

def label (ω : Input m k p q) : (s : Side) → Fin k → Fin (dim p q s) → Bits.Word m
  | .row => ω.2.1
  | .col => ω.2.2

def readInt (i : Fin p) (j : Fin q) (ω : Input m k p q) : ℝ := clamp q (ω.1 i j)

def readBit (s : Side) (j : Fin k) (i : Fin (dim p q s)) (b : Fin m) :
    Wire (Input m k p q) := flag (fun ω => label ω s j i b = true)

def source (m k p q : ℕ) : Bank (Input m k p q) :=
  {x | (∃ i j, x = readInt i j) ∨ (∃ s j i b, x = readBit s j i b)}

theorem int_fits (i : Fin p) (j : Fin q) (ω : Input m k p q) :
    Fits (q^8+1) (readInt i j ω) := by
  apply Sized.integral
  intro _
  refine ⟨⟨_,rfl⟩,?_⟩
  have h : |readInt i j ω| ≤ ((q^8+1:ℕ):ℝ) := by
    unfold readInt
    exact_mod_cast clamp_bound q (ω.1 i j)
  exact h.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := q^8+1)).le)

theorem bounded_input (x : Wire (Input m k p q)) (hx : x ∈ source m k p q)
    (ω : Input m k p q) : Fits (q^8+1) (x ω) := by
  rcases hx with ⟨i,j,rfl⟩|⟨s,j,i,b,rfl⟩
  · exact int_fits _ _ _
  exact (flag_fits _ _).mono (Nat.zero_le _)

def normalizeCost (q : ℕ) := (q^8+1+1)+(q^13+1)+2

theorem normalize (m k p q : ℕ) :
    ArrayCost (source m k p q) (normalizeCost q) (fun ω => observed ω.1) := by
  intro i j
  have h : Expr (source m k p q) (q^8+1+1) (readInt i j) :=
    .read (Or.inl ⟨i,j,rfl⟩) (int_fits _ _)
  exact h.div (.literal ((Width.nat (denom q)).mono (denom_size q).2))

theorem decoded (ht : ∀ i, Fits t (T i:ℝ)) (s : Side) (j : Fin k) :
    Batch (source m k p q) (lookupCost m t) (fun ω => seed (Bits.tape T ω.2) s j) := by
  intro i
  have hd : Digits (source m k p q) (fun ω => label ω s j i) :=
    fun b => Or.inr ⟨s,j,i,b,rfl⟩
  cases s <;> exact lookup_cost hd ht

end RegularCapacity.Register
end

/-!
# An end-to-end polynomial bound for rational straight-line programs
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
open Bits
variable {T : Bits.Table m} {l : Ω → Bits.Word m}

theorem compile (s : Routine k) (T : Bits.Table m) (p q t : ℕ)
    (ht : ∀ i, Fits u (T i:ℝ)) (hm : normalizeCost q ≤ t+1) (hl : lookupCost m u ≤ t+1)
    (hs : ∀ Y : Answers p q, ∀ ω, Trace t s T Y ω) :
    ∃ B, Run (source m k p q) (coreCost s p q t) B ∧
      All B (fun ω => Bits.run T s ω.2 ω.1) :=
  core (Ω := Input m k p q) (p := p) (q := q) (t := t) (A := source m k p q)
    (U := fun ω => observed ω.1) (E := fun ω => Bits.tape T ω.2) s ((normalize m k p q).mono hm)
    (fun l j => (decoded (p := p) (q := q) (k := k) (T := T) ht l j).mono hl)
    (fun ω => (hs ω.1 ω.2).2.2.2)

theorem normalize_poly : Poly fun _ q => normalizeCost q :=
  .add (.add (.add (.add (.pow 8 .cols) (.const _)) (.const _))
    (.add (.pow 13 .cols) (.const _))) (.const _)

def Cost (s : Routine k) (T : Bits.Table m) :=
  ∃ c r : ℕ, ∀ p q, ∃ B, Run (source m k p q) (c*(p+q+1)^r) B ∧
    All B (fun ω => Bits.run T s ω.2 ω.1)

theorem polynomial (s : Routine k) (T : Bits.Table m) : Cost s T := by
  obtain ⟨u,hu⟩ := table_width T
  obtain ⟨n,hn⟩ := Width.seed_size T
  let h (p q : ℕ) := Width.register s n p q + normalizeCost q + lookupCost m u
  have hh : Poly h := ((register_poly s n).add normalize_poly).add (.const _)
  obtain ⟨c,r,hr⟩ := (core_poly hh s).bound
  refine ⟨c,r,fun p q => ?_⟩
  have ht (Y : Answers p q) (ω : Coins m k p q) : Trace (h p q) s T Y ω :=
    trace_height s T hn Y ω (by unfold h;omega)
  obtain ⟨B,hB,hg⟩ := compile s T p q (h p q) hu (by unfold h;omega) (by unfold h;omega) ht
  exact ⟨B,hB.relax (hr p q),hg⟩

def RegularLoad (a : ℝ) :=
  0 < a ∧ ∃ b > 0, ∀ ε > 0, ∃ m k, ∃ T : Bits.Table m, ∃ s : Routine k,
    Cost s T ∧ ∃ L, ∃ F : Extension.Inputs k, Extension.Regular L F ∧
      (∀ᶠ w in bitsHigh m k a, Solves b T s w.2) ∧
      (∀ᶠ w in Readout.typical k a, Follows b ε T s F w.2)

theorem regular_iff : RegularLoad a ↔ Achieves a := by
  constructor
  · rintro ⟨ha,c,hc,h⟩
    refine ⟨ha,c,hc,fun ε he => ?_⟩
    obtain ⟨m,k,T,s,_,hl⟩ := h ε he
    exact ⟨m,k,T,s,hl⟩
  rintro ⟨ha,c,hc,h⟩
  refine ⟨ha,c,hc,fun ε he => ?_⟩
  obtain ⟨m,k,T,s,hl⟩ := h ε he
  exact ⟨m,k,T,s,Register.polynomial s T,hl⟩

theorem below (ha : 0 < a) (h : a < Canonical.value) : RegularLoad a :=
  regular_iff.mpr (Bits.below ha h)

theorem equality : sSup {a | RegularLoad a} = Canonical.value := by
  simp only [regular_iff]
  exact Bits.capacity

end RegularCapacity.Register
end
