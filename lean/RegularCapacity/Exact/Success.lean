import RegularCapacity.Exact.Cycle

/-!
# Capacity with an exact finite rational interpreter
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}
open MeasureTheory Filter Obstruction
open scoped Real
variable {s : Routine k} {T : Bits.Table m} {t : Table m} {a₀ b₁ ε : ℝ}

def Cost (s : Routine k) (t : Table m) :=
  ∃ c r : ℕ, ∀ p q, ∃ B, Register.Run (Register.source m k p q) (c*(p+q+1)^r) B ∧
    Register.All B (fun ω => real (fetch (solve s t ω.1 ω.2)))

theorem polynomial (s : Routine k) (t : Table m) : Cost s t := by
  let T : Bits.Table m := fun i => read t ((Bits.number m).symm i)
  have ht : ∀ w, read t w = T (Bits.number m w) := by simp [T]
  simpa only [Cost,Register.Cost,solve_eq ht] using! Register.polynomial s T

def Solves (b₁ : ℝ) (s : Routine k) (t : Table m) (z : Bits.InputPair m k p q) : Prop :=
  ∀ Y : Answers p q, Precision.Reads z.2 Y →
    ∀ i, b₁ ≤ (scaled q z.2 *ᵥ real (fetch (solve s t Y z.1))) i

def Follows (b₁ ε : ℝ) (s : Routine k) (t : Table m) (F : Extension.Inputs k)
    (z : Raw k p q) : Prop :=
  Solves b₁ s t (Bits.couple m z) ∧
    ∀ Y : Answers p q, Precision.Reads z.2 Y →
      gap (F p q z) (real (fetch (solve s t Y (Bits.coins m z.1)))) < ε*√(q:ℝ)

theorem solves_iff (ht : ∀ w, read t w = T (Bits.number m w)) (z : Bits.InputPair m k p q) :
    Solves b₁ s t z ↔ Bits.Solves b₁ T s z := by
  simp only [Solves,Bits.Solves,solve_eq ht]

theorem follows_iff (ht : ∀ w, read t w = T (Bits.number m w)) (F : Extension.Inputs k)
    (z : Raw k p q) : Follows b₁ ε s t F z ↔ Bits.Follows b₁ ε T s F z := by
  simp only [Follows,Bits.Follows,solves_iff ht,solve_eq ht]

end RegularCapacity.Exact
end

/-!
# Equality with both Brownian maxima and exclusion above the common threshold
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}
open MeasureTheory Filter Obstruction
open scoped Real
variable {s : Routine k} {T : Bits.Table m} {t : Table m} {a₀ b₁ ε : ℝ}

def Attains (a : ℝ) :=
  0 < a ∧ ∃ b > 0, ∀ ε > 0, ∃ m k, ∃ t : Table m, ∃ s : Routine k,
    Cost s t ∧ ∃ L, ∃ F : Extension.Inputs k, Extension.Regular L F ∧
      (∀ᶠ w in Bits.bitsHigh m k a, Solves b s t w.2) ∧
      (∀ᶠ w in typical k a, Follows b ε s t F w.2)

theorem attains_iff : Attains a₀ ↔ Bits.Achieves a₀ := by
  constructor
  · rintro ⟨ha,b,hb,h⟩
    refine ⟨ha,b,hb,fun ε he => ?_⟩
    obtain ⟨m,k,t,s,_,L,F,hF,hs,hg⟩ := h ε he
    let T : Bits.Table m := fun i => read t ((Bits.number m).symm i)
    have ht : ∀ w, read t w = T (Bits.number m w) := by simp [T]
    exact ⟨m,k,T,s,L,F,hF,hs.mono fun _ h₁ => (solves_iff ht _).mp h₁,
      hg.mono fun _ h₂ => (follows_iff ht _ _).mp h₂⟩
  rintro ⟨ha,b,hb,h⟩
  refine ⟨ha,b,hb,fun ε he => ?_⟩
  obtain ⟨m,k,T,s,L,F,hF,hs,hg⟩ := h ε he
  obtain ⟨t,ht⟩ := freeze T
  exact ⟨m,k,t,s,polynomial _ _,L,F,hF,hs.mono fun _ h₁ => (solves_iff ht _).mpr h₁,
    hg.mono fun _ h₂ => (follows_iff ht _ _).mpr h₂⟩

theorem below (ha : 0 < a₀) (h : a₀ < Canonical.value) : Attains a₀ :=
  attains_iff.mpr (Bits.below ha h)

theorem necessary (h : Attains a₀) : a₀ ≤ Canonical.value :=
  Action.necessary (attains_iff.mp h).nearby.witness

def value := sSup {a | Attains a}

theorem equality : value = Canonical.value := by
  simp only [value,attains_iff]
  exact Bits.capacity

theorem maximum :
    IsGreatest (Remaining.loads Canonical.past Canonical.Z) value ∧
    IsGreatest (SingleSplit.loads Canonical.law) value := by
  rw [equality];exact ⟨Canonical.maximum,SingleSplit.maximum Canonical.observations⟩

theorem sandwich (S : Set ℝ) (hl : ∀ a, Attains a → a ∈ S)
    (hu : ∀ a ∈ S, Witnessed.{0,0} Gaussian.design a) : sSup S = Canonical.value := by
  have hb : BddAbove S := ⟨Canonical.value,fun a h => Action.necessary (hu a h)⟩
  apply le_antisymm (Action.upper S hu)
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h Canonical.maximum.1.1)
  have hh := hl x (below ((le_max_right _ _).trans_lt hx) hx')
  exact (not_lt.mpr (le_csSup hb hh)) ((le_max_left _ _).trans_lt hx)

universe u v
theorem above (h : value < a₀) :
    ∃ b > 0, ∀ L : ℝ, ∃ d > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, Gaussian.design T.e →
      N ≤ T.e.n → |T.e.aspect-a₀| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  rw [equality] at h
  exact Action.exponential h

end RegularCapacity.Exact
end
