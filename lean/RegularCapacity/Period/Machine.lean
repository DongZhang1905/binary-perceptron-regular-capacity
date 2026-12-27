import RegularCapacity.Period.Transfer

/-!
# Rational evaluation with a fixed periodic schedule
-/
set_option autoImplicit false
section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
abbrev Schedule (w k m : ℕ) := Vector (Vector (Vector Bool m) k) w

def atPosition (U : Schedule w k m) (hw : 0 < w) (i : Fin n) (j : Fin k) (l : Fin m) : Bool :=
  (U[i.val % w]'(Nat.mod_lt _ hw))[j.val][l.val]

def supply (U : Schedule w k m) (hw : 0 < w) (p q : ℕ) : Bits.Coins m k p q :=
  (fun j i => atPosition U hw i j,fun j i => atPosition U hw i j)

def encode (u : Fin w ≃ Alphabet k m) : Schedule w k m :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn (u i j)

theorem supply_eq (u : Fin w ≃ Alphabet k m) (hw : 0 < w) (p q : ℕ) :
    supply (encode u) hw p q = fixed u hw p q := by
  ext j i l <;> simp [supply,encode,atPosition,fixed,block,cyclic]

structure Machine where
  period : ℕ
  inputs : ℕ
  digits : ℕ
  positive : 0 < period
  program : Routine inputs
  schedule : Schedule period inputs digits
  table : Exact.Table digits

def Machine.run (D : Machine) (Y : Answers p q) : Exact.Block q :=
  Exact.solve D.program D.table Y (supply D.schedule D.positive p q)

theorem Machine.signs (D : Machine) (Y : Answers p q) (i : Fin q) :
    Exact.fetch (D.run Y) i = 1 ∨ Exact.fetch (D.run Y) i = -1 :=
  Exact.always_signs _ _ _ _ _

def Machine.solves (D : Machine) (b : ℝ) (X : Extension.Mat p q) : Prop :=
  ∀ Y : Answers p q, Precision.Reads (raw X) Y → ∀ i,
    b ≤ (scaled q (raw X) *ᵥ Exact.real (Exact.fetch (D.run Y))) i

theorem implements (T : Bits.Table m) (u : Fin w ≃ Alphabet k m) (hw : 0 < w)
    (s : Routine k) : ∃ D : Machine, ∀ {p q} (X : Extension.Mat p q) (b : ℝ),
      D.solves b X ↔ Complete b s (tape u hw T) X := by
  obtain ⟨t,ht⟩ := Exact.freeze T
  refine ⟨⟨w,k,m,hw,s,encode u,t⟩,?_⟩
  intro p q X b
  simp only [Machine.solves,Machine.run,supply_eq,Exact.solve_eq ht]
  rfl

end RegularCapacity.Period
end

/-!
# Specializing a register program at an arbitrary fixed bit pattern
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Register
variable {Ω Ξ : Type} {A B : Bank Ω} {C : Bank Ξ} {x : Wire Ω} {t : ℕ}

def pull (f : Ξ → Ω) (A : Bank Ω) : Bank Ξ := (fun x : Wire Ω => x ∘ f) '' A

theorem restrict_expr (f : Ξ → Ω) (h : Expr A t x) : Expr (pull f A) t (x ∘ f) := by
  induction h with
  | read ha hf => exact .read ⟨_,ha,rfl⟩ (fun y => hf (f y))
  | literal h => exact .literal h
  | neg _ h => exact .neg h
  | inv _ h => exact .inv h
  | floor _ h => exact .floor h
  | add _ _ h g => exact .add h g
  | sub _ _ h g => exact .sub h g
  | mul _ _ h g => exact .mul h g
  | choose _ _ _ _ h i j l => exact .choose h i j l
  | mono _ hh h => exact h.mono hh

theorem restrict_run (f : Ξ → Ω) (h : Run A t B) (ha : pull f A ⊆ C) :
    ∃ D, Run C t D ∧ pull f B ⊆ D := by
  induction h with
  | nil => exact ⟨_,.nil,ha⟩
  | @store n l B x _ he ih =>
    obtain ⟨D,hD,hb⟩ := ih
    refine ⟨_,hD.store ((restrict_expr f he).extend hb),?_⟩
    rw [pull,image_insert_eq]
    exact insert_subset_insert hb
  | relax _ ht ih =>
    obtain ⟨D,hD,hb⟩ := ih
    exact ⟨D,hD.relax ht,hb⟩

def entries (p q : ℕ) : Bank (Answers p q) :=
  {x | (∃ i j, x = fun Y => (clamp q (Y i j):ℝ)) ∨ x = (fun _ => 0) ∨ x = (fun _ => 1)}

theorem fixed_source (ω : Bits.Coins m k p q) :
    pull (fun Y => (Y,ω)) (source m k p q) ⊆ entries p q := by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨i,j,rfl⟩|⟨s,j,i,b,rfl⟩
  · exact Or.inl ⟨i,j,rfl⟩
  let v := (match s with
    | .row => ω.1 j
    | .col => ω.2 j : Fin (dim p q s) → Bits.Word m)
  have he (Y : Answers p q) : label (Y,ω) s j = v := by cases s <;> rfl
  apply Or.inr
  by_cases h : v i b = true
  · exact Or.inr (by funext Y; simp [readBit,flag,he,h])
  exact Or.inl (by funext Y; simp [readBit,flag,he,h])

def Machine.Polynomial (D : Machine) :=
  ∃ c r : ℕ, ∀ p q, ∃ B, Run (entries p q) (c*(p+q+1)^r) B ∧
    All B (fun Y => Exact.real (Exact.fetch (D.run Y)))

theorem Machine.polynomial (D : Machine) : D.Polynomial := by
  obtain ⟨c,r,h⟩ := Exact.polynomial D.program D.table
  refine ⟨c,r,fun p q => ?_⟩
  obtain ⟨B,hB,hb⟩ := h p q
  obtain ⟨W,hW,hw⟩ := restrict_run _ hB (fixed_source (supply D.schedule D.positive p q))
  exact ⟨W,hW,fun i => hw ⟨_,hb i,rfl⟩⟩

end RegularCapacity.Period
end

/-!
# An executable deterministic procedure below the regular threshold
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
universe u
variable {σ : NNReal}

def Universal (D : Machine) (a b : ℝ) (σ : NNReal) : Prop :=
  ∀ {E : ℕ × ℕ → Type u} [∀ d, MeasurableSpace (E d)]
    {ν : ∀ d, Measure (E d)} [∀ d, IsProbabilityMeasure (ν d)]
    {G : ∀ d : ℕ × ℕ, E d → Extension.Mat d.1 d.2},
    (∀ d, SmallBall.Design (ν d) (G d) σ) →
      ∀ᶠ z in high (regime a) ν, D.solves b (G z.1 z.2)

theorem Universal.relax {D : Machine} {τ : NNReal} (h : Universal.{u} D a b τ)
    (ht : σ ≤ τ) : Universal.{u} D a b σ :=
  fun hg => h (fun d => Hybrids.widen (hg d) ht)

/-- The margin depends only on the load. The finite program may depend on the
uniform moment bound. It is chosen before the individual entry laws. -/
theorem deterministic (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ σ : NNReal, ∃ D : Machine, D.Polynomial ∧ Universal.{u} D a b σ := by
  obtain ⟨b,hb,hi⟩ := initializer ha h
  obtain ⟨r,hr,ht⟩ := SmallBall.floor_choice hb
  obtain ⟨V,hV,hp⟩ := RowTail.aspect_nat a
  refine ⟨1/r,by positivity,fun τ => ?_⟩
  let σ := max 1 τ
  have hσ : 1 ≤ σ := le_max_left _ _
  obtain ⟨A,hA,hK,hM⟩ := envelope a (SmallBall.bound (|a|+1) σ) (toleranceRadius a)
  obtain ⟨κ,hκ⟩ := SmallBall.constants (|a|+1) σ
  obtain ⟨C,hC,hc⟩ := RowTail.large σ
  let U := 2*(C+1)
  have hu : 2*((C:ℝ)+1) = U := by unfold U;push_cast;rfl
  have hc' : 0 < (C:ℝ) := by positivity
  obtain ⟨d,H,W,J,γ,hs⟩ := tune A hb zero_lt_one hκ.pos (SmallBall.rate_pos σ)
    hr ht hV hu hc'
  let t := tolerance (level A) 1 γ
  have ht' : 0 < t := tolerance_pos zero_lt_one hs.1.budget.pos _
  obtain ⟨k,P,hP,hB,m,w,hw,v,T,hT⟩ := hi _ (threshold_pos (level A) ht')
  obtain ⟨D,hD⟩ := implements T v hw ⟨P,r,V,U,H,W,J,d⟩
  refine ⟨D,D.polynomial,Universal.relax (τ := σ) ?_ (le_max_right _ _)⟩
  intro E _ ν _ G hg
  filter_upwards [recover hσ hg hA hK hM hκ hc' hc hp hs rfl hP hB hT] with z hz
  exact (hD _ _).mpr hz

end RegularCapacity.Period
end
