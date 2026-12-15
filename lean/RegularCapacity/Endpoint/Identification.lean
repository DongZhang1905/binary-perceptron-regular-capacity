import RegularCapacity.Endpoint.PartitionEvents
import RegularCapacity.Endpoint.CommonTests

/-!
# Identification of the three block functionals

The input here is convergence of the drift, variance and column
functionals, separately, for each fixed test. The limiting inequality
and its simultaneous, pointwise form are conclusions. The parameter
a in a partition is a lower bound on physical time.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix MeasureTheory Filter Topology
universe u v w o b
variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {n : ℕ → ℝ} {M : ℝ}

structure Family (Y : ∀ i, ℝ → Matrix (I i) (J i) ℝ) (n : ℕ → ℝ) where
  H : ℕ → Type
  [finite : ∀ k, Fintype (H k)]
  S : Type w
  [time : MeasurableSpace S]
  ν : ℕ → Measure S
  V : ∀ i, S → Matrix (J i) (I i × J i) ℝ
  b : ∀ k, H k → ∀ i, Block (I i) (J i) S
  weight : ∀ k, H k → ℝ
  C : ℝ
  a : ℝ
  D : ℝ
  K : ℝ
  B : ℝ
  ρ : ℕ → ℝ
  interior : 0 < a
  rowBound : 0 ≤ D
  operator : 0 ≤ K
  vector : 0 ≤ B
  positive : ∀ k j, 0 ≤ weight k j
  mass : ∀ᶠ r in refineLimit, ∑ j, weight r.1 j*(b r.1 j r.2).mass (n r.2) ≤ C
  controls : ∀ δ > 0, ∀ᶠ r in refineLimit, ∀ j,
    (b r.1 j r.2).Controls (n r.2) a D K B δ
  paths : ∀ᶠ r in refineLimit, ∀ j, let f := b r.1 j r.2
    f.μ ≤ ν r.2 ∧ f.V = V r.2 ∧ f.p ≤ 1 ∧ f.A = Y r.2 f.p
  terminal : ∀ᶠ i in atTop, SquareIntegrable (ν i) (V i) ∧ 0 ≤ ρ i ∧
    Bound (integratedGram (ν i) (V i)) (ρ i^2)
  sublinear : Tendsto (fun i => ρ i/n i) atTop (𝓝 0)

attribute [instance] Family.finite Family.time

namespace Block

variable {ι κ S : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace S]
variable (b : Block ι κ S) (N : ℝ)

def driftTest :=
  avg N (fun i => 2*b.l i*integratedDrift b.μ N b.V i-b.P*b.l i^2)

def rowTestValue :=
  let Δq := (b.p+b.P)*(b.t+b.T N)-b.p*b.t
  let row := ∫ s, weightedRows N (b.e s) (b.Y s) (b.V s) (b.X s) ∂b.μ
  (avg N (fun i => weight (b.d i))*Δq - row)/b.p

def columnTest :=
  avg N b.z * ∫ s, avg N (fun j => energy (b.V s j)/b.Z s j) ∂b.μ

theorem test_eq : b.test N = b.driftTest N + b.rowTestValue N - b.columnTest N := rfl

end Block

variable {Y : ∀ i, ℝ → Matrix (I i) (J i) ℝ}

namespace Family

variable (F : Family.{u,v,w} Y n)

def driftSum (r : ℕ × ℕ) :=
  ∑ j, F.weight r.1 j*(F.b r.1 j r.2).driftTest (n r.2)

def rowSum (r : ℕ × ℕ) :=
  ∑ j, F.weight r.1 j*(F.b r.1 j r.2).rowTestValue (n r.2)

def columnSum (r : ℕ × ℕ) :=
  ∑ j, F.weight r.1 j*(F.b r.1 j r.2).columnTest (n r.2)

omit [∀ i, DecidableEq (J i)] in
theorem limit (h : PartitionBound.{u,v,w} Y n) {d r c : ℝ}
    (hd : Tendsto F.driftSum refineLimit (𝓝 d)) (hr : Tendsto F.rowSum refineLimit (𝓝 r))
    (hc : Tendsto F.columnSum refineLimit (𝓝 c)) : d+r-c ≤ 0 := by
  apply h (ν := F.ν) (V := F.V) (b := F.b) F.interior F.rowBound F.operator F.vector
    F.positive F.mass F.controls F.paths F.terminal F.sublinear
  simp only [Block.test_eq,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  exact (hd.add hr).sub hc

end Family

def Rates.driftTerm (R : Rates) (l : ℝ → ℝ) := R.a*driftValue R.ν R.P R.g l
def Rates.rowTerm (R : Rates) (d : ℝ → ℝ) := R.a*(rowValue R.row R.r R.s d/R.p)
def Rates.columnTerm (R : Rates) (z : ℝ → ℝ) := R.T*columnValue R.col R.m R.k z

def Identifies (Y : ∀ i, ℝ → Matrix (I i) (J i) ℝ) (n : ℕ → ℝ)
    (μ : Measure ℝ) (R : ℝ → Rates) : Prop :=
  ∀ l d z, Continuous l → HasCompactSupport l → RowAdmissible d → ColumnAdmissible z →
    Integrable (fun t => (R t).driftTerm l) μ ∧
    Integrable (fun t => (R t).rowTerm d) μ ∧
    Integrable (fun t => (R t).columnTerm z) μ ∧
    ∀ ψ, TimeTest ψ → ∃ F : Family.{u,v,w} Y n,
      Tendsto F.driftSum refineLimit (𝓝 (∫ t, ψ t*(R t).driftTerm l ∂μ)) ∧
      Tendsto F.rowSum refineLimit (𝓝 (∫ t, ψ t*(R t).rowTerm d ∂μ)) ∧
      Tendsto F.columnSum refineLimit (𝓝 (∫ t, ψ t*(R t).columnTerm z ∂μ))

theorem TimeTest.mul {μ : Measure ℝ} {f ψ : ℝ → ℝ} (ht : TimeTest ψ)
    (hf : Integrable f μ) : Integrable (fun t => ψ t*f t) μ := by
  apply hf.norm.mono' (ht.1.measurable.aestronglyMeasurable.mul hf.1)
  refine Eventually.of_forall fun t => ?_
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (ht.2.2 t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ht.2.2 t).2

omit [∀ i, DecidableEq (J i)] in
theorem PartitionBound.rates (h : PartitionBound.{u,v,w} Y n)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ → Rates}
    (hi : Identifies.{u,v,w} Y n μ R) :
    ∀ᵐ t ∂μ, (R t).a*(R t).cost ≤ (R t).budget := by
  apply ae_budget
  intro l d z hl hk hd hz
  obtain ⟨h₁,h₂,h₃,hf⟩ := hi l d z hl hk hd hz
  have he (t) : (R t).deviation l d z =
      (R t).driftTerm l + (R t).rowTerm d - (R t).columnTerm z := by
    rw [Rates.deviation,mul_add]; rfl
  simp only [he]
  refine ⟨(h₁.add h₂).sub h₃,?_⟩
  intro ψ ht
  obtain ⟨F,hu,hv,hw⟩ := hf ψ ht
  have ha : Integrable (fun t => ψ t*(R t).driftTerm l + ψ t*(R t).rowTerm d) μ :=
    (ht.mul h₁).add (ht.mul h₂)
  simp only [mul_sub,mul_add]
  rw [integral_sub ha (ht.mul h₃),integral_add (ht.mul h₁) (ht.mul h₂)]
  exact F.limit h hu hv hw

end RegularCapacity.Endpoint
end
