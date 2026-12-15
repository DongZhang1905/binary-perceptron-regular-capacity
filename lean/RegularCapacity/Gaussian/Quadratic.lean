import RegularCapacity.Gaussian.Rate

/-!
# Applying the verified Hanson–Wright inequality with explicit constants
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Matrix Spectral
open Smoothing (normal)
open scoped Real
variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n K R ε : ℝ} {d : ℕ}
open HansonWright
variable {X : Fin d → Ω → ℝ} {F : Matrix (Fin d) (Fin d) ℝ}

theorem constants : 4*Real.exp 1 ≤ 1024 ∧ 8*Real.exp 1 ^ 3 ≤ 1024 ∧
    16*Real.exp 1 ≤ (1024:ℝ)^2 ∧ 64*Real.exp 1 ^ 2 ≤ 1024 := by
  have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h₂ := pow_le_pow_left₀ (Real.exp_pos 1).le h 2
  have h₃ := pow_le_pow_left₀ (Real.exp_pos 1).le h 3
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem hanson [IsProbabilityMeasure μ] (h : Standard μ X) (hn : 0 < n) (hr : 0 < R)
    (hk : 0 ≤ K) (he : 0 < ε) (hd : (d:ℝ) ≤ R*n) (hf : Bound F K) (hz : F ≠ 0) :
    μ.real {ω | n*ε ≤ |centeredQuadraticForm μ F X ω|} ≤ rate R K ε n := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := constants
  have hs : ∀ i, HasSubgaussianMGF (X i) ⟨(1:ℝ)^2,sq_nonneg _⟩ μ := by
    have h' : (⟨(1:ℝ)^2,sq_nonneg _⟩ : NNReal) = 1 := by ext; simp
    rw [h']
    exact h.subgaussian
  have ht := hanson_wright_inequality (K := 1) (t := n*ε) zero_lt_one (by norm_num : (0:ℝ) < 1024)
    h₁ h₂ h₃ h₄ (frob_pos hz) (op_pos hz) h.indep hs (by positivity)
  refine ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  simp only [one_pow,one_mul]
  linarith only [rate_comparison hn hr hk he hd hf hz]

theorem finite_bound [IsProbabilityMeasure μ] (h : Standard μ X) (hn : 0 < n) (hr : 0 < R)
    (hk : 0 ≤ K) (he : 0 < ε) (hd : (d:ℝ) ≤ R*n) (hf : Bound F K) :
    risk μ (fun ω => |(fun i => X i ω) ⬝ᵥ F *ᵥ (fun i => X i ω)-F.trace| ≤ n*ε)
      ≤ rate R K ε n := by
  by_cases hz : F = 0
  · subst F
    simpa [risk,show 0 ≤ n*ε by positivity] using rate_nonneg R K ε n
  refine le_trans (measureReal_mono ?_) (hanson h hn hr hk he hd hf hz)
  intro ω hω
  change n*ε ≤ |centeredQuadraticForm μ F X ω|
  rw [centered h]
  exact (lt_of_not_ge hω).le

end RegularCapacity.Gaussian
end
