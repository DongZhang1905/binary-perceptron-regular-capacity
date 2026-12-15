import RegularCapacity.Spectral.Distance
import RegularCapacity.Spectral.Risk
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# From scalar concentration to a nearby point in a good set

Only a lower bound on the probability of the reference event is needed.
Apply concentration to its distance function. With probability greater
than one half the function is close to its center. Since it vanishes
on the reference event, the center must also be small.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {A : Ω → Matrix ι κ ℝ} {n r C : ℝ}

theorem exists_of_risk_lt_one {P : Ω → Prop} (h : risk μ P < 1) : ∃ ω, P ω := by
  by_contra! hn
  have he : {ω | ¬ P ω} = Set.univ := Set.eq_univ_of_forall hn
  rw [risk,he,probReal_univ] at h
  exact lt_irrefl _ h

def concentrationTail (n r : ℝ) := 2*Real.exp (-(n*r^2/2))

/-- Gaussian Lipschitz concentration in the normalization A = G / √n. -/
def Concentration (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) (n : ℝ) :=
  ∀ f : Matrix ι κ ℝ → ℝ, (∀ X Y, |f X-f Y| ≤ √(frobSq (X-Y))) →
    ∃ m : ℝ, ∀ r > 0, risk μ (fun ω => |f (A ω)-m| ≤ r) ≤ concentrationTail n r

theorem Concentration.near (h : Concentration μ A n)
    {P : Matrix ι κ ℝ → Prop} (hp : risk μ (fun ω => P (A ω)) ≤ 1/2)
    (hr : 0 < r) (ht : concentrationTail n r < 1/2) :
    risk μ (fun ω => ∃ Y, P Y ∧ frobSq (A ω-Y) ≤ (3*r)^2) ≤ concentrationTail n r := by
  have he : ∃ X, P X := by
    obtain ⟨ω,hω⟩ := exists_of_risk_lt_one (hp.trans_lt (by norm_num))
    exact ⟨A ω,hω⟩
  obtain ⟨m,hm⟩ := h _ (setDistance_lipschitz he)
  obtain ⟨ω,hω,hf⟩ := exists_of_risk_lt_one
    ((risk_and hp (hm r hr)).trans_lt (by linarith))
  rw [setDistance_zero hω,zero_sub,abs_neg] at hf
  apply risk_transfer (hm r hr)
  intro x hx
  exact setDistance_point he (by linarith [(abs_le.mp hx).2,(abs_le.mp hf).2])

def netRadius (C : ℝ) := √(2*(C+4))

theorem netRadius_pos (hc : 0 ≤ C) : 0 < netRadius C := by unfold netRadius; positivity

theorem concentrationTail_eq (hc : 0 ≤ C) (n : ℝ) :
    concentrationTail n (netRadius C) = 2*Real.exp (-(n*(C+4))) := by
  rw [concentrationTail,netRadius,Real.sq_sqrt (by positivity)]
  ring_nf

theorem concentrationTail_small (hc : 0 ≤ C) (hn : 1 ≤ n) :
    concentrationTail n (netRadius C) < 1/2 := by
  rw [concentrationTail_eq hc,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  have he := Real.add_one_le_exp (n*(C+4))
  linarith [mul_nonneg (zero_le_one.trans hn) hc]

theorem net_tail_bound (hc : 0 ≤ C) {m : ℕ} (hm : (m:ℝ) ≤ Real.exp (C*n)) :
    m * concentrationTail n (netRadius C) ≤ 2*Real.exp (-4*n) := by
  rw [concentrationTail_eq hc]
  refine le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) (le_of_eq ?_)
  rw [mul_left_comm,← Real.exp_add]
  ring_nf

end RegularCapacity.Spectral
end
