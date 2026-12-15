import RegularCapacity.Gaussian.MatrixNorm

/-!
# One quadratic error rate for all dimensions in a bounded aspect ratio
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

def denominator (R K : ℝ) := (1+R)*(1+K)
def speed (R K ε : ℝ) := min (ε^2) ε/denominator R K
def rate (R K ε n : ℝ) := 2*Real.exp (-(n*speed R K ε/4096))

theorem rate_nonneg (R K ε n : ℝ) : 0 ≤ rate R K ε n := by unfold rate; positivity

theorem rate_small (hr : 0 < R) (hk : 0 ≤ K) (he : 0 < ε) :
    Tendsto (fun n : ℝ => n*rate R K ε n) atTop (𝓝 0) := by
  let c := speed R K ε/4096
  have hc : 0 < c := by unfold c speed denominator; positivity
  have h : Tendsto (fun n : ℝ => n*c) atTop atTop := tendsto_id.atTop_mul_const hc
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).const_mul (2/c)
  rw [mul_zero] at hh
  refine hh.congr fun n => ?_
  change 2/c*((n*c)^1*Real.exp (-(n*c))) = _
  rw [rate,show n*speed R K ε/4096 = n*c by unfold c;ring]
  field_simp

theorem rate_comparison (hn : 0 < n) (hr : 0 < R) (hk : 0 ≤ K) (he : 0 < ε)
    (hd : (d:ℝ) ≤ R*n) (hf : Bound F K) (hz : F ≠ 0) :
    n*speed R K ε ≤ min ((n*ε)^2/frobeniusNorm F^2) (n*ε/operatorNorm F) := by
  have h₁ : frobeniusNorm F^2 ≤ n*denominator R K := by
    refine (frob_le hf).trans ((mul_le_mul_of_nonneg_right hd hk).trans ?_)
    unfold denominator
    linarith only [hn,mul_pos hn hr,mul_nonneg hn.le hk]
  have h₂ : operatorNorm F ≤ denominator R K := by
    refine (op_le hk hf).trans ?_
    have h : √K ≤ 1+K := by nlinarith [Real.sq_sqrt hk]
    exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hp : 0 < denominator R K := by unfold denominator; positivity
  rw [speed,← mul_div_assoc]
  refine le_min ?_ (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (min_le_right _ _) hn.le)
    (op_pos hz) h₂)
  rw [← mul_div_mul_left (n*min (ε^2) ε) (denominator R K) hn.ne']
  refine div_le_div₀ (sq_nonneg _) ?_ (sq_pos_of_pos (frob_pos hz)) h₁
  rw [mul_pow,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)

end RegularCapacity.Gaussian
end
