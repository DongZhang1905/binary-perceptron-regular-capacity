import RegularCapacity.Gaussian.OperatorRisk

/-!
# A dimension-independent cutoff for any fixed exponential rate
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
variable [Fintype ι] [Fintype κ] {A : Ω → Matrix ι κ ℝ}
variable {σ : NNReal} {u c : ℝ}

def cutoff (R : ℝ) (σ : NNReal) (c : ℝ) := √(2*(σ:ℝ)*(2*R*Real.log 17+c))
def level (R : ℝ) (σ : NNReal) (c : ℝ) := (2*cutoff R σ c)^2
def tail (c n : ℝ) := 2*Real.exp (-(c*n))

theorem log17 : 0 < Real.log 17 := Real.log_pos (by norm_num)

theorem compensate (hn : 0 < n) (hr : 0 < R) (hs : 0 < σ) (hc : 0 < c)
    (hd : (d:ℝ) ≤ 2*R*n) :
    17^d * (2*Real.exp (-(n*cutoff R σ c ^ 2)/(2*(σ:ℝ)))) ≤ tail c n := by
  have hσ : (0:ℝ) < σ := hs
  have hp : 0 < Real.log 17 := log17
  have he : cutoff R σ c^2 = 2*(σ:ℝ)*(2*R*Real.log 17+c) :=
    Real.sq_sqrt (by positivity)
  have hh : -(n*cutoff R σ c^2)/(2*(σ:ℝ)) = -(n*(2*R*Real.log 17+c)) := by
    rw [he]; field_simp
  have hx : (17:ℝ)^d = Real.exp (d * Real.log 17) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hh,hx,mul_left_comm,← Real.exp_add,tail]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hd hp.le]

theorem SubEntries.operator [IsProbabilityMeasure μ] (ha : SubEntries μ A n σ)
    (hn : 0 < n) (hr : 0 < R) (hs : 0 < σ) (hc : 0 < c)
    (hi : (Fintype.card ι:ℝ) ≤ R*n) (hj : (Fintype.card κ:ℝ) ≤ R*n)
    (hk : level R σ c ≤ K) :
    risk μ (fun ω => Bound (A ω) K) ≤ tail c n := by
  have hd : ((Fintype.card ι+Fintype.card κ : ℕ):ℝ) ≤ 2*R*n := by push_cast; linarith
  exact risk_transfer ((ha.finite hn (Real.sqrt_nonneg _)).trans (compensate hn hr hs hc hd))
    (fun _ h => h.mono hk)

theorem tail_limit (hc : 0 < c) : Tendsto (tail c) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  simpa [Function.comp_def] using! he.const_mul (2:ℝ)

end RegularCapacity.Gaussian
end
