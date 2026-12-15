import RegularCapacity.GaussianDual.Decrease

/-!
# An affinity estimate for positive tests on the state interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}
open Columns Retiming
variable {P : Columns.Path} {D : Datum} {v : ℝ → ℝ} {ε : ℝ}

theorem positive_trial (M N : Law) {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    overlap M.μ N.μ ^ 2 ≤ M.eval f * N.eval (fun x => (f x)⁻¹) := by
  let c := fun x : ℝ => max (-1) (min x 1)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hm (x : ℝ) : c x ∈ Icc (-1:ℝ) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    hf.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    hf.continuousOn
  have ha : Endpoint.ColumnAdmissible (fun z => f (c z)) :=
    ⟨hf.comp hc,f x,hp x,f y,fun z => ⟨hx (hm z),hy (hm z)⟩⟩
  have he (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : c z = z := by
    unfold c
    rw [min_eq_left hz.2,max_eq_right hz.1]
  refine (trial_bound M.μ N.μ ha).trans_eq ?_
  unfold trial Law.eval
  congr 1
  · exact integral_congr_ae (M.support.mono fun z hz => congrArg f (he z hz))
  exact integral_congr_ae (N.support.mono fun z hz => congrArg (fun y => (f y)⁻¹) (he z hz))

theorem local_am (P : Columns.Path) (D : Datum) (ht : 0 < t) (x : ℝ) (hv : 0 ≤ r)
    {m : ℝ} (hm : P.h x = m*√r) :
    2*m*r ≤ r*(P.state x).eval (D.weight t)+(P.rate x).eval (D.test ht).dd := by
  have h₁ : 0 ≤ (P.state x).eval (D.weight t) :=
    integral_nonneg fun _ => (D.positive ht _).le
  have h₂ : 0 ≤ (P.rate x).eval (D.test ht).dd :=
    integral_nonneg fun _ => inv_nonneg.2 (D.positive ht _).le
  have h₃ : P.h x ^ 2 ≤ (P.state x).eval (D.weight t)*(P.rate x).eval (D.test ht).dd :=
    positive_trial _ _ (D.weight_cont ht) (fun _ => D.positive ht _)
  rw [hm,mul_pow,Real.sq_sqrt hv] at h₃
  generalize (P.state x).eval (D.weight t) = A at *
  generalize (P.rate x).eval (D.test ht).dd = B at *
  have h₄ : (2*m*r)^2 ≤ (r*A+B)^2 := by
    linarith only [sq_nonneg (r*A-B),mul_le_mul_of_nonneg_left h₃ hv]
  exact le_of_sq_le_sq h₄ (by positivity)

end RegularCapacity.GaussianDual
end
