import RegularCapacity.Static.Response

/-!
# From endpoint inequalities to a single feasible joint law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

theorem response_bound {P : Columns.Path} (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (z : Price) : 0 ≤ score (P.state b) (Retiming.mass P a b) z (response (P.state a) z) := by
  rw [score,evaluate,expectation]
  linarith only [GaussianDual.dual hp ha hab hb z.hp z.hg]

theorem covariance_le {q : Plan M} (h : ∀ z, 0 ≤ score N t z q) : t ≤ cov q := by
  have h₁ := h ⟨fun _ => 0,fun _ => 0,continuous_const,continuous_const⟩
  simpa [score,Price.xyCost,mean,Law.eval,sub_nonneg] using h₁

theorem exact_test {q : Plan M} (h : ∀ z, 0 ≤ score N t z q) (z : Price) :
    mean q z.xyCost+N.eval z.p = 0 := by
  let w (a : ℝ) : Price := ⟨fun y => a*z.p y,fun x => a*z.g x,continuous_const.mul z.hp,
    continuous_const.mul z.hg⟩
  have h₁ (a : ℝ) : 0 ≤ cov q+a*(mean q z.xyCost+N.eval z.p)-t := by
    have he : (w a).xyCost = fun p => a*z.xyCost p := by
      ext p
      simp only [w,Price.xyCost]
      ring
    have hh := h (w a)
    rw [score,he,mean,integral_const_mul] at hh
    have h₂ : N.eval (w a).p = a*N.eval z.p := integral_const_mul _ _
    rw [h₂] at hh
    unfold mean
    linarith
  by_contra hn
  have h₂ := h₁ ((t-cov q-1)/(mean q z.xyCost+N.eval z.p))
  rw [div_mul_cancel₀ _ hn] at h₂
  linarith

def Output (N : Columns.Law) (q : Plan M) :=
  ∀ p : ℝ → ℝ, Continuous p → (∫ z, p z.2 ∂μ q) = N.eval p

def Martingale (q : Plan M) :=
  ∀ g : ℝ → ℝ, Continuous g → (∫ z, (z.2-z.1.1)*g z.1.1 ∂μ q) = 0

theorem exists_plan {P : Columns.Path} (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ q : Plan (P.state a), Output (P.state b) q ∧ Martingale q ∧ Retiming.mass P a b ≤ cov q := by
  obtain ⟨q,hq⟩ := common (fun z => ⟨_,response_bound hp ha hab hb z⟩)
  refine ⟨q,fun p h => ?_,fun g h => ?_,covariance_le hq⟩
  · have he := exact_test hq ⟨p,fun _ => 0,h,continuous_const⟩
    simp only [mean,Price.xyCost,mul_zero,zero_sub,xy,integral_neg] at he
    linarith
  have he := exact_test hq ⟨fun _ => 0,g,continuous_const,h⟩
  simpa [mean,Price.xyCost,xy,Law.eval] using he

end RegularCapacity.Static
end
