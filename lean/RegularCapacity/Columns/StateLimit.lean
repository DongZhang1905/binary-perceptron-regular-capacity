import RegularCapacity.Columns.Polynomial
import RegularCapacity.Columns.RateLimit
import RegularCapacity.Columns.Support

/-!
# Identification of the limiting state law

Once the joint rate measure converges, the equation fixes the limit
of every twice differentiable test at every time. Compactness is used
separately at each time only to represent those limits by a law.
No diagonal argument over the uncountable time set is needed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

def prescribed (K : ℝ → Law) (T : Test) (t : ℝ) :=
  T.f 0 + 1/2 * ∫ s in Ioc 0 t, (K s).eval T.dd

variable {P : ℕ → Path} {K : ℝ → Law} {t : ℝ}

theorem Full.state_eq {Q : Path} (H : Full Q) (ht : t ∈ Icc (0:ℝ) 1) (T : Test) :
    (Q.state t).eval T.f = prescribed Q.rate T t := by
  have h := full_iff.mp H
  have he : (Q.state 0).eval T.f = T.f 0 := by
    apply Eq.trans _ ((Q.state 0).const (T.f 0))
    apply integral_congr_ae
    filter_upwards [h.2] with x hx
    exact congrArg T.f hx
  unfold prescribed
  linarith [h.1 T t ht]

theorem RateLimit.test (H : RateLimit P K) (hp : ∀ n, Full (P n))
    (ht : t ∈ Icc (0:ℝ) 1) (T : Test) :
    Tendsto (fun n => ((P n).state t).eval T.f) atTop (𝓝 (prescribed K T t)) := by
  have h := ((H.cell ht.2 T.continuous).const_mul ((1:ℝ)/2)).const_add (T.f 0)
  exact h.congr fun n => ((hp n).state_eq ht T).symm

theorem RateLimit.state (H : RateLimit P K) (hp : ∀ n, Full (P n))
    (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ M : Law, (∀ T : Test, M.eval T.f = prescribed K T t) ∧
      ∀ f, Continuous f → Tendsto (fun n => ((P n).state t).eval f) atTop (𝓝 (M.eval f)) := by
  obtain ⟨M,r,hr,hM⟩ := Law.extract (fun n => (P n).state t)
  have he (T : Test) : M.eval T.f = prescribed K T t :=
    tendsto_nhds_unique (hM _ T.cont) ((H.test hp ht T).comp hr.tendsto_atTop)
  refine ⟨M,he,?_⟩
  intro f hf
  apply extend_tests (M := fun n => (P n).state t) _ hf
  intro T
  rw [he]
  exact H.test hp ht T

theorem RateLimit.continuous (H : RateLimit P K) (T : Test) :
    ContinuousOn (prescribed K T) (Icc 0 1) := by
  obtain ⟨B,_,hb⟩ := eval_bound T.continuous
  have hi : IntegrableOn (fun s => (K s).eval T.dd) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact bounded_integrable _ (H.measurable _ T.continuous) (fun _ => hb _)
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le zero_le_one] at hc
  apply ((continuousOn_const (c := T.f 0)).add ((continuousOn_const (c := (1:ℝ)/2)).mul hc)).congr
  intro x hx
  rw [prescribed,Pi.add_apply,Pi.mul_apply,intervalIntegral.integral_of_le hx.1]
end RegularCapacity.Columns
end
