import RegularCapacity.Flow.Signal

/-!
# Observables with a random initial state, including the initial time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ}
variable {M : Law} {p : ℝ → ℝ}

def base (M : Law) := M.μ.prod normal

instance (M : Law) : IsProbabilityMeasure (base M) := by unfold base; infer_instance

def eval (M : Law) (F : Signal) (p : ℝ → ℝ) (t : ℝ) :=
  ∫ z, p (current F t z) ∂base M

def flux (M : Law) (F : Signal) (p : ℝ → ℝ) (t : ℝ) :=
  ∫ z, p (current F t z) * scale F t z ^ 2 ∂base M

theorem Signal.unit (F : Signal) (ht : t < 1) (z : ℝ × ℝ) :
    ‖current F t z‖ ≤ 1 := (F.payoff _).state ht _

theorem Signal.dx (F : Signal) (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) (1-d)) (z : ℝ × ℝ) :
    ‖scale F t z‖ ≤ 2/d :=
  (F.payoff _).dx hd (by linarith [ht.2]) (sub_le_self _ ht.1) _

theorem eval_eq (M : Law) (F : Signal) (hp : Continuous p) (ht : t < 1) :
    eval M F p t = ∫ x, average (F.row x) p t ∂M.μ := by
  obtain ⟨K,_,hk⟩ := within hp
  exact integral_prod _ (integ (hp.measurable.comp (state_meas F t))
    fun z => hk _ (F.unit ht z))

theorem flux_meas (M : Law) (F : Signal) (hp : Continuous p) :
    Measurable (flux M F p) :=
  marginal (base M) (p := fun t z => p (current F t z) * scale F t z^2)
    ((hp.measurable.comp (measurable_state F)).mul ((measurable_scale F).pow_const 2))

theorem eval_cont (M : Law) (F : Signal) (hp : Continuous p) (ht : t < 1) :
    ContinuousAt (eval M F p) t := by
  obtain ⟨C,_,hc⟩ := within hp
  refine continuousAt_of_dominated (F := fun s z => p (current F s z))
    (Eventually.of_forall fun s => (hp.measurable.comp (state_meas F s)).aestronglyMeasurable)
    ((gt_mem_nhds ht).mono fun s hs => Eventually.of_forall fun z => hc _ (F.unit hs z))
    (integrable_const C) (Eventually.of_forall fun z => ?_)
  have h : ContinuousAt (fun s => current F s z) t :=
    (smooth (g := z.2) heat0 (F.payoff z.1) ht).comp
      (f := fun s => (s,z.2)) (x := t) (continuous_id.prodMk continuous_const).continuousAt
  exact hp.continuousAt.comp h

end RegularCapacity.Flow
end
