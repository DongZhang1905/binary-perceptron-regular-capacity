import RegularCapacity.Static.Payoff

/-!
# A measurable response attaining the dual expression for one price
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

open GaussianDual

def choice (z : Price) (p : Pair) := demand z.hp (z.g p.1+p.2)

theorem choice_meas (z : Price) : Measurable (choice z) :=
  (increasing z.hp).measurable.comp ((z.hg.measurable.comp measurable_fst).add measurable_snd)

def response (M : Columns.Law) (z : Price) : Plan M :=
  graph M (choice_meas z) (fun _ => GaussianDual.range z.hp _)

theorem attained (M : Columns.Law) (z : Price) :
    ∀ᵐ p ∂μ (response M z), p.2 = choice z p.1 := by
  have hm : Measurable (fun p : Pair => (p,choice z p)) := measurable_id.prodMk (choice_meas z)
  exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd
    ((choice_meas z).comp measurable_fst))).2 (Eventually.of_forall fun _ => rfl)

def priceValue (z : Price) (p : Pair) := conjugate z.hp (z.g p.1+p.2)-p.1*z.g p.1

theorem price_cont (z : Price) : Continuous (priceValue z) :=
  ((lipschitz z.hp).continuous.comp ((z.hg.comp continuous_fst).add continuous_snd)).sub
    (continuous_fst.mul (z.hg.comp continuous_fst))

theorem value_eq (M : Columns.Law) (z : Price) :
    (fun p => p.1.2*p.2+z.xyCost (xy p)) =ᵐ[μ (response M z)] (priceValue z ∘ Prod.fst) := by
  filter_upwards [attained M z] with p hp
  simp only [Function.comp_apply,Price.xyCost,xy,hp,priceValue,choice,conjugate]
  ring

theorem value_integrable (M : Columns.Law) (z : Price) : Integrable (priceValue z) (input M) := by
  rw [← (first (response M z)).integrable_comp (price_cont z).measurable.aestronglyMeasurable]
  exact ((cov_integrable _).add (xy_integrable _ z.cont)).congr (value_eq M z)

theorem evaluate (M : Columns.Law) (z : Price) :
    cov (response M z) + mean (response M z) z.xyCost =
      ∫ p, priceValue z p ∂input M := by
  unfold cov mean
  rw [← integral_add (cov_integrable _) (xy_integrable _ z.cont)]
  exact (integral_congr_ae (value_eq M z)).trans (pull (first _) (price_cont z).measurable)

theorem expectation (M : Columns.Law) (z : Price) :
    (∫ p, priceValue z p ∂input M) =
      -M.eval (fun x => x*z.g x-Heat.conv Heat.k (conjugate z.hp) 1 (z.g x)) := by
  rw [input,integral_prod _ (value_integrable M z),Law.eval,← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hi : Integrable (fun u => conjugate z.hp (z.g x+u)) normal := by
    simpa only [one_mul] using Heat.integrable_normal (lipschitz z.hp) (z.g x) 1
  simp only [priceValue,integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    Heat.normal_eq (lipschitz z.hp).continuous.measurable zero_lt_one,Real.sqrt_one,one_mul,neg_sub]

end RegularCapacity.Static
end
