import RegularCapacity.Continuation.Joint

/-!
# Centering at the switch and projecting onto the revealed margin and future trajectory
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation.Anchor

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic MathFin.ItoIntegralL2 Predictable
open scoped InnerProductSpace Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {H : IsPreBrownianReal B μ}
variable {s t a b : NNReal} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (d : Anchor H) {A : Set Ω}
open Projection RegularCapacity.Positive Bridge Brownian

def correction (D : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  d.k • (filtration H).residual d.q D

def v (D : Lp ℝ 2 μ) := Innovation.fit d.brownian (d.correction D)

abbrev ν := domain μ d.joint 1

omit [IsProbabilityMeasure μ] in
theorem correction_eq (D : Lp ℝ 2 μ) :
    ⇑(d.correction D) =ᵐ[μ] fun ω => d.k * (D ω - (filtration H).predict d.q D ω) := by
  filter_upwards [Lp.coeFn_smul d.k ((filtration H).residual d.q D),
    Lp.coeFn_sub D ((filtration H).predict d.q D)] with ω hx hy
  rw [correction,hx,Pi.smul_apply,smul_eq_mul,Past.residual,hy,Pi.sub_apply]

theorem centered (D : Lp ℝ 2 μ) (ha : MeasurableSet[d.seed] A) :
    (∫ ω in A, d.correction D ω ∂μ) = 0 := by
  have hi (x : Lp ℝ 2 μ) := (Lp.memLp x).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hm := d.seen.comap_le A ha
  rw [integral_congr_ae (ae_restrict_of_ae (d.correction_eq D)),integral_const_mul,
    integral_sub (hi _).integrableOn (hi _).integrableOn,
    integral_congr_ae (ae_restrict_of_ae (Stochastic.predict_eq H d.q D)),
    setIntegral_condExp ((past H).le _) (hi _) hm,sub_self,mul_zero]

theorem projected (D : Lp ℝ 2 μ) :
    ⇑(Innovation.J d.brownian (d.v D)) =ᵐ[μ] μ[d.correction D | d.joint 1] :=
  Innovation.projection d.brownian d.cont (d.seed_le 0) d.joined (fun _ ha => d.centered D ha)

def one : Space μ d.joint 1 :=
  block μ (show (0:NNReal) ≤ 1 by norm_num) (le_refl 1) (MeasurableSet.univ (α := Ω))

theorem one_eq : ⇑d.one =ᵐ[d.ν] (fun _ => (1:ℝ)) := by
  let : MeasurableSpace (NNReal × Ω) := d.joint.predictable
  refine (block_eq _ _ _).trans ?_
  filter_upwards [MathFin.FilteredIto.CommonPredictable.ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 d.joint] with z hz
  exact indicator_of_mem (show z ∈ Ioc 0 1 ×ˢ (univ : Set Ω) from ⟨hz,mem_univ _⟩) _

theorem unit_integral : ⇑(Innovation.J d.brownian d.one) =ᵐ[μ] d.W 1 := by
  refine (Innovation.step d.brownian _ _ _).trans ?_
  filter_upwards [d.motion.eval_zero_ae_eq_zero] with ω hz
  simp [hz]

def sigma (D : Lp ℝ 2 μ) := d.one + d.v D

theorem integral_eq (D : Lp ℝ 2 μ) :
    ⇑(Innovation.J d.brownian (d.sigma D)) =ᵐ[μ]
      fun ω => d.W 1 ω + μ[d.correction D | d.joint 1] ω := by
  rw [sigma,map_add]
  exact (Lp.coeFn_add _ _).trans (d.unit_integral.add (d.projected D))

end RegularCapacity.Continuation.Anchor
end
