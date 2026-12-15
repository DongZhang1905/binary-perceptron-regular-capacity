import RegularCapacity.Static.Mixture

/-!
# Testing the two bounded coordinates of a joint law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

def xy (p : Triple) : Pair := (p.1.1,p.2)

def mean (q : Plan M) (f : Pair → ℝ) := ∫ p, f (xy p) ∂μ q
def cov (q : Plan M) := ∫ p, p.1.2*p.2 ∂μ q

theorem cont_xy : Continuous xy := continuous_fst.fst.prodMk continuous_snd

theorem xy_mem (q : Plan M) : ∀ᵐ p ∂μ q, xy p ∈ Box ×ˢ Box :=
  (supportX q).and (support q)

theorem xy_integrable (q : Plan M) {f : Pair → ℝ} (hf : Continuous f) :
    Integrable (fun p => f (xy p)) (μ q) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Box ×ˢ Box)).exists_bound_of_continuousOn
    hf.continuousOn
  exact (integrable_const C).mono' (hf.comp cont_xy).measurable.aestronglyMeasurable
    ((xy_mem q).mono fun p hp => hC _ hp)

theorem bounded {f : Triple → ℝ} (hf : Continuous f) {C : ℝ} (hb : ∀ p, ‖f p‖ ≤ C) :
    Continuous fun q : Plan M => ∫ p, f p ∂μ q := by
  let g := BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (C+C)
    (fun x y => (dist_le_norm_add_norm (f x) (f y)).trans (add_le_add (hb x) (hb y)))
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp continuous_subtype_val

theorem mean_cont {f : Pair → ℝ} (hf : Continuous f) :
    Continuous fun q : Plan M => mean q f := by
  let F := fun p : Triple => f (cut (-1) 1 p.1.1,cut (-1) 1 p.2)
  have hc : Continuous F :=
    hf.comp (((cut_cont _ _).comp continuous_fst.fst).prodMk ((cut_cont _ _).comp continuous_snd))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Box ×ˢ Box)).exists_bound_of_continuousOn
    hf.continuousOn
  have hb (p : Triple) : ‖F p‖ ≤ C := hC _ ⟨cut_range (by norm_num) _,cut_range (by norm_num) _⟩
  refine (bounded hc hb).congr fun q => integral_congr_ae ?_
  filter_upwards [supportX q,support q] with p hp hq
  simp only [F,xy,cut_eq hp,cut_eq hq]

theorem cov_integrable (q : Plan M) : Integrable (fun p => p.1.2*p.2) (μ q) := by
  refine ((G q).integrable_comp_of_integrable Smoothing.first.abs).mono' (by fun_prop) ?_
  filter_upwards [support q] with p hp
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hp)

end RegularCapacity.Static
end
