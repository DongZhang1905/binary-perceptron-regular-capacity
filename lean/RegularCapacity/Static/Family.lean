import RegularCapacity.GaussianDual.Price
import RegularCapacity.Columns.Tightness

/-!
# Admissible joint laws with a fixed input and independent normal coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

abbrev Pair := ℝ × ℝ
abbrev Triple := Pair × ℝ
abbrev Box := Icc (-1:ℝ) 1

def input (M : Columns.Law) : Measure Pair := M.μ.prod normal

instance (M : Columns.Law) : IsProbabilityMeasure (input M) := by
  unfold input
  infer_instance

def family (M : Columns.Law) : Set (ProbabilityMeasure Triple) :=
  {ν | Measure.map Prod.fst (ν : Measure Triple) = input M ∧
    ∀ᵐ p ∂(ν : Measure Triple), p.2 ∈ Box}

abbrev Plan (M : Columns.Law) := ↥(family M)

def μ (q : Plan M) : Measure Triple := q.val

instance (q : Plan M) : IsProbabilityMeasure (μ q) := q.val.prop

theorem first (q : Plan M) : MeasurePreserving Prod.fst (μ q) (input M) :=
  ⟨measurable_fst,q.property.1⟩

theorem support (q : Plan M) : ∀ᵐ p ∂μ q, p.2 ∈ Box := q.property.2

theorem initial (M : Columns.Law) : MeasurePreserving Prod.fst (input M) M.μ :=
  ⟨measurable_fst,by rw [input,Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem innovation (M : Columns.Law) : MeasurePreserving Prod.snd (input M) normal :=
  ⟨measurable_snd,by rw [input,Measure.map_snd_prod,measure_univ,one_smul]⟩

theorem X (q : Plan M) : MeasurePreserving (fun p => p.1.1) (μ q) M.μ :=
  (initial M).comp (first q)

theorem G (q : Plan M) : MeasurePreserving (fun p => p.1.2) (μ q) normal :=
  (innovation M).comp (first q)

theorem supportX (q : Plan M) : ∀ᵐ p ∂μ q, p.1.1 ∈ Box :=
  (X q).quasiMeasurePreserving.ae M.support

def graph (M : Columns.Law) {f : Pair → ℝ} (hf : Measurable f)
    (hs : ∀ x, f x ∈ Box) : Plan M := by
  let A : Pair → Triple := fun z => (z,f z)
  have ha : Measurable A := measurable_id.prodMk hf
  let ν : ProbabilityMeasure Triple := ⟨(input M).map A,⟨by rw [Measure.map_apply ha MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  refine ⟨ν,?_,?_⟩
  · change ((input M).map A).map Prod.fst = _
    rw [Measure.map_map measurable_fst ha]
    exact Measure.map_id
  change ∀ᵐ p ∂(input M).map A, p.2 ∈ Box
  exact (ae_map_iff ha.aemeasurable (measurable_snd measurableSet_Icc)).2
    (Eventually.of_forall hs)

instance (M : Columns.Law) : Nonempty (Plan M) :=
  ⟨graph M (f := fun _ => 0) measurable_const (fun _ => by norm_num [Box])⟩

end RegularCapacity.Static
end
