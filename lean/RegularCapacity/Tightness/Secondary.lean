import RegularCapacity.Tightness.Symmetry

/-!
# A symmetric optimizer of the secondary column problem
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tightness

open MeasureTheory Filter Topology Set
open Columns Projection Remaining ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D W : Lp ℝ 2 μ}
variable {a δ θ : ℝ} {P : Columns.Path}

def totals (F : Information Ω) (Z : Lp ℝ 2 μ) :=
  {x : ℝ | ∃ P : Columns.Path, Full P ∧ Accept F Z (threshold F Z) P ∧
    capacityAt P.h 0 = x}

omit [IsProbabilityMeasure μ] in
theorem Optimum.member (h : Optimum F Z P D) [IsFiniteMeasure μ] :
    capacityAt P.h 0 ∈ totals F Z :=
  ⟨P,h.full,accept_iff.2 ⟨D,h.terminal,h.admissible⟩,rfl⟩

theorem secondary (H : IsPreBrownianReal B μ) (hf : Reveals μ F B)
    (hZ : ⇑Z =ᵐ[μ] B 1) :
    ∃ (P : Columns.Path) (D : Lp ℝ 2 μ), Optimum F Z P.symm D ∧
      IsGreatest (totals F Z) (capacityAt P.symm.h 0) := by
  have hm := greatest H hf hZ
  obtain ⟨P,D,h⟩ := exists_optimum H hf hZ
  have hb : BddAbove (totals F Z) := by
    refine ⟨1,?_⟩
    rintro _ ⟨Q,_,_,rfl⟩
    simpa using capacity_bound Q (r := 0) ⟨le_rfl,zero_le_one⟩
  obtain ⟨x,_,hx,hx'⟩ := exists_seq_tendsto_sSup ⟨_,h.member⟩ hb
  unfold totals at hx'
  simp only [mem_ofPred_eq] at hx'
  choose R hr ha he using hx'
  obtain ⟨j,Q,hj,hq⟩ := sequential R hr
  have h₁ : Accept F Z (threshold F Z) Q :=
    accept_limit hq hm.1.1 tendsto_const_nhds (fun i => ha (j i))
  obtain ⟨W,hw,hy⟩ := accept_iff.1 h₁
  have ht : Optimum F Z Q W := ⟨hq.full (fun i => hr (j i)),hw,hy⟩
  refine ⟨Q,W,ht.symm,ht.symm.member,?_⟩
  have hs : sSup (totals F Z) ≤ capacityAt Q.h 0 := by
    by_contra! hh
    obtain ⟨z,h₃,h₄⟩ := exists_between hh
    have hh' := hq.weak.remaining 0 le_rfl z h₃
    obtain ⟨n,hn,hn'⟩ := (hh'.and ((hx.comp hj.tendsto_atTop).eventually (lt_mem_nhds h₄))).exists
    change capacityAt (R (j n)).h 0 < z at hn
    rw [he] at hn
    exact not_le_of_gt hn hn'.le
  exact fun _ hy' => (le_csSup hb hy').trans (hs.trans (symm_comparison Q 0))

end RegularCapacity.Tightness
end
