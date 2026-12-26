import RegularCapacity.Sampling.Represent
import RegularCapacity.Connector.Rotation
import RegularCapacity.Connector.Marginal

/-!
# Prescribing the exact covariance of a martingale transition
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y : Ω → ℝ} {M N : Law} {s t : ℝ}

structure Plan (M N : Law) (t : ℝ) (ρ : Measure Static.Triple) : Prop where
  fst : ρ.map Prod.fst = base M
  snd : ρ.map Prod.snd = N.μ
  row : ∀ S : Set ℝ, MeasurableSet S →
    (∫ z in Static.start ⁻¹' S, z.2 ∂ρ) = ∫ x in S, x ∂M.μ
  cov : (∫ z, z.1.2*z.2 ∂ρ) = t

theorem axis_cov (h : Connector.Joint μ X G Y M N) (s : ℝ) :
    (∫ z, (Connector.axis X G s z).2 * Y z.1 ∂μ.prod normal) =
      √s * Connector.Cov μ G Y := by
  have he (z : Ω × ℝ) : (Connector.axis X G s z).2 * Y z.1 =
      √s*(G z.1*Y z.1) + √(1-s)*(Y z.1*id z.2) := by
    simp only [Connector.axis,id_eq]
    ring
  simp_rw [he]
  rw [integral_add ((h.cost.comp_fst normal).const_mul _)
    ((h.last.int.mul_prod Smoothing.first).const_mul _),integral_const_mul,
    integral_const_mul,integral_prod_mul,show (∫ y, id y ∂normal) = 0 from Smoothing.zero,
    mul_zero,mul_zero,add_zero]
  congr 1
  exact Polarization.pull measurePreserving_fst h.cost.aestronglyMeasurable

theorem adjusted (h : Connector.Joint μ X G Y M N) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ ρ : Measure Static.Triple, IsProbabilityMeasure ρ ∧
      Plan M N (√s*Connector.Cov μ G Y) ρ := by
  let A (z : Ω × ℝ) := (Connector.axis X G s z,Y z.1)
  have hm : Measurable A := (h.axis_law hs).measurable.prodMk
    (h.output.measurable.comp measurable_fst)
  let ρ := (μ.prod normal).map A
  have hp : MeasurePreserving A (μ.prod normal) ρ := ⟨hm,rfl⟩
  refine ⟨ρ,⟨by simp [ρ,Measure.map_apply hm]⟩,?_,?_,?_,?_⟩
  · rw [show ρ = _ from hp.map_eq.symm,Measure.map_map measurable_fst hm]
    exact (h.axis_law hs).map_eq
  · rw [show ρ = _ from hp.map_eq.symm,Measure.map_map measurable_snd hm]
    exact (h.output.comp (measurePreserving_fst (ν := normal))).map_eq
  · intro S hS
    have ha : Measurable Static.start := measurable_fst.fst
    rw [Connector.pull_set hp (show MeasurableSet (Static.start ⁻¹' S) from ha hS)
      measurable_snd,Connector.pull_set h.left hS (p := fun x => x) measurable_id,
      Connector.set_condition h.left.measurable h.last.int h.condition hS,
      Connector.pull_set (measurePreserving_fst (ν := normal)) (h.left.measurable hS)
        h.output.measurable]
    rfl
  · rw [← Polarization.pull hp (g := fun z => z.1.2*z.2)
      (measurable_fst.snd.mul measurable_snd).aestronglyMeasurable]
    exact axis_cov h s

end RegularCapacity.Sampling
end

/-!
# Cell by cell disintegration data for the column sampler
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y : Ω → ℝ} {M N : Law} {s t : ℝ}

theorem scale_cov {t C : ℝ} (ht : t ∈ Icc 0 C) :
    ∃ s ∈ Icc (0:ℝ) 1, √s*C = t := by
  by_cases h : C = 0
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [h,mul_zero];exact le_antisymm ht.1 (ht.2.trans_eq h)⟩
  have hC := lt_of_le_of_ne (ht.1.trans ht.2) (Ne.symm h)
  have hr := div_nonneg ht.1 hC.le
  refine ⟨(t/C)^2,⟨sq_nonneg _,pow_le_one₀ hr ((div_le_one hC).mpr ht.2)⟩,?_⟩
  rw [Real.sqrt_sq hr,div_mul_cancel₀ _ h]

theorem prescribe (h : Connector.Joint μ X G Y M N)
    (ht : t ∈ Icc 0 (Connector.Cov μ G Y)) :
    ∃ ρ : Measure Static.Triple, IsProbabilityMeasure ρ ∧ Plan M N t ρ := by
  obtain ⟨s,hs,he⟩ := scale_cov ht
  rw [← he]
  exact adjusted h hs

def marginal (P : Path) (δ : ℝ) (i : ℕ) := P.state (tick δ i)

theorem plan {δ : ℝ} {k i : ℕ} {P : Path} (hp : Full P) (hd : Uniform δ k)
    (hi : i < k) (ht : t ∈ Icc 0 (√(cell P δ i))) :
    ∃ ρ : Measure Static.Triple, IsProbabilityMeasure ρ ∧
      Plan (marginal P δ i) (marginal P δ (i+1)) t ρ := by
  have hab := sub_pos.mp ((tick_step hd.1.le i).symm ▸ hd.1 :
    0 < (tick δ (i+1):ℝ) - tick δ i)
  obtain ⟨ρ,hρ,h,hc⟩ := Connector.exists_joint hp (hd.range hi.le).1 hab (hd.range hi).2
  exact prescribe h ⟨ht.1,ht.2.trans hc⟩

end RegularCapacity.Sampling
end
