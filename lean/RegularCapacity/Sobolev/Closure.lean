import RegularCapacity.Sobolev.Primitive

/-!
# A common subsequence for the law, covariance and energy of a Gaussian map
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sobolev

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped Real InnerProductSpace
variable {f g : ℝ → ℝ} {a b C : ℝ}

open Columns Retiming Start Connector
variable {P : Columns.Path} {t : ℕ → ℝ} {s c : ℝ} {F : ℕ → ℝ → ℝ}

theorem law_limit (hm : ∀ n, MeasurePreserving (F n) normal (P.state (t n)).μ)
    (ht : Tendsto t atTop (𝓝 s)) (hc : Continuous f)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    MeasurePreserving f normal (P.state s).μ := by
  refine ⟨hc.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun p => ?_⟩
  have hg (n : ℕ) : AEStronglyMeasurable (fun x => p (F n x)) normal :=
    (p.continuous.measurable.comp (hm n).measurable).aestronglyMeasurable
  have hi := tendsto_integral_of_dominated_convergence (fun _ => ‖p‖) hg (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => p.norm_coe_le_norm _)
    (f := fun x => p (f x)) (Eventually.of_forall fun x => (p.continuous.tendsto _).comp (hl x))
  rw [integral_map hc.measurable.aemeasurable p.continuous.measurable.aestronglyMeasurable]
  apply tendsto_nhds_unique hi
  exact (((P.continuous p p.continuous).tendsto s).comp ht).congr'
    (Eventually.of_forall fun n => (Polarization.pull (hm n)
      p.continuous.measurable.aestronglyMeasurable).symm)

theorem mass_limit (P : Columns.Path) (ht : Tendsto t atTop (𝓝 s))
    (hr : ∀ n, t n ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => mass P 0 (t n)) atTop (𝓝 (mass P 0 s)) := by
  have he {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
      mass P 0 u = √(Projection.capacityAt P.h 0 - Projection.capacityAt P.h u) := by
    rw [mass,split_at P hu.1 hu.2,add_sub_cancel_right]
  simp only [he hs,he (hr _)]
  exact (tendsto_const_nhds.sub ((Bridge.capacity_continuous P s hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hr⟩))).sqrt

theorem cov_limit (ha : ∀ n, Graphic P (t n) (F n))
    (ht : Tendsto t atTop (𝓝 s)) (hr : ∀ n, t n ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Cov normal id f = mass P 0 s := by
  have hm (n) : AEStronglyMeasurable (fun x => x * F n x) normal :=
    (measurable_id.mul (ha n).law.measurable).aestronglyMeasurable
  have hi := tendsto_integral_of_dominated_convergence (fun x => ‖x‖) hm Smoothing.first.norm
    (fun n => Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ((ha n).bound x))
    (f := fun x => x * f x) (Eventually.of_forall fun x => (hl x).const_mul _)
  exact tendsto_nhds_unique hi ((mass_limit P ht hr hs).congr'
    (Eventually.of_forall fun n => (ha n).optimum.symm))

theorem sequence (ha : ∀ n, Split.Approx P (t n) c (F n))
    (hb : ∀ n, energy (deriv (F n)) ≤ C) :
    ∃ (f : ℝ → ℝ) (k : ℕ → ℕ), StrictMono k ∧ Continuous f ∧
      (∀ a b, AbsolutelyContinuousOnInterval f a b) ∧
      MemLp (deriv f) 2 normal ∧ energy (deriv f) ≤ C ∧
      ∀ x, Tendsto (fun n => F (k n) x) atTop (𝓝 (f x)) := by
  obtain ⟨v,k,hk,hm,he,h⟩ := extract (d := fun n => deriv (F n)) (fun n => (ha n).mem) hb
  obtain ⟨h₁,h₂⟩ := energy_eq hm
  refine ⟨primitive v,k,hk,continuous hm,absolute hm,h₁,h₂.trans_le he,fun x => ?_⟩
  refine (tendsto_primitive (d := fun n => deriv (F (k n))) h x).congr' ?_
  exact Eventually.of_forall fun n =>
    fundamental (ha (k n)).diff (ha (k n)).cont (ha (k n)).odd x

end RegularCapacity.Sobolev
end
