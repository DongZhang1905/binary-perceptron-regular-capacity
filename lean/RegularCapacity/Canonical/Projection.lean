import RegularCapacity.Canonical.Factor

/-!
# Preservation of predictions and all residual budgets
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Canonical

open MeasureTheory Filter Topology Set
open Projection Remaining
variable {Ω Ξ : Type*} [m : MeasurableSpace Ω] [n : MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ}
variable {F : Information Ω} {G : Information Ξ} {r : ℝ}

theorem predict (hf : MeasurePreserving f μ ν)
    (hs : F.sigma r = MeasurableSpace.comap f (G.sigma r)) (D : Lp ℝ 2 ν) :
    (F.past μ).predict r (observation hf D) =
      observation hf ((G.past ν).predict r D) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (observable hf hs (((G.past ν).space r).starProjection_apply_mem D))
  rw [← map_sub]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro Y hy
  obtain ⟨X,hx,rfl⟩ := factor hf hs hy
  rw [LinearIsometry.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).mp ((G.past ν).orthogonal r D) X hx

theorem residual (hf : MeasurePreserving f μ ν)
    (hs : F.sigma r = MeasurableSpace.comap f (G.sigma r)) (D : Lp ℝ 2 ν) :
    (F.past μ).residual r (observation hf D) =
      observation hf ((G.past ν).residual r D) := by
  rw [Past.residual,Past.residual,map_sub,predict hf hs]

theorem budgets (hf : MeasurePreserving f μ ν)
    (hs : ∀ r, F.sigma r = MeasurableSpace.comap f (G.sigma r))
    (D : Lp ℝ 2 ν) (a b : ℝ) (t : ℝ → ℝ) :
    Within (F.past μ) a b t (observation hf D) ↔ Within (G.past ν) a b t D := by
  simp only [Within,residual hf (hs _),LinearIsometry.norm_map]

theorem margin (hf : MeasurePreserving f μ ν) (X D : Lp ℝ 2 ν) :
    (∀ᵐ ω ∂μ, 0 ≤ observation hf X ω + observation hf D ω) ↔
    (∀ᵐ ξ ∂ν, 0 ≤ X ξ + D ξ) := by
  have hm : MeasurableSet {ξ | 0 ≤ X ξ + D ξ} := measurableSet_le measurable_const
    ((Lp.stronglyMeasurable X).measurable.add (Lp.stronglyMeasurable D).measurable)
  have h : (∀ᵐ ξ ∂ν, 0 ≤ X ξ + D ξ) ↔ (∀ᵐ ω ∂μ, 0 ≤ X (f ω) + D (f ω)) := by
    simpa only [hf.map_eq] using (ae_map_iff (μ := μ) hf.measurable.aemeasurable hm)
  rw [h]
  apply eventually_congr
  filter_upwards [Lp.coeFn_compMeasurePreserving X hf,
    Lp.coeFn_compMeasurePreserving D hf] with ω hx hd
  exact iff_of_eq (congrArg (fun z : ℝ => 0 ≤ z) (congrArg₂ (· + ·) hx hd))

end RegularCapacity.Canonical
end
