import RegularCapacity.Columns.Support
import RegularCapacity.Columns.Reflection

/-!
# Reflection preserves the column equation

Use the reflected test together with the original one. Their second
derivatives have the same transformation as the functions themselves.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

theorem Path.rate_integrable (P : Path) {f : ℝ → ℝ} (hf : Continuous f) (u v : ℝ) :
    IntegrableOn (fun s => (P.rate s).eval f) (Ioc u v) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  apply (integrable_const (μ := volume.restrict (Ioc u v)) C).mono'
    (P.measurable _ hf).aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  have he : ∀ᵐ x ∂(P.rate s).μ, ‖f x‖ ≤ C :=
    (P.rate s).support.mono fun x hx => hC x hx
  simpa [Measure.real,Law.eval] using norm_integral_le_of_norm_le_const he

variable {P : Path} {r u v : ℝ}

theorem Evolves.symm (H : Evolves P r u v) : Evolves P.symm r u v := by
  intro T t ht
  have ht' := H T t ht
  have hf := H T.flip t ht
  have hh : Continuous (fun s => T.dd (-s)) := T.flip.continuous
  simp only [Path.symm,Law.average _ T.cont,Law.average _ T.continuous,integral_div,
    integral_add (P.rate_integrable T.continuous u t) (P.rate_integrable hh u t)]
  simp only [Test.flip] at hf
  linarith

theorem Law.symm_moment (M : Law) : M.symm.moment = M.moment :=
  M.even (continuous_id.pow 2) (fun x => neg_sq x)

theorem Control.symm (H : Control P) : Control P.symm := by
  unfold Control Law.remaining
  rw [show (P.symm.state 0).moment = (P.state 0).moment from Law.symm_moment _]
  exact Evolves.symm H

theorem Full.symm (H : Full P) : Full P.symm :=
  ⟨H.1.symm,(Law.symm_moment _).trans H.2⟩
end RegularCapacity.Columns
end
