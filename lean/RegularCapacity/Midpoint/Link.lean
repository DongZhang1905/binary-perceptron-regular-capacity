import RegularCapacity.Rigidity.Optimal

/-!
# Realizing an optimal transition by a measurable map on the product space
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Midpoint

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {M N K : Law} {F H : Signal}
variable {x y z : ℝ} {P : Columns.Path}

structure Link (M N : Law) (F : Signal) : Prop where
  output : MeasurePreserving F.f (base M) N.μ
  mean : ∀ᵐ x ∂M.μ, (∫ g, F.f (x,g) ∂normal) = x

theorem exists_link (hp : Full P) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hs : Stationary P x y) :
    ∃ F, Link (P.state x) (P.state y) F ∧ score (P.state x) F = mass P x y := by
  obtain ⟨ρ,hρ,h,hc⟩ := (Connector.maximum hp hx hxy hy hs).1
  obtain ⟨F,hf,he⟩ := Rigidity.deterministic h hs hxy hc.ge
  refine ⟨F,⟨⟨F.measurable,?_⟩,h.row_mean hf⟩,(h.score_eq hf).trans hc⟩
  rw [← h.input.map_eq,Measure.map_map F.measurable h.input.measurable]
  exact (h.output.congr (F.measurable.comp h.input.measurable) he).map_eq

def next (F : Signal) (X : Ω → ℝ) (p : Ω × ℝ) := F.f (X p.1,p.2)

theorem Link.law (h : Link M N F) (hp : MeasurePreserving X μ M.μ) :
    MeasurePreserving (next F X) (μ.prod normal) N.μ :=
  h.output.comp (hp.prod (MeasurePreserving.id normal))

theorem Link.test (h : Link M N F) (hp : MeasurePreserving X μ M.μ) (hi : Integrable Y μ) :
    (∫ p, Y p.1 * next F X p ∂μ.prod normal) = ∫ ω, Y ω * X ω ∂μ := by
  have hb := bounded_law (h.law hp)
  have hk := (hi.comp_fst normal).mul_bdd hb.measurable.aestronglyMeasurable hb.bound
  rw [integral_prod _ hk]
  apply integral_congr_ae
  filter_upwards [hp.quasiMeasurePreserving.ae h.mean] with ω hw
  simp only [next,integral_const_mul,hw]

theorem Link.innovation (_h : Link M N F) (hp : MeasurePreserving X μ M.μ) :
    Cov (μ.prod normal) Prod.snd (next F X) = score M F :=
  Polarization.pull (hp.prod (MeasurePreserving.id normal)) (score_int M F).aestronglyMeasurable

end RegularCapacity.Midpoint
end
