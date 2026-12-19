import RegularCapacity.Midpoint.Compose

/-!
# The two covariances and the exchange of Gaussian inputs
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

theorem compose_score (hf : Link M N F) (hh : Link N K H) (a b : ℝ) :
    Cov (law M) (noise a b) (last F H) = a * score M F + b * score N H := by
  have hi : Integrable Prod.snd (base M) := Smoothing.first.comp_snd M.μ
  have hy := bounded_law (last_law hf hh)
  have hg : Integrable first (law M) := hi.comp_fst normal
  have hj : Integrable second (law M) := Smoothing.first.comp_snd (base M)
  have h₁ := hg.mul_bdd hy.measurable.aestronglyMeasurable hy.bound
  have h₂ := hj.mul_bdd hy.measurable.aestronglyMeasurable hy.bound
  have e₁ : (∫ z, first z * last F H z ∂law M) = score M F := hh.test hf.output hi
  have e₂ : (∫ z, second z * last F H z ∂law M) = score N H := hh.innovation hf.output
  simp only [Cov,noise,add_mul,mul_assoc]
  rw [integral_add (h₁.const_mul a) (h₂.const_mul b),integral_const_mul,
    integral_const_mul,e₁,e₂]

def exchange (p : Sample) : Sample := ((start p,second p),first p)

theorem exchange_law (M : Law) : MeasurePreserving exchange (law M) (law M) := by
  have ha := measurePreserving_prodAssoc M.μ normal normal
  have hr := (MeasurePreserving.id M.μ).prod (Measure.measurePreserving_swap
    (μ := normal) (ν := normal))
  exact ha.symm.comp (hr.comp ha)

theorem symmetry (hf : Link (P.state x) N F) (hh : Link N (P.state z) H)
    (hs : Stationary P x z) (hxz : x < z) {a : ℝ} (he : a^2 + a^2 = 1)
    (hc : mass P x z ≤ a * score (P.state x) F + a * score N H) :
    (last F H ∘ exchange) =ᵐ[law (P.state x)] last F H := by
  rw [← compose_score hf hh] at hc
  obtain ⟨S,_,hsig⟩ := Rigidity.deterministic (joint hf hh he) hs hxz hc
  filter_upwards [hsig,(exchange_law (P.state x)).quasiMeasurePreserving.ae hsig]
    with p hp hq
  change last F H (exchange p) = last F H p
  rw [hp,hq]
  apply congrArg S.f
  simp [pair,noise,exchange,start,first,second,add_comm]

end RegularCapacity.Midpoint
end
