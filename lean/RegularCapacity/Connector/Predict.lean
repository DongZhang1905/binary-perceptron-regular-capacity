import RegularCapacity.Connector.Joint

/-!
# Measurable bounded versions and testing conditional predictions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y : Ω → ℝ} {M N : Law} {F : Signal} {p : ℝ → ℝ}

variable {α : Type*} [mα : MeasurableSpace α] {Z : Ω → α}

def cap (x : ℝ) := max (-1) (min 1 x)

theorem cap_bound (x : ℝ) : ‖cap x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem cap_eq {x : ℝ} (hx : ‖x‖ ≤ 1) : cap x = x := by
  rw [Real.norm_eq_abs,abs_le] at hx
  rw [cap,min_eq_right hx.2,max_eq_right hx.1]

theorem factor (hz : Measurable Z) (hy : Bounded μ Y) :
    ∃ p : α → ℝ, Measurable p ∧ (∀ z, ‖p z‖ ≤ 1) ∧
      μ[Y | info Z] =ᵐ[μ] p ∘ Z := by
  obtain ⟨q,hq,he⟩ := StronglyMeasurable.exists_eq_measurable_comp (mY := mα) (f := Z)
    (stronglyMeasurable_condExp (μ := μ) (f := Y) (m := info Z))
  have hc : (fun ω => ‖μ[Y | info Z] ω‖) ≤ᵐ[μ] fun _ => (1:ℝ) := by
    refine (norm_condExp_le Y).trans ?_
    have hh := condExp_mono (m := info Z) hy.int.norm (integrable_const 1) hy.bound
    rwa [condExp_const hz.comap_le] at hh
  have hm : Continuous cap := by unfold cap; fun_prop
  refine ⟨cap ∘ q,hm.measurable.comp hq.measurable,fun _ => cap_bound _,?_⟩
  rw [he] at hc ⊢
  exact hc.mono fun _ h => (cap_eq h).symm

theorem predict (hz : Measurable Z) (hy : Bounded μ Y)
    {f : α → ℝ} (h : μ[Y | info Z] =ᵐ[μ] f ∘ Z)
    {p : α → ℝ} (hm : Measurable p) (hi : Integrable (p ∘ Z) μ) :
    (∫ ω, p (Z ω)*Y ω ∂μ) = ∫ ω, p (Z ω)*f (Z ω) ∂μ := by
  have hp : StronglyMeasurable[info Z] (p ∘ Z) :=
    (hm.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hk : Integrable ((p ∘ Z)*Y) μ :=
    hi.mul_bdd hy.measurable.aestronglyMeasurable hy.bound
  refine (integral_condExp (μ := μ) hz.comap_le (f := (p ∘ Z)*Y)).symm.trans ?_
  apply integral_congr_ae
  exact (condExp_mul_of_stronglyMeasurable_left hp hk hy.int).trans
    (EventuallyEq.rfl.mul h)

def Predicts (μ : Measure Ω) (X G Y : Ω → ℝ) (F : Signal) :=
  μ[Y | info (pair X G)] =ᵐ[μ] F.f ∘ pair X G

theorem Joint.signal (h : Joint μ X G Y M N) : ∃ F, Predicts μ X G Y F := by
  obtain ⟨q,hm,hb,hq⟩ := factor h.input.measurable h.last
  exact ⟨⟨q,hm,hb⟩,hq⟩

end RegularCapacity.Connector
end
