import RegularCapacity.Polarization.Optimal
import RegularCapacity.Midpoint.Rates

/-!
# A closed convex class of Brownian corrections with two-sided response bounds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Response

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}

abbrev Paths := NNReal → ℝ

def sample (ω : Ω) (t : NNReal) := obs H t ω

omit [IsProbabilityMeasure μ] in
theorem sample_meas : Measurable (sample H) := Measurable.of_eval (obs_meas H)

def Ordered (x y : Paths) : Prop :=
  0 ≤ y 0 - x 0 ∧ Monotone (fun t => y t - x t)

theorem Ordered.nonneg {x y : Paths} (h : Ordered x y) (t : NNReal) : 0 ≤ y t - x t :=
  h.1.trans (h.2 (show 0 ≤ t by positivity))

structure Shape (p : Paths → ℝ) : Prop where
  measurable : Measurable p
  bounded : ∃ C ≥ 0, ∀ x, ‖p x‖ ≤ C
  slope : ∀ x y, Ordered x y → 0 ≤ p x - p y ∧ p x - p y ≤ y 1 - x 1

def simple (H : IsPreBrownianReal B μ) : Set (Lp ℝ 2 μ) :=
  {D | ∃ p, Shape p ∧ ⇑D =ᵐ[μ] p ∘ sample H}

def admissible (H : IsPreBrownianReal B μ) := closure (simple H)

omit [IsProbabilityMeasure μ] in
theorem zero : (0 : Lp ℝ 2 μ) ∈ simple H := by
  refine ⟨fun _ => 0,⟨measurable_const,⟨0,le_rfl,fun _ => norm_zero.le⟩,?_⟩,Lp.coeFn_zero _ _ _⟩
  exact fun _ _ h => by simpa only [sub_self,le_refl,true_and] using h.nonneg 1

variable {p q : Paths → ℝ} {a b : ℝ}

theorem Shape.mix (hp : Shape p) (hq : Shape q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=1) : Shape (fun x => a*p x+b*q x) := by
  obtain ⟨C,hC,hp'⟩ := hp.bounded
  obtain ⟨D,hD,hq'⟩ := hq.bounded
  refine ⟨(measurable_const.mul hp.measurable).add (measurable_const.mul hq.measurable),
    ⟨a*C+b*D,by positivity,?_⟩,?_⟩
  · intro x
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp' x) ha) (mul_le_mul_of_nonneg_left (hq' x) hb)
  intro x y h
  obtain ⟨h₁,h₂⟩ := hp.slope x y h
  obtain ⟨h₃,h₄⟩ := hq.slope x y h
  constructor
  · linarith only [mul_nonneg ha h₁,mul_nonneg hb h₃]
  linarith only [mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left h₄ hb,
    congrArg (· * (y 1-x 1)) he]

omit [IsProbabilityMeasure μ] in
theorem convex : Convex ℝ (admissible H) := by
  apply Convex.closure
  rintro D ⟨p,hp,he⟩ W ⟨q,hq,hw⟩ a b ha hb hab
  refine ⟨_,hp.mix hq ha hb hab,?_⟩
  filter_upwards [he,hw,Lp.coeFn_add (a • D) (b • W),
    Lp.coeFn_smul a D,Lp.coeFn_smul b W] with ω h₁ h₂ h₃ h₄ h₅
  simp only [h₃,Pi.add_apply,h₄,h₅,Pi.smul_apply,smul_eq_mul,h₁,h₂,Function.comp_apply]

end RegularCapacity.Response
end
