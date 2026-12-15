import RegularCapacity.Bridge.Local

/-!
# Time inversion around a deterministic observation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}

omit [IsProbabilityMeasure μ] in
theorem two_times {X Y : NNReal → Ω → ℝ}
    (hx : IsPreBrownianReal X μ) (hy : IsPreBrownianReal Y μ) (s t : NNReal) :
    IdentDistrib (fun ω => (X s ω,X t ω)) (fun ω => (Y s ω,Y t ω)) μ μ := by
  let I : Finset NNReal := {s,t}
  let i : I := ⟨s,by simp [I]⟩
  let j : I := ⟨t,by simp [I]⟩
  exact ((hx.hasLaw I).identDistrib (hy.hasLaw I)).comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

def mirrorTime (t u : NNReal) (ω : Ω) := (u:ℝ)/t*obs H (t^2/u) ω

omit [IsProbabilityMeasure μ] in
theorem inverted (ht : 0 < t) : IsPreBrownianReal (mirrorTime H t) μ := by
  have hp := ((motion H).smul (pow_ne_zero 2 ht.ne')).inv
  apply hp.congr
  intro u
  apply Eventually.of_forall
  intro ω
  dsimp only [mirrorTime]
  rw [NNReal.coe_pow, Real.sqrt_sq t.coe_nonneg,← div_eq_mul_one_div]
  ring

omit [IsProbabilityMeasure μ] in
/-- If s = t²/q, the process inverted about t fixes B(t) and turns
B(s) into (t/q) B(q), in joint law with B(t). -/
theorem inverse_law (ht : 0 < t) (hq : 0 < q) :
    IdentDistrib (fun ω => (obs H t ω,obs H (t^2/q) ω))
      (fun ω => (obs H t ω,(t:ℝ)/q*obs H q ω)) μ μ := by
  have e₁ : mirrorTime H t t = obs H t := by
    ext ω
    simp only [mirrorTime,show t^2/t = t by field_simp,
      div_self (NNReal.coe_ne_zero.mpr ht.ne'),one_mul]
  have e₂ : mirrorTime H t (t^2/q) = (fun ω => (t:ℝ)/q*obs H q ω) := by
    ext ω
    simp only [mirrorTime,show t^2/(t^2/q) = q by field_simp,NNReal.coe_div,NNReal.coe_pow]
    have := NNReal.coe_pos.mpr ht
    have := NNReal.coe_pos.mpr hq
    field_simp
  have h := two_times (motion H) (inverted H ht) t (t^2/q)
  rw [e₁,e₂] at h
  exact h

end RegularCapacity.Bridge
end
