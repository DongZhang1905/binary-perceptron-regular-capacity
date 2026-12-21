import RegularCapacity.HeatSpace.Coordinate
import RegularCapacity.Flow.Signal

/-!
# Differentiation along a unit Gaussian line with a common integrable bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeatSpace

open MeasureTheory Filter Topology Set
open ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace Real
open Smoothing (normal)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {u : E} {p : E → ℝ}

def line (u : E) (p : E → ℝ) (z : E) (r : ℝ) := p (z + r • u)

def value (u : E) (p : E → ℝ) (t : ℝ) (z : E) :=
  ∫ r, line u p z (t+r) ∂normal

def change (u : E) (p : E → ℝ) (t : ℝ) (z : E) :=
  ∫ r, r * line u p z (t+r) ∂normal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem payoff (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (u z : E) :
    Flow.Payoff (line u p z) :=
  ⟨(hp.comp (continuous_const.add (continuous_id.smul continuous_const))).measurable,fun _ => hb _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem derivative (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (u z : E) (t : ℝ) :
    HasDerivAt (fun x => value u p x z) (change u p t z) t ∧ ‖change u p t z‖ ≤ 2 := by
  have hf := payoff hp hb u z
  have he : (fun x => value u p x z) = Heat.conv Heat.k (line u p z) 1 := by
    funext x
    simp only [Heat.normal_eq hf.meas zero_lt_one,Real.sqrt_one,one_mul,value]
  have hg : change u p t z = Heat.conv Heat.kx (line u p z) 1 t := by
    simp only [Heat.normal_first hf.meas zero_lt_one,Real.sqrt_one,div_one,one_mul,change]
  rw [he,hg]
  exact ⟨Heat.first hf.growth zero_lt_one _,by simpa using hf.dx zero_lt_one le_rfl le_rfl t⟩

theorem v_int (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (u : E) (t : ℝ) :
    Integrable (fun z : E × ℝ => line u p z.1 (t+z.2)) ((transverse u).prod normal) :=
  Flow.integ (by unfold line; fun_prop) (fun _ => hb _)

theorem c_int (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (u : E) (t : ℝ) :
    Integrable (fun z : E × ℝ => z.2 * line u p z.1 (t+z.2)) ((transverse u).prod normal) :=
  (Smoothing.first.comp_snd (transverse u)).mul_bdd
    (v_int hp hb u t).aestronglyMeasurable (Eventually.of_forall fun _ => hb _)

theorem mean_deriv (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (u : E) :
    HasDerivAt (fun t => ∫ z, value u p t z ∂transverse u)
      (∫ z, change u p 0 z ∂transverse u) 0 := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := value u p) (F' := change u p)
    (s := univ) univ_mem
    (Eventually.of_forall fun t => (v_int hp hb u t).integral_prod_left.aestronglyMeasurable)
    (v_int hp hb u 0).integral_prod_left (c_int hp hb u 0).integral_prod_left.aestronglyMeasurable
    (Eventually.of_forall fun z t _ => (derivative hp hb u z t).2)
    (integrable_const 2) (Eventually.of_forall fun z t _ => (derivative hp hb u z t).1)).2

end RegularCapacity.HeatSpace
end
