import RegularCapacity.Projection.Constraints
import RegularCapacity.Spectral.Diagonal

/-!
# One nonnegative terminal state at all prediction times

No weak topology or countability of the tail constraints is required.
The approximate corrections are only used as bounded witnesses in the
nested closed convex sets. The strongly converging sequence consists of
the nearest points of those sets.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open Spectral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {a A : ℝ} {tail : ℝ → ℝ} {Z : Lp ℝ 2 μ} {F : Past (Lp ℝ 2 μ)}

theorem terminal_limit (ha : 0 < a)
    (h : ∀ ε > 0, ∃ D, Within F a A tail D ∧ deficit (Z+D) ≤ ε) :
    ∃ D, Within F a A tail D ∧ ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω := by
  let S := fun n => target F a A tail Z (accuracy n)
  have hs : Antitone S := by
    intro i j hij D hD
    obtain ⟨hw,he⟩ := target_iff.mp hD
    have ht : accuracy j ≤ accuracy i :=
      div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (i:ℝ)+1)
        (add_le_add (Nat.cast_le.mpr hij) le_rfl)
    exact target_iff.mpr ⟨hw,he.trans ht⟩
  have hb : ∀ n, ∃ D ∈ S n, ‖D‖^2 ≤ A/a := by
    intro n
    obtain ⟨D,hD⟩ := h _ (accuracy_pos n)
    exact ⟨D,target_iff.mpr hD,(le_div_iff₀ ha).mpr ((mul_comm _ _).le.trans hD.1.1)⟩
  obtain ⟨D,hD⟩ := nested_limit (S := S) (fun _ => target_closed _ _ _ _ _ _)
    (fun _ => target_convex F ha.le A tail Z _) hs hb
  have hz : deficit (Z+D) ≤ 0 := ge_of_tendsto accuracy_zero
    (Eventually.of_forall fun n => (target_iff.mp (hD n)).2)
  have he := deficit_zero (le_antisymm hz (deficit_nonneg _))
  refine ⟨D,(hD 0).1,?_⟩
  filter_upwards [he,Lp.coeFn_add Z D] with ω hω he'
  exact hω.trans_eq he'

def Feasible (G : Information Ω) (Z : Lp ℝ 2 μ) (a A : ℝ) (tail : ℝ → ℝ) :=
  ∃ D : Lp ℝ 2 μ, (∀ᵐ ω ∂μ, 0 ≤ Z ω + D ω) ∧
    a*(∫ ω, D ω^2 ∂μ) ≤ A ∧ ∀ r ∈ Set.Icc (0:ℝ) 1,
      a*(∫ ω, (D ω-(μ[D | G.sigma r]) ω)^2 ∂μ) ≤ tail r

theorem feasible_of_approx {G : Information Ω} (ha : 0 < a)
    (h : ∀ ε > 0, ∃ D, Within (G.past μ) a A tail D ∧ deficit (Z+D) ≤ ε) :
    Feasible G Z a A tail := by
  obtain ⟨D,hw,hz⟩ := terminal_limit ha h
  exact ⟨D,hz,(G.within_iff _ _ _ _).mp hw⟩

end RegularCapacity.Projection
end
