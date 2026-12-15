import RegularCapacity.Obstruction.Seeds

/-!
# The exponential obstruction for fixed Lipschitz constants
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

universe u v
variable {C : Experiment.{u} → Prop} {a b c : ℝ} {N : ℕ}

def exponent (c L : ℝ) := c/(2*(1+L^2))

theorem absorb {n L l : ℝ} (hn : 0 < n) (hl : 0 ≤ l) (hl' : l ≤ L)
    (hc : 0 < c) (h : Real.log 2 ≤ exponent c L*n) :
    2*Real.exp (-(c*n/(1+l^2))) ≤ Real.exp (-(exponent c L*n)) := by
  conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  have he : 2*(exponent c L*n) = c*n/(1+L^2) := by
    unfold exponent
    field_simp
  have hv : c*n/(1+L^2) ≤ c*n/(1+l^2) := div_le_div_of_nonneg_left
    (by positivity) (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ hl hl' _))
  linarith

/-- Every sign vector meeting both thresholds must already lie in the low-cost event. -/
theorem fixed_lipschitz (h : Separated C a b c N) (hc : 0 < c) (L : ℝ) :
    ∃ d > 0, ∃ N₀ : ℕ, ∀ T : Trial.{u,v}, (∀ x, C (T.frozen x)) →
      N₀ ≤ T.e.n → |T.e.aspect-a| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  have hp : 0 < exponent c L := by unfold exponent; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log 2/exponent c L)
  refine ⟨_,hp,max n N,fun T hC hn' ha ht => ?_⟩
  rw [Nat.cast_max] at hn'
  obtain ⟨h₁,h₂⟩ := max_le_iff.1 hn'
  have h' := (div_le_iff₀' hp).1 (hn.le.trans h₁)
  exact (T.near_chance le_rfl le_rfl).trans
    ((T.seeded h hC h₂ ha).trans (absorb T.e.n_pos T.e.nonneg ht hc h'))

theorem obstruction (ha : 0 < a) (h : Excluded C a)
    (hD : ∀ e, C e → Concentration e.μ e.D e.n) :
    ∃ b > 0, ∀ L : ℝ, ∃ d > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, (∀ x, C (T.frozen x)) →
      N ≤ T.e.n → |T.e.aspect-a| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  obtain ⟨b,hb,c,hc,_,he⟩ := uniform_separation ha h hD
  exact ⟨b,hb,fixed_lipschitz he hc⟩

end RegularCapacity.Obstruction
end
