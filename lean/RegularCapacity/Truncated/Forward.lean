import RegularCapacity.Truncated.Reduce
import RegularCapacity.StochasticTail.Optimum

/-!
# Truncating the optimizer on the original Brownian space
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical GridObservation
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c L ρ : ℝ}
  {D X Y : Action.L2}
open Carry Stochastic StochasticTail
variable {P : Columns.Path} {x d : ℝ} {f : Integrand observations}

theorem column (ht : Times n t) (hc : Carry.Feasible observations Canonical.value P x f)
    (hb : 0 ≤ b) (ha : b^2 ≤ Canonical.value) :
    b • (grid ht).sizes (correction observations x f) ∈ body n t := by
  let D := correction observations x f
  obtain ⟨hp,_,hw⟩ := (Carry.equivalence observations).mp hc
  have h : Tail n t (fun i => b^2 * (grid ht).risk D i) := by
    refine (budget_iff ht).mpr ⟨P,hp,fun i hi => ?_⟩
    refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
    change Canonical.value * (grid ht).risk D i ≤ _
    rcases (Nat.zero_le i).eq_or_lt with rfl|hp'
    · rw [Ladder.full_risk,ht.start]
      exact hw.1
    rcases hi.eq_or_lt with rfl|hi
    · rw [Ladder.no_risk,ht.finish,mul_zero]; simp [capacityAt]
    rw [grid,node_error ht hp' hi]
    exact hw.2 (t i) (ht.range hi.le)
  have hm := ((grid ht).cells_iff ht (sq_nonneg b) D).mp h
  change (grid ht).sizes (√(b^2) • D) ∈ body n t at hm
  rwa [Real.sqrt_sq hb,Ladder.scale _ _ hb] at hm

theorem forward (ht : Times n t) (hs : Strict n t) (hc : Carry.Feasible observations Canonical.value P x f)
    (hb : 0 ≤ b) (ha : b^2 ≤ Canonical.value) (hd : 1 ≤ d) (hx : x ≤ 8*d) :
    Θ (row ht.positive) t (endpoint ht hs) b (16*d) ≤ b * (d^10)⁻¹ := by
  let D := correction observations x f
  let Y := Z+D
  have hu : Up Y := by
    have h := ((Carry.equivalence observations).mp hc).2.1
    filter_upwards [h,Lp.coeFn_add Z D] with ω hw he
    rw [show Y ω = _ from he]
    exact hw
  have hL : 0 ≤ 16*d := by linarith
  have he : ‖Y-truncate Y (16*d)‖ ≤ (d^10)⁻¹ :=
    (excess observations hc (v := 8*d) (by linarith) (by linarith)).trans
      (StochasticTail.scale hd le_rfl)
  apply reduce ht hs hb hL
  refine (common _ ht hb hL).mpr ⟨_,column ht hc hb ha,_,StochasticTail.box hu hL,fun i => ?_⟩
  have hh := triangle (grid ht) (truncate Y (16*d)-Z) (Y-Z) i
  rw [sub_sub_sub_cancel_right,show Y-Z = D by unfold Y;abel] at hh
  change _ ≤ b * (grid ht).sizes D i + _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl he)) hb

end RegularCapacity.Truncated
end

/-!
# The forward tolerance for every trial on the rational load grid
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical GridObservation
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c L ρ : ℝ}
  {D X Y : Action.L2}
open Carry Stochastic StochasticTail
variable {P : Columns.Path} {x d : ℝ} {f : Integrand observations}

theorem accuracy (ht : Times n t) (hs : Strict n t) (hb : b ∈ Icc (0:ℝ) 2)
    (ha : b^2 ≤ Canonical.value) (hd : 1 ≤ d) (h : 1/2 ≤ b ∨ 32 ≤ d) :
    Θ (row ht.positive) t (endpoint ht hs) b (16*d) ≤ 4/d^9 := by
  obtain ⟨P,x,f,hc⟩ := (Carry.maximum observations).1.2
  have hx : x ≤ 8*d := by
    rcases h with h|h
    · linarith only [hd,mean_le observations hc h ha]
    have hh := (mul_le_mul_of_nonneg_right Canonical.bounds.1
      (sq_nonneg x)).trans (mean_bound observations hc)
    have : x ≤ 256 := by nlinarith only [hh]
    linarith only [this,h]
  refine (forward ht hs hc hb.1 ha hd hx).trans ?_
  have hd' : 0 < d := by linarith
  rw [← div_eq_mul_inv,pow_succ,div_mul_eq_div_div]
  apply (div_le_iff₀ hd').mpr
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [hb.2]) (by positivity)

open RationalGrid

def test (hm : 16 ≤ m) (b : ℝ) :=
  Θ (row (times hm).positive) (nodes m (cut hm))
    (endpoint (times hm) (strict hm)) b (16*m)

theorem true_trial (hm : 16 ≤ m) (hb : b ∈ Icc (0:ℝ) 2)
    (ha : b^2 ≤ Canonical.value) (h : 1/2 ≤ b ∨ 32 ≤ m) :
    test hm b ≤ 4/(m:ℝ)^9 :=
  accuracy (times hm) (strict hm) hb ha (by exact_mod_cast (show 1 ≤ m by omega))
    (h.imp_right fun he => by exact_mod_cast he)

end RegularCapacity.Truncated
end
