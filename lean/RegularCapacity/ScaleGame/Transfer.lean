import RegularCapacity.ScaleGame.Average

/-!
# From a row-program optimum to the inequalities for the projected steps
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame Mesh Truncated
open scoped Real InnerProductSpace
variable {n : ℕ} {t : ℕ → ℝ} {b D ε h ζ L : ℝ}
  {S R W V E G A C : Fin n → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (F : Ladder n (Lp ℝ 2 μ)) {X Y Z U : Lp ℝ 2 μ}

variable {T : Set (Fin n → ℝ)} {δ : ℝ}

theorem transfer (hp : Setting ε D h) (hD : Components F Z L D)
    (hs : S ∈ scales n ε D) (hw : W ∈ simplex n)
    (hd : 0 ≤ δ) (hd' : 2*D*((4*n+3)*δ) ≤ h*ε^2/4)
    (ht : Controlled F Z L D δ T) (he : E ∈ T)
    (ho : ∀ E' ∈ T, weights S W ⬝ᵥ E ≤ weights S W ⬝ᵥ E') :
    Row F Z L ε h S W E := by
  have hpos : 0 ≤ (4*(n:ℝ)+3)*δ := by positivity
  constructor
  · obtain ⟨Y,hy,hY⟩ := ht.reverse E he
    refine ⟨Y,hy,fun i => ?_⟩
    have hi := ht.bounds E he i
    have h := square_bound (hD Y hy i) (sqrt_bound hp.large hi) hpos (hY i)
    rw [Real.sq_sqrt hi.1] at h
    exact h.trans (add_le_add le_rfl hd')
  intro Y hy
  obtain ⟨A,ha,hA⟩ := ht.forward Y hy
  have hf : W ⬝ᵥ heights S E ≤ W ⬝ᵥ heights S A := by
    rw [perspective,perspective]
    exact add_le_add le_rfl (ho A ha)
  refine hf.trans (compare hw fun i => ?_)
  have hi := ht.bounds A ha i
  have aux := square_bound (sqrt_bound hp.large hi) (hD Y hy i) hpos (hA i)
  rw [Real.sq_sqrt hi.1] at aux
  have hε := hp.pos.trans_le (hs i).1
  have hh : (A i - F.sizes (Y-Z) i ^ 2)/S i ≤ h*ε := by
    rw [div_le_iff₀ hε]
    have hx := mul_le_mul_of_nonneg_left (hs i).1 (mul_nonneg hp.part.1.le hp.pos.le)
    linarith only [hx,aux,hd',mul_nonneg hp.part.1.le (sq_nonneg ε)]
  rw [sub_div] at hh
  unfold heights H squares
  linarith only [hh]

theorem chosen_delta (hD : 1 ≤ D)
    (hd : δ ≤ ε^4 / (16*(4*n+3)*D^3)) :
    2*D*((4*n+3)*δ) ≤ mix ε D*ε^2/4 := by
  have hp : 0 < D := by linarith
  calc
    _ ≤ 2*D*((4*n+3)*(ε^4 / (16*(4*n+3)*D^3))) := by gcongr
    _ = mix ε D*ε^2/4 := by unfold mix;field_simp;ring

end RegularCapacity.ScaleGame
end

/-!
# The score accuracy required by the rational scan
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame Mesh Truncated
open scoped Real InnerProductSpace
variable {n : ℕ} {t : ℕ → ℝ} {b D ε h ζ L : ℝ}
  {S R W V E G A C : Fin n → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (F : Ladder n (Lp ℝ 2 μ)) {X Y Z U : Lp ℝ 2 μ}
open Regret
variable {j : ℕ} {s w e g : ℕ → Fin n → ℝ}

open GridObservation RationalGrid
variable {m : ℕ}

theorem endpoint_bound (ht : Times n t) (hs : Strict n t) : ‖endpoint ht hs‖ ≤ 3 := by
  have h := GridGame.standard_observation.unit
  rw [← lift_Z ht hs,LinearIsometry.norm_map] at h
  nlinarith only [h]

def tolerance (m : ℕ) := (1/(m:ℝ)^9)/16

theorem precision (hm : 16 ≤ m) : tolerance m ∈ Ioc (0:ℝ) 1 := by
  have h := RationalGrid.pos hm
  refine ⟨by unfold tolerance;positivity,?_⟩
  have hq := one_le_pow₀ (show 1 ≤ (m:ℝ) by linarith [Protection.size hm]) (n := 9)
  rw [tolerance,div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith only [hq]

abbrev Admits (hm : 16 ≤ m) (j : ℕ) (b : ℝ)
    (s w e g : ℕ → Fin (cut hm+1) → ℝ) :=
  Reports (row (times hm).positive) (nodes m (cut hm))
    (endpoint (times hm) (strict hm)) j b (16*m) (tolerance m) (16*m+3)
    (mix (tolerance m) (16*m+3)) s w e g

theorem accurate (hm : 16 ≤ m) (hb : b ∈ Icc (0:ℝ) 2)
    {s w e g : ℕ → Fin (cut hm+1) → ℝ}
    (hj : 0 < j) (hs : Admits hm j b s w e g) :
    RationalScan.Accurate hm b (returned j b s w e g) := by
  have hL : (0:ℝ) ≤ 16*m := by positivity
  have hp := setting (precision hm) (show 1 ≤ (16:ℝ)*m+3 by linarith)
  have h := error (times hm) hb hL hp
    (components _ hL (endpoint_bound (times hm) (strict hm))) hj hs
  refine h.trans ?_
  rw [RationalScan.error,tolerance]
  linarith only [show 0 ≤ 1/(m:ℝ)^9 by positivity]

end RegularCapacity.ScaleGame
end
