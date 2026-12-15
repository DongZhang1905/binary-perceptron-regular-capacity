import RegularCapacity.GaussianDual.Endpoints

/-!
# A measurable maximizing response to every continuous terminal price
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}
open Columns Retiming
variable {P : Columns.Path} {D : Datum} {v : ℝ → ℝ} {ε : ℝ}
variable {l u m : ℝ}
variable {f p g : ℝ → ℝ}

theorem maximizer (hp : Continuous p) (z : ℝ) :
    ∃ y ∈ Icc (-1:ℝ) 1, ∀ x ∈ Icc (-1:ℝ) 1, x*z-p x ≤ y*z-p y :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    ((continuous_id.mul continuous_const).sub hp).continuousOn

def demand (hp : Continuous p) (z : ℝ) := (maximizer hp z).choose
def conjugate (hp : Continuous p) (z : ℝ) := demand hp z*z-p (demand hp z)

theorem range (hp : Continuous p) (z : ℝ) : demand hp z ∈ Icc (-1:ℝ) 1 :=
  (maximizer hp z).choose_spec.1

theorem dominates (hp : Continuous p) : Dominates (conjugate hp) p :=
  fun _ hx z => (maximizer hp z).choose_spec.2 _ hx

theorem increasing (hp : Continuous p) : Monotone (demand hp) := by
  intro x y h
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  have h₁ := dominates hp _ (range hp y) x
  have h₂ := dominates hp _ (range hp x) y
  unfold conjugate at h₁ h₂
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  linarith

theorem above (hp : Continuous p) (x y : ℝ) :
    conjugate hp x-conjugate hp y ≤ |x-y| := by
  have h := dominates hp _ (range hp x) y
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mpr (range hp x)) (abs_nonneg (x-y))
  rw [← abs_mul,one_mul] at h₁
  unfold conjugate at *
  linarith [(abs_le.mp h₁).2]

theorem lipschitz (hp : Continuous p) : LipschitzWith 1 (conjugate hp) := by
  apply lipschitzWith_iff_dist_le_mul.2
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  have h := above hp y x
  rw [abs_sub_comm y x] at h
  exact ⟨by linarith,above hp x y⟩

theorem convex (hp : Continuous p) : ConvexOn ℝ univ (conjugate hp) := by
  refine ⟨convex_univ,fun x _ y _ u v hu hv huv => ?_⟩
  let z := demand hp (u*x+v*y)
  have hz : z ∈ Icc (-1:ℝ) 1 := range hp _
  change z*(u*x+v*y)-p z ≤ u*conjugate hp x+v*conjugate hp y
  linarith only [mul_le_mul_of_nonneg_left (dominates hp z hz x) hu,
    mul_le_mul_of_nonneg_left (dominates hp z hz y) hv,congrArg (fun t => t*p z) huv]

theorem dual (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hpc : Continuous p) (hg : Continuous g) :
    mass P a b+(P.state a).eval (fun x => x*g x-conv k (conjugate hpc) 1 (g x)) ≤
      (P.state b).eval p :=
  boundary hp ha hab hb (lipschitz hpc) (convex hpc) (dominates hpc) hpc hg

end RegularCapacity.GaussianDual
end
