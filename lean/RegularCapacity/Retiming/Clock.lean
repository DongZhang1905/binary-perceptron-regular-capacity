import RegularCapacity.Retiming.Density

/-!
# The variance clock for a mixture with a positive fraction of the original path
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}

def speed (θ : ℝ) (v : ℝ → ℝ) (x : ℝ) := 1-θ+θ*v x

def time (θ a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  (1-θ)*x + θ*(a+cum a b v x)

structure Change (v : ℝ → ℝ) (a b : ℝ) (T : ℝ ≃o ℝ) : Prop extends Density v a b where
  start : T a = a
  finish : T b = b
  diff : ∀ l r, a ≤ l → l ≤ r → r ≤ b → T r - T l = ∫ x in Ioc l r, v x

variable (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1)
include hv hθ

theorem speed_pos (x : ℝ) : 0 < speed θ v x :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hθ.2) (mul_nonneg hθ.1.le (hv.nonneg _))

theorem speed_density : Density (speed θ v) a b :=
  ⟨fun x => (speed_pos hv hθ x).le,measurable_const.add (measurable_const.mul hv.measurable),
    (integrable_const _).add (hv.integrable.const_mul _)⟩

theorem strict : StrictMono (time θ a b v) := fun _ _ h =>
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hv.mono h.le)) hθ.1.le)

theorem onto : Function.Surjective (time θ a b v) := by
  have hc : Continuous (time θ a b v) := (continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_const.add hv.cont))
  have hp := sub_pos.2 hθ.2
  apply hc.surjective
  · apply tendsto_atTop_mono (f := fun x : ℝ => (1-θ)*x+θ*a)
    · intro x
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (integral_nonneg hv.nonneg)) hθ.1.le)
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hp)
  apply tendsto_atBot_mono (f := fun x : ℝ => (1-θ)*x+θ*(a+∫ s in Ioc a b, v s))
  · intro x
    have h := hv.mono (le_max_right b x)
    rw [hv.end_value (le_max_left _ _)] at h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hθ.1.le)
  exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hp)

def clock (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (strict hv hθ) (onto hv hθ)

theorem change (ht : (∫ x in Ioc a b, v x) = b-a) :
    Change (speed θ v) a b (clock hv hθ) := by
  refine ⟨speed_density hv hθ,?_,?_,?_⟩
  · change time θ a b v a = a
    rw [time,cum_start]
    ring
  · change time θ a b v b = b
    rw [time,cum_eq le_rfl,ht]
    ring
  · intro l r hl hlr hr
    change time θ a b v r-time θ a b v l = _
    have hi : IntegrableOn (fun x => θ*v x) (Ioc l r) := (hv.part hl hr).const_mul _
    unfold speed time
    rw [integral_add (integrable_const _) hi,setIntegral_const,Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.2 hlr),smul_eq_mul,integral_const_mul,← hv.diff hl hlr hr]
    ring

end RegularCapacity.Retiming
end
