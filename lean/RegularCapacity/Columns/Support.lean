import RegularCapacity.Columns.Equation

/-!
# Support of the endpoints

The square test identifies the variance at every time. At unit
second moment the entire law is carried by the two signs.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
namespace Law
variable (M : Law)

theorem sq_integrable : Integrable (fun x => x^2) M.μ :=
  M.integrable (continuous_id.pow 2)

theorem sq_bound : ∀ᵐ x ∂M.μ, x^2 ≤ 1 := by
  filter_upwards [M.support] with x hx
  nlinarith [hx.1,hx.2]

theorem moment_range : M.moment ∈ Icc 0 1 := by
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  exact (integral_mono_ae M.sq_integrable (integrable_const (1:ℝ))
    M.sq_bound).trans_eq (M.const 1)

theorem zero_iff : M.moment = 0 ↔ ∀ᵐ x ∂M.μ, x = 0 := by
  rw [moment,eval,integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg _) M.sq_integrable]
  change (∀ᵐ x ∂M.μ, x^2 = 0) ↔ _
  simp

theorem sign_iff : M.remaining = 0 ↔ ∀ᵐ x ∂M.μ, x = 1 ∨ x = -1 := by
  have h0 : 0 ≤ᵐ[M.μ] (fun x => 1-x^2) := by
    filter_upwards [M.sq_bound] with x hx
    exact sub_nonneg.mpr hx
  have he : (∫ x, 1-x^2 ∂M.μ) = M.remaining := by
    rw [integral_sub (integrable_const _) M.sq_integrable]
    exact congrArg (fun t => t-M.moment) (M.const 1)
  rw [← he,integral_eq_zero_iff_of_nonneg_ae h0
    ((integrable_const _).sub M.sq_integrable)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    change 1-x^2 = 0 at hx
    exact sq_eq_one_iff.mp (sub_eq_zero.mp hx).symm
  · intro h
    filter_upwards [h] with x hx
    rcases hx with rfl|rfl <;> norm_num

end Law

variable {P : Path}

theorem Control.terminal (H : Control P) :
    ∀ᵐ x ∂(P.state 1).μ, x = 1 ∨ x = -1 := by
  rw [← Law.sign_iff,H.remaining ⟨zero_le_one,le_rfl⟩,sub_self,mul_zero]

def Full (P : Path) := Control P ∧ (P.state 0).moment = 0

theorem full_iff : Full P ↔ Evolves P 1 0 1 ∧ (∀ᵐ x ∂(P.state 0).μ, x = 0) := by
  rw [← Law.zero_iff]
  simp only [Full,Control,Law.remaining]
  constructor <;> rintro ⟨h,h₀⟩ <;> simp only [h₀,sub_zero] at h ⊢ <;> exact ⟨h,trivial⟩

theorem Full.moment (H : Full P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (P.state t).moment = t := by
  rw [(full_iff.mp H).1.moment ht,H.2]
  ring
end RegularCapacity.Columns
end
