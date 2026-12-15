import RegularCapacity.Retiming.Arc
import RegularCapacity.Columns.Concavity

/-!
# The rate measure of a mixture in variance time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}

def share (θ : ℝ) (v : ℝ → ℝ) (x : ℝ) := θ*v x/speed θ v x

variable (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1)
include hv hθ

theorem proportion (x : ℝ) : share θ v x ∈ Icc (0:ℝ) 1 := by
  have hp := speed_pos hv hθ x
  refine ⟨div_nonneg (mul_nonneg hθ.1.le (hv.nonneg x)) hp.le,(div_le_iff₀ hp).2 ?_⟩
  rw [one_mul,speed]
  linarith [hθ.2]

theorem distribute (x U V : ℝ) :
    speed θ v x*((1-share θ v x)*U + share θ v x*V) = (1-θ)*U+θ*(v x*V) := by
  have he : speed θ v x*share θ v x = θ*v x :=
    mul_div_cancel₀ _ (speed_pos hv hθ x).ne'
  unfold speed at *
  linear_combination (V-U)*he

def mixed (P Q : Columns.Path) (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1) : Columns.Path where
  state x := (P.state x).mix (Q.state x) (Ioo_subset_Icc_self hθ)
  rate x := (P.rate x).mix (Q.rate x) (proportion hv hθ x)
  continuous f hf := by
    simp only [Law.mix_eval (Ioo_subset_Icc_self hθ) _ _ hf]
    exact (continuous_const.mul (P.continuous f hf)).add
      (continuous_const.mul (Q.continuous f hf))
  measurable f hf := by
    simp only [Law.mix_eval (proportion hv hθ _) _ _ hf]
    have hs : Measurable (share θ v) := (measurable_const.mul hv.measurable).div
      (speed_density hv hθ).measurable
    exact ((measurable_const.sub hs).mul (P.measurable f hf)).add (hs.mul (Q.measurable f hf))

theorem mix_arc (hp : Evolves P 1 a b) (hq : Arc Q v a b) :
    Arc (mixed P Q hv hθ) (speed θ v) a b := by
  refine ⟨speed_density hv hθ,?_⟩
  intro f t ht
  have h₁ := hp f t ht
  have h₂ := hq.evolves f t ht
  have hi : IntegrableOn (fun s => (1-θ)*(P.rate s).eval f.dd) (Ioc a t) :=
    (P.rate_integrable f.continuous a t).const_mul _
  have hj := (weighted_integrable Q hv le_rfl ht.2 f.continuous).const_mul θ
  simp only [mixed,Law.mix_eval (Ioo_subset_Icc_self hθ) _ _ f.cont,
    Law.mix_eval (proportion hv hθ _) _ _ f.continuous,distribute hv hθ,integral_add hi hj,
    integral_const_mul]
  linear_combination (1-θ)*h₁ + θ*h₂

end RegularCapacity.Retiming
end
