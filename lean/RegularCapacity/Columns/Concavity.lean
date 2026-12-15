import RegularCapacity.Columns.Mixture
import RegularCapacity.Projection.Link

/-!
# Joint concavity of affinity and a lower bound on every mixed tail
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Projection

theorem cross_product {a b c d u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : u^2 ≤ a*b) (k : v^2 ≤ c*d) :
    2*u*v ≤ a*d+c*b := by
  have he := mul_le_mul h k (sq_nonneg _) (mul_nonneg ha hb)
  have hn : 0 ≤ a*d+c*b := by positivity
  nlinarith only [he,hn,sq_nonneg (a*d-c*b)]

theorem mix_sq {a b c d u v θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : u^2 ≤ a*b) (k : v^2 ≤ c*d) :
    ((1-θ)*u+θ*v)^2 ≤ ((1-θ)*a+θ*c)*((1-θ)*b+θ*d) := by
  have he := cross_product ha hb hc hd h k
  have hp := mul_nonneg (sub_nonneg.mpr hθ.2) hθ.1
  linarith only [mul_le_mul_of_nonneg_left he hp,
    mul_le_mul_of_nonneg_left h (sq_nonneg (1-θ)),mul_le_mul_of_nonneg_left k (sq_nonneg θ)]

variable {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)

theorem Path.concave (P Q : Path) (t : ℝ) :
    (1-θ)*P.h t+θ*Q.h t ≤ (P.mix Q hθ).h t := by
  have he : ((1-θ)*P.h t+θ*Q.h t)^2 ≤ (P.mix Q hθ).h t ^ 2 := by
    apply (formula _ _).2
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hf,c,hc,C,hb⟩ := hz
    have hp (x) := hc.trans_le (hb x).1
    have hi : Continuous (fun x => (z x)⁻¹) := hf.inv₀ fun x => (hp x).ne'
    change _ ≤ ((P.state t).mix (Q.state t) hθ).eval z *
      ((P.rate t).mix (Q.rate t) hθ).eval (fun x => (z x)⁻¹)
    rw [Law.mix_eval hθ _ _ hf,Law.mix_eval hθ _ _ hi]
    apply mix_sq hθ (integral_nonneg fun x => (hp x).le)
      (integral_nonneg fun x => (inv_pos.mpr (hp x)).le)
      (integral_nonneg fun x => (hp x).le) (integral_nonneg fun x => (inv_pos.mpr (hp x)).le)
    · exact trial_bound _ _ ⟨hf,c,hc,C,hb⟩
    · exact trial_bound _ _ ⟨hf,c,hc,C,hb⟩
  nlinarith only [he,((P.mix Q hθ).range t).1]

theorem Path.mix_capacity (P Q : Path) (r : ℝ) :
    (1-θ)^2 * capacityAt P.h r + θ^2 * capacityAt Q.h r ≤ capacityAt (P.mix Q hθ).h r := by
  have hp := (P.integrable_sq r 1).const_mul ((1-θ)^2)
  have hq := (Q.integrable_sq r 1).const_mul (θ^2)
  unfold capacityAt
  rw [← integral_const_mul,← integral_const_mul,← integral_add hp hq]
  refine integral_mono (hp.add hq) ((P.mix Q hθ).integrable_sq r 1) (fun t => ?_)
  have h₁ := mul_nonneg (sub_nonneg.2 hθ.2) (P.range t).1
  have h₂ := mul_nonneg hθ.1 (Q.range t).1
  have hh := pow_le_pow_left₀ (add_nonneg h₁ h₂) (P.concave hθ Q t) 2
  change (1-θ)^2 * P.h t ^ 2 + θ^2 * Q.h t ^ 2 ≤ (P.mix Q hθ).h t ^ 2
  linarith only [hh,mul_nonneg h₁ h₂]

end RegularCapacity.Columns
end
