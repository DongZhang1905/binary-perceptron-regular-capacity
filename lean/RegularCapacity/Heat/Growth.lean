import RegularCapacity.Heat.Envelope

/-!
# A common integrable bound for payoffs of at most quadratic growth
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}
variable {C : ℝ}

structure Growth (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ C ≥ 0, ∀ y, ‖f y‖ ≤ C*(1+y^2)

theorem of_bound (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ C) : Growth f := by
  have hn := (norm_nonneg _).trans (hb 0)
  exact ⟨hf,C,hn,fun y => (hb y).trans (le_mul_of_one_le_right hn (le_add_of_nonneg_right (sq_nonneg _)))⟩

theorem of_lipschitz {K : NNReal} (hf : LipschitzWith K f) : Growth f := by
  refine ⟨hf.continuous.measurable,‖f 0‖+K,by positivity,fun y => ?_⟩
  have h := hf.dist_le_mul y 0
  rw [dist_eq_norm,dist_zero_right,Real.norm_eq_abs y] at h
  have ha : |y| ≤ 1+y^2 := by rw [abs_le]; constructor <;> nlinarith
  linarith only [norm_le_norm_sub_add (f y) (f 0),h,mul_le_mul_of_nonneg_left ha K.coe_nonneg,
    mul_nonneg (norm_nonneg (f 0)) (sq_nonneg y)]

def bound (C d L y : ℝ) := (factor d L * coeff d L * C) * ((1+y^2)^2*bell L y)

theorem bound_integrable (hL : 0 < L) (C : ℝ) :
    Integrable (bound C d L) := by
  have h (n : ℕ) : Integrable (fun y : ℝ => y^n * bell L y) := by
    simpa only [bell,Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (b := (4*L)⁻¹) (by positivity)
        (s := (n:ℝ)) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  refine ((((h 0).add ((h 2).const_mul 2)).add (h 4)).const_mul (factor d L * coeff d L * C)).congr ?_
  apply Eventually.of_forall
  intro y
  simp only [bound,Pi.add_apply]
  ring

def Controlled (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {d L t x : ℝ}, 0 < d → d ≤ t → t ≤ L → |x| ≤ L → ∀ y,
    ‖p t x y‖ ≤ (factor d L * (1+y^2))*(coeff d L*bell L y)

theorem times {p : ℝ → ℝ → ℝ → ℝ} (h : Controlled p)
    (hf : ∀ y, ‖f y‖ ≤ C*(1+y^2))
    (hd : 0 < d) (ht : d ≤ t) (hu : t ≤ L) (hx : |x| ≤ L) (y : ℝ) :
    ‖p t x y*f y‖ ≤ bound C d L y := by
  rw [norm_mul]
  apply le_trans (mul_le_mul (h hd ht hu hx y) (hf y) (norm_nonneg _)
    ((norm_nonneg _).trans (h hd ht hu hx y)))
  unfold bound
  exact le_of_eq (by ring)

end RegularCapacity.Heat
end
