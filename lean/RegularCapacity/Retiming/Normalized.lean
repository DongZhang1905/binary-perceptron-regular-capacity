import RegularCapacity.Retiming.Parameter

/-!
# A common clock for matching the original affinity, including zero budget
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}

def mass (P : Columns.Path) (a b : ℝ) := Real.sqrt (spent P a b)

theorem mass_sq (P : Columns.Path) (a b : ℝ) : mass P a b ^ 2 = spent P a b :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

def Matches (P : Columns.Path) (v : ℝ → ℝ) (a b : ℝ) : Prop :=
  P.h =ᵐ[volume.restrict (Ioc a b)] (fun x => mass P a b*Real.sqrt (v x))

theorem unit_constant (hab : a < b) : UnitSpeed (fun _ => 1/(b-a)) a b := by
  refine ⟨⟨fun _ => one_div_nonneg.mpr (sub_nonneg.mpr hab.le),measurable_const,
    integrable_const _⟩,hab.le,?_⟩
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.2 hab.le),
    smul_eq_mul,mul_div_cancel₀ _ (sub_ne_zero.2 hab.ne')]

theorem match_exists (P : Columns.Path) (hab : a < b) :
    ∃ v, UnitSpeed v a b ∧ Matches P v a b := by
  have hn : 0 ≤ spent P a b := integral_nonneg fun _ => sq_nonneg _
  rcases hn.eq_or_lt with hz|hp
  · refine ⟨_,unit_constant hab,?_⟩
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) (P.integrable_sq a b)).1 hz.symm
    filter_upwards [he] with x hx
    simp only [mass,← hz,Real.sqrt_zero,zero_mul]
    exact sq_eq_zero_iff.mp hx
  let v := fun x => P.h x ^ 2/spent P a b
  have hv : UnitSpeed v a b := by
    refine ⟨⟨fun x => div_nonneg (sq_nonneg _) hp.le,P.sq_measurable.div measurable_const,
      (P.integrable_sq a b).div_const _⟩,hab.le,?_⟩
    unfold v
    rw [integral_div]
    exact div_self hp.ne'
  refine ⟨v,hv,Eventually.of_forall fun x => ?_⟩
  dsimp [mass,v]
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (P.range _).1,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 hp).ne']

theorem UnitSpeed.equal {f : ℝ → ℝ} {c : ℝ} (hv : UnitSpeed v a b)
    (hf : Measurable f) (he : ∀ᵐ x ∂volume.restrict (Ioc a b),
      Real.sqrt (v x)*f (cum a b v x) = Real.sqrt (v x)*c) :
    ∀ᵐ y ∂volume.restrict (Ioc (0:ℝ) 1), f y = c := by
  rw [← hv.push,ae_map_iff hv.toDensity.mono.measurable.aemeasurable
    (measurableSet_eq_fun hf measurable_const),weighted,ae_withDensity_iff hv.measurable.ennreal_ofReal]
  filter_upwards [he] with x hx
  intro h
  have hp : 0 < v x := not_le.mp (mt ENNReal.ofReal_eq_zero.mpr h)
  exact mul_left_cancel₀ (Real.sqrt_pos.2 hp).ne' hx

end RegularCapacity.Retiming
end
