import RegularCapacity.Flow.Identity

/-!
# An explicit path with a pointwise affinity floor
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ}
variable {M : Law} {p : ℝ → ℝ}

def score (M : Law) (F : Signal) := ∫ z, z.2 * F.f z ∂base M

theorem score_int (M : Law) (F : Signal) :
    Integrable (fun z => z.2 * F.f z) (base M) :=
  (Smoothing.first.comp_snd M.μ).mul_bdd F.measurable.aestronglyMeasurable
    (Eventually.of_forall F.bound)

theorem mean (M : Law) (F : Signal) (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ z, scale F t z ∂base M) = score M F := by
  have h₁ := scale_int M F ht
  have h₂ := score_int M F
  unfold base at h₁ h₂
  rw [score,base,integral_prod _ h₁,integral_prod _ h₂]
  exact integral_congr_ae (Eventually.of_forall fun x => (F.payoff x).identity ht)

theorem lower (M : Law) (F : Signal) (hs : s ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) s) :
    |score M F| ≤ Retiming.amplitude (path M F hs) (speed M F) t := by
  rw [← mean M F ⟨ht.1,ht.2.trans_lt hs.2⟩]
  exact amp M F hs ht

theorem initial (M : Law) (F : Signal) (hs : s ∈ Ico (0:ℝ) 1)
    (h : ∀ᵐ x ∂M.μ, (∫ g, F.f (x,g) ∂normal) = x) (hp : Continuous p) :
    ((path M F hs).state 0).eval p = M.eval p := by
  rw [path_eval _ _ _ (left_mem_Icc.mpr hs.1) hp,eval_eq M F hp zero_lt_one]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  have he (g) : position (F.row x) 0 g = x := by
    simp only [position,sub_zero,Real.sqrt_zero,zero_mul,
      normal_eq (F.payoff x).meas zero_lt_one,Real.sqrt_one,one_mul,zero_add]
    exact hx
  simp only [average,he,integral_const,probReal_univ,one_smul]

end RegularCapacity.Flow
end
