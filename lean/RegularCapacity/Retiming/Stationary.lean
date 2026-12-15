import RegularCapacity.Retiming.Optimality

/-!
# First variation and rigidity of the affinity along any alternative trajectory
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
open Remaining Bridge Tightness ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ}
variable (H : IsPreBrownianReal B μ)

def amplitude (Q : Columns.Path) (v : ℝ → ℝ) (x : ℝ) := Real.sqrt (v x)*Q.h x

def cross (P Q : Columns.Path) (v : ℝ → ℝ) (x : ℝ) := P.h x * amplitude Q v x

def linearPart (P Q : Columns.Path) (θ : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  P.h x^2 + 2*θ*(cross P Q v x-P.h x^2)

theorem amp_sq (Q : Columns.Path) (hv : Density v a b) (x : ℝ) :
    amplitude Q v x^2 = score Q v x := by
  rw [amplitude,mul_pow,Real.sq_sqrt (hv.nonneg x),score]

theorem amp_mem (Q : Columns.Path) (hv : Density v a b) :
    MemLp (amplitude Q v) 2 (volume.restrict (Ioc a b)) := by
  apply (memLp_two_iff_integrable_sq
    (hv.measurable.sqrt.mul Q.measurable_h).aestronglyMeasurable).2
  have hi := score_integrable Q hv le_rfl le_rfl
  exact hi.congr (Eventually.of_forall fun x => (amp_sq Q hv x).symm)

theorem cross_int (P Q : Columns.Path) (hv : Density v a b) :
    IntegrableOn (cross P Q v) (Ioc a b) := by
  have hi : MemLp P.h 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq P.measurable_h.aestronglyMeasurable).2 (P.integrable_sq _ _)
  exact hi.integrable_mul (amp_mem Q hv)

theorem linear_int (P Q : Columns.Path) (hv : Density v a b) (θ : ℝ) :
    IntegrableOn (linearPart P Q θ v) (Ioc a b) :=
  (P.integrable_sq _ _).add (((cross_int P Q hv).sub (P.integrable_sq _ _)).const_mul _)

theorem lower (P Q : Columns.Path) (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    linearPart P Q θ v x + (θ*(amplitude Q v x-P.h x))^2 ≤ gain P Q hv hθ x := by
  apply le_trans _ (affinity hv hθ P Q x)
  unfold linearPart cross amplitude
  exact le_of_eq (by ring)

theorem tangent (P Q : Columns.Path) (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    linearPart P Q θ v ≤ᵐ[volume.restrict (Ioc a b)] gain P Q hv hθ :=
  Eventually.of_forall fun x => le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (lower P Q hv hθ x)

def Stationary (P : Columns.Path) (a b : ℝ) : Prop :=
  ∀ (Q : Columns.Path) (v : ℝ → ℝ), Alternative P Q v a b →
    (∫ x in Ioc a b, cross P Q v x) ≤ spent P a b ∧
    (spent P a b ≤ ∫ x in Ioc a b, cross P Q v x →
       P.h =ᵐ[volume.restrict (Ioc a b)] amplitude Q v)

theorem stationary (hd : Optimum (natural H) (endpoint H) P D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : ∀ x ∈ Icc a b, row H D x < capacityAt P.h x) : Stationary P a b := by
  obtain ⟨θ,hθ,hh⟩ := local_optimum H hd ha hab hb hs
  intro Q v h
  have hv := h.toDensity
  have hi := linear_int P Q hv θ
  have hj := gain_integrable P Q hv hθ le_rfl le_rfl
  have h₀ := integral_mono_ae hi hj (tangent P Q hv hθ)
  have ht := hh Q v h
  have he : (∫ x in Ioc a b, linearPart P Q θ v x) =
      spent P a b + 2*θ*((∫ x in Ioc a b, cross P Q v x)-spent P a b) := by
    unfold linearPart spent
    erw [integral_add (P.integrable_sq a b)
      (((cross_int P Q hv).sub (P.integrable_sq _ _)).const_mul _),
      integral_const_mul,integral_sub' (cross_int P Q hv) (P.integrable_sq _ _)]
  have hp : 0 < 2*θ := mul_pos two_pos hθ.1
  have hu : ∫ x in Ioc a b, cross P Q v x ≤ spent P a b := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ hp
    linarith only [h₀,ht,he]
  refine ⟨hu,fun h' => ?_⟩
  rw [hu.antisymm h',sub_self,mul_zero,add_zero] at he
  have ha := (integral_eq_iff_of_ae_le hi hj (tangent P Q hv hθ)).mp
    (h₀.antisymm (ht.trans he.ge))
  filter_upwards [ha] with x hx
  have hz := lower P Q hv hθ x
  rw [hx] at hz
  have hh' : θ*(amplitude Q v x-P.h x) = 0 := sq_eq_zero_iff.1
    (le_antisymm (by linarith only [hz]) (sq_nonneg _))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hθ.1.ne')).symm

end RegularCapacity.Retiming
end
