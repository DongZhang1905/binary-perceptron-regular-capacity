import RegularCapacity.Connector.Step
import RegularCapacity.Columns.Mixture

/-!
# A constant speed arc for a variance step on any nonempty final interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open scoped Real
variable {x y r t s : ℝ}
open Retiming
variable {M N R : Law} {a b u : ℝ} {P Q : Columns.Path} {v w : ℝ → ℝ}

def fraction (s t : ℝ) := Flow.stop 1 ((t-s)/(1-s))

theorem unit (s t : ℝ) : fraction s t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem fraction_eq (hs : s < 1) (ht : t ∈ Icc s 1) : fraction s t = (t-s)/(1-s) := by
  have hp := sub_pos.mpr hs
  exact stop_eq ⟨div_nonneg (sub_nonneg.mpr ht.1) hp.le,(div_le_one hp).2 (by linarith [ht.2])⟩

def line (M N R : Law) (s : ℝ) : Columns.Path where
  state t := M.mix N (unit s t)
  rate _ := R
  continuous p hp := by
    simp only [Law.mix_eval _ _ _ hp]
    have h : Continuous (fraction s) := (stop_cont 1).comp (by fun_prop : Continuous
      (fun t => (t-s)/(1-s)))
    exact ((continuous_const.sub h).mul continuous_const).add (h.mul continuous_const)
  measurable _ _ := measurable_const

theorem first (M N R : Law) (s : ℝ) {p : ℝ → ℝ} (hp : Continuous p) :
    ((line M N R s).state s).eval p = M.eval p := by
  simp [line,Law.mix_eval _ _ _ hp,fraction,Flow.stop]

theorem last (M N R : Law) (hs : s < 1) {p : ℝ → ℝ} (hp : Continuous p) :
    ((line M N R s).state 1).eval p = N.eval p := by
  simp [line,Law.mix_eval _ _ _ hp,fraction_eq hs (right_mem_Icc.mpr hs.le),
    div_self (sub_pos.mpr hs).ne']

theorem Step.arc (h : Step M N) (hs : s < 1) :
    ∃ Q : Columns.Path, ∃ w, Arc Q w s 1 ∧
      (∀ p, Continuous p → (Q.state s).eval p = M.eval p) ∧
      (∀ p, Continuous p → (Q.state 1).eval p = N.eval p) := by
  obtain ⟨a,ha,R,h⟩ := h
  have hd := sub_pos.mpr hs
  refine ⟨line M N R s,fun _ => a/(1-s),⟨⟨fun _ => div_nonneg ha hd.le,
    measurable_const,integrable_const _⟩,?_⟩,fun _ => first _ _ _ _,fun _ => last _ _ _ hs⟩
  intro T t ht
  rw [first _ _ _ _ T.cont]
  change (M.mix N (unit s t)).eval _ - _ = 1/2*∫ _ in Ioc s t, a/(1-s)*R.eval T.dd
  rw [Law.mix_eval _ _ _ T.cont,fraction_eq hs ht,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr ht.1),smul_eq_mul]
  linear_combination (t-s)/(1-s) * h T

end RegularCapacity.Connector
end
