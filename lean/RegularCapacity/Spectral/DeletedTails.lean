import RegularCapacity.Spectral.Independence

/-!
# The two deleted quadratic-form events at one time

Take the union bound while each test is still restricted only by
the norm of its own deleted coefficient. The inverse bounds on the
full path will be applied after this step.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {A : Ω → Matrix ι κ ℝ} {n K ε q : ℝ} {B : κ → ℝ} {r : ι → ℝ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem entry_form (F : Matrix ι κ ℝ) (Y : Matrix κ κ ℝ) (i : ι) :
    (F*Y*Fᵀ) i i = F i ⬝ᵥ Y *ᵥ F i := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,dotProduct,Matrix.mulVec]

structure EntryTails (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) (n K ε q : ℝ) : Prop where
  ind : IndependentEntries μ A
  row : ∀ i, QuadTail μ (fun ω => A ω i) n K ε q
  col : ∀ j, QuadTail μ (fun ω => (A ω)ᵀ j) n K ε q

theorem EntryTails.row_bound (h : EntryTails μ A n K ε q) (hq : 0 ≤ q)
    (B : κ → ℝ) (r : ι → ℝ) (i : ι) :
    risk μ (fun ω => let Y := invCol (keep i * A ω) n B r
      Bound Y K → |(A ω*Y*(A ω)ᵀ) i i - Y.trace/n| ≤ ε) ≤ q := by
  let Y := fun F : Matrix ι κ ℝ => invCol F n B r
  have hy : Measurable Y := meas_invCol _ _ _
  have ha : Measurable (fun ω => keep i * A ω) :=
    (continuous_const.matrix_mul continuous_id).measurable.comp h.ind.meas
  have hi := (h.ind.row i).comp hy measurable_id
  have hm := (cont_row i).measurable.comp h.ind.meas
  have hp := (h.row i).condition hq (hy.comp ha) hm hi
  apply risk_transfer hp
  intro ω he _ hb
  rw [entry_form]
  exact he hb

theorem EntryTails.col_bound (h : EntryTails μ A n K ε q) (hq : 0 ≤ q)
    (B : κ → ℝ) (r : ι → ℝ) (j : κ) :
    risk μ (fun ω => let T := dropCol (A ω) n B r j
      Bound T K → |((A ω)ᵀ*T*A ω) j j - T.trace/n| ≤ ε) ≤ q := by
  let T := fun F : Matrix ι κ ℝ => dropCol F n B r j
  have ht : Measurable T := meas_dropCol _ _ _ j
  have ha : Measurable (fun ω => A ω * keep j) :=
    (continuous_id.matrix_mul continuous_const).measurable.comp h.ind.meas
  have hi := (h.ind.col j).comp ht measurable_id
  have hm := (cont_col j).measurable.comp h.ind.meas
  have hp := (h.col j).condition hq (ht.comp ha) hm hi
  apply risk_transfer hp
  intro ω he _ hb
  have h' := entry_form (A ω)ᵀ (dropCol (A ω) n B r j) j
  rw [transpose_transpose] at h'
  rw [h']
  simp only [Function.comp_apply,T,dropCol_erase] at he
  exact he hb


theorem EntryTails.deleted (h : EntryTails μ A n K ε q) (hq : 0 ≤ q)
    (B : κ → ℝ) (r : ι → ℝ) :
    risk μ (fun ω => InverseBounds (A ω) n K B r → DeletedForms (A ω) n ε B r) ≤
      (Fintype.card ι + Fintype.card κ : ℝ)*q := by
  rw [add_mul]
  apply risk_transfer (risk_and (risk_all (h.row_bound hq B r)) (risk_all (h.col_bound hq B r)))
  rintro ω ⟨hr,hc⟩ hi
  exact ⟨fun i => hr i (hi.leftDel i),fun j => hc j (hi.rightDel j)⟩

theorem EntryTails.mesh (h : EntryTails μ A n K ε q) (hq : 0 ≤ q)
    (B : κ → ℝ) (r : ι → ℝ) (s : Finset ℝ) :
    risk μ (fun ω => ∀ t ∈ s, InverseBounds (A ω) n K B (tilt r t) →
      DeletedForms (A ω) n ε B (tilt r t)) ≤
      s.card*((Fintype.card ι + Fintype.card κ : ℝ)*q) :=
  risk_finset s (P := fun t ω => InverseBounds (A ω) n K B (tilt r t) →
      DeletedForms (A ω) n ε B (tilt r t)) fun t _ => h.deleted hq B (tilt r t)

end RegularCapacity.Spectral
end
