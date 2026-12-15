import RegularCapacity.Spectral.Conditioning
import RegularCapacity.Spectral.Mesh

/-!
# Independence after deleting a row or a column

The sample space is arbitrary. Independence of the individual entries
implies independence of each omitted vector and the matrix obtained by
zeroing those entries. Measurable inversion then gives the coefficients
needed in the two conditional quadratic-form estimates.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Matrix ι κ ℝ}

structure IndependentEntries (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) : Prop where
  meas : Measurable A
  indep : iIndepFun (fun p : ι × κ => fun ω => A ω p.1 p.2) μ

def masked (s : Finset (ι × κ)) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of (fun i j => if (i,j) ∈ s then A i j else 0)

def padEntries (s : Finset (ι × κ)) (x : s → ℝ) : Matrix ι κ ℝ :=
  Matrix.of (fun i j => if h : (i,j) ∈ s then x ⟨(i,j),h⟩ else 0)

omit [Fintype ι] [Fintype κ] in
theorem pad_continuous (s : Finset (ι × κ)) : Continuous (padEntries s) := by
  apply continuous_matrix
  intro i j
  by_cases he : (i,j) ∈ s
  · simp only [padEntries,Matrix.of_apply,dite_eq_left he]
    exact continuous_apply _
  · simp only [padEntries,Matrix.of_apply,dite_eq_right he]
    exact continuous_const

omit [Fintype ι] [Fintype κ] in
theorem pad_mask (A : Matrix ι κ ℝ) (s : Finset (ι × κ)) :
    padEntries s (fun ij => A ij.val.1 ij.val.2) = masked s A := by
  ext i j
  simp only [padEntries,masked,Matrix.of_apply]
  split <;> rfl

theorem IndependentEntries.blocks (h : IndependentEntries μ A)
    {s u : Finset (ι × κ)} (hs : Disjoint s u) :
    IndepFun (fun ω => masked s (A ω)) (fun ω => masked u (A ω)) μ := by
  have hm : ∀ p : ι × κ, Measurable (fun ω => A ω p.1 p.2) :=
    fun p => (continuous_id.matrix_elem p.1 p.2).measurable.comp h.meas
  have hi := h.indep.indepFun_finset s u hs hm
  have hp := hi.comp (pad_continuous s).measurable (pad_continuous u).measurable
  simpa only [Function.comp_def,pad_mask] using hp


omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem cont_row (i : ι) : Continuous (fun F : Matrix ι κ ℝ => F i) :=
  continuous_pi fun j => continuous_id.matrix_elem i j

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem cont_col (j : κ) : Continuous (fun F : Matrix ι κ ℝ => Fᵀ j) :=
  continuous_pi fun i => continuous_id.matrix_elem i j

theorem IndependentEntries.row (h : IndependentEntries μ A) (i : ι) :
    IndepFun (fun ω => keep i * A ω) (fun ω => A ω i) μ := by
  let s := Finset.univ.filter (fun p : ι × κ => p.1 ≠ i)
  let u := Finset.univ.filter (fun p : ι × κ => p.1 = i)
  have hs : Disjoint s u := by simp [s,u,Finset.disjoint_left]
  have h₁ : ∀ F : Matrix ι κ ℝ, masked s F = keep i * F := by
    intro F
    ext a b
    rw [keep,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,pivot_mul]
    simp [masked,s]
    split <;> simp_all
  have h₂ : ∀ F : Matrix ι κ ℝ, masked u F i = F i := by
    intro F
    ext b
    simp [masked,u]
  have hi := (h.blocks hs).comp measurable_id (cont_row i).measurable
  simpa only [Function.comp_def,id_eq,h₁,h₂] using hi

theorem IndependentEntries.col (h : IndependentEntries μ A) (j : κ) :
    IndepFun (fun ω => A ω * keep j) (fun ω => (A ω)ᵀ j) μ := by
  let s := Finset.univ.filter (fun p : ι × κ => p.2 ≠ j)
  let u := Finset.univ.filter (fun p : ι × κ => p.2 = j)
  have hs : Disjoint s u := by simp [s,u,Finset.disjoint_left]
  have h₁ : ∀ F : Matrix ι κ ℝ, masked s F = F * keep j := by
    intro F
    ext a b
    rw [keep,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,mul_pivot]
    simp [masked,s]
    split <;> simp_all
  have h₂ : ∀ F : Matrix ι κ ℝ, (masked u F)ᵀ j = Fᵀ j := by
    intro F
    ext a
    simp [masked,u]
  have hi := (h.blocks hs).comp measurable_id (cont_col j).measurable
  simpa only [Function.comp_def,id_eq,h₁,h₂] using hi


omit [Fintype κ] in
theorem cont_coeff (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :
    Continuous (fun F : Matrix ι κ ℝ => linCoeff F n B r) :=
  continuous_const.add ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_id)

theorem meas_invCol (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :
    Measurable (fun F : Matrix ι κ ℝ => invCol F n B r) :=
  measurable_inverse.comp (cont_coeff n B r).measurable

theorem meas_dropCol (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) (j : κ) :
    Measurable (fun F : Matrix ι κ ℝ => dropCol F n B r j) := by
  have hc : Continuous (fun F : Matrix ι κ ℝ => padded (linCoeff F n B r) j) :=
    ((continuous_const.matrix_mul (cont_coeff n B r)).matrix_mul continuous_const).add
      continuous_const
  have hi : Measurable (fun F : Matrix ι κ ℝ => (padded (linCoeff F n B r) j)⁻¹) :=
    measurable_inverse.comp hc.measurable
  have hh : Continuous (fun p : Matrix ι κ ℝ × Matrix κ κ ℝ =>
      rowResolvent p.1 (penalty ∘ r) (keep j * p.2 * keep j)) :=
    continuous_const.sub (((continuous_const.matrix_mul continuous_fst).matrix_mul
      ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const)).matrix_mul
      (continuous_fst.matrix_transpose.matrix_mul continuous_const))
  let _ : SecondCountableTopology (Matrix κ κ ℝ) := inferInstanceAs (SecondCountableTopology (κ → κ → ℝ))
  have hfinal := hh.measurable.comp (measurable_id.prodMk hi)
  exact hfinal

end RegularCapacity.Spectral
end
