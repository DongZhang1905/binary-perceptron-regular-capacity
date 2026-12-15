import RegularCapacity.Endpoint.Change

/-!
# Integrals of column energies and frozen row tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix MeasureTheory
open scoped InnerProductSpace

variable {ι κ S : Type*} [Fintype ι] [Fintype κ]
variable [MeasurableSpace S] {μ : Measure S}
variable {V : S → Matrix κ (ι × κ) ℝ} {p : ℝ}

theorem integrate_avg {f : ι → S → ℝ} (hf : ∀ i, Integrable (f i) μ) (n : ℝ) :
    Integrable (fun s => avg n (fun i => f i s)) μ ∧
    (∫ s, avg n (fun i => f i s) ∂μ) = avg n (fun i => ∫ s, f i s ∂μ) := by
  unfold avg
  refine ⟨(integrable_finsetSum _ (fun i _ => hf i)).div_const n,?_⟩
  rw [integral_div,integral_finsetSum _ (fun i _ => hf i)]

theorem sq_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 μ) (g : S → E) (he : ∀ᵐ s ∂μ, f s = g s) :
    Integrable (fun s => ‖g s‖^2) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) f f).congr
  filter_upwards [he] with s hs
  simp only [hs,real_inner_self_eq_norm_sq]

theorem col_energy (hv : SquareIntegrable μ V) (j : κ) :
    Integrable (fun s => energy (V s j)) μ ∧
    (∫ s, energy (V s j) ∂μ) = integratedGram μ V j j := by
  have he : ∀ᵐ s ∂μ, lifted hv j s = rowVector V j s := (hv j).coeFn_toLp
  have he' (s) : energy (V s j) = ‖rowVector V j s‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_noise,energy_dot]
    rfl
  simp only [he',gram_diag hv]
  exact ⟨sq_integrable _ _ he,(lp_square_integral _ _ he).symm⟩

theorem total_energy (hv : SquareIntegrable μ V) (n : ℝ) :
    Integrable (fun s => frobSq (V s)/n) μ ∧
    (∫ s, frobSq (V s)/n ∂μ) = (integratedGram μ V).trace/n := by
  have h := integrate_avg (f := fun j s => energy (V s j)) (fun j => (col_energy hv j).1) n
  simpa only [avg,frob_rows,Matrix.trace,diag_apply,(col_energy hv _).2] using h

variable [DecidableEq ι] [DecidableEq κ] [IsFiniteMeasure μ]

theorem row_energy (hv : SquareIntegrable μ V) (n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ)
    (i : ι) : Integrable (fun s => energy (diffusion n A (V s) x i)) μ := by
  simp only [diffusion,← instantaneous_energy]
  exact sq_integrable _ _ (instantaneous_ae hv n A x i)

theorem row_budget (hv : SquareIntegrable μ V) (hp : 0 < p)
    (n : ℝ) (d : ι → ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    Integrable (fun s => weightedRows n d A (V s) x) μ ∧
    (∫ s, weightedRows n d A (V s) x ∂μ) =
      avg n (fun i => d i*(p*integratedRow μ n V ((√p)⁻¹ • A) ((√p)⁻¹ • x) i)) := by
  have h := integrate_avg (f := fun i s => d i*energy (diffusion n A (V s) x i))
    (fun i => (row_energy hv n A x i).const_mul (d i)) n
  refine ⟨h.1,h.2.trans (avg_congr n ?_)⟩
  intro i
  rw [integral_const_mul,integratedRow,← integral_const_mul p]
  exact congrArg (d i * ·) (integral_congr_ae (Filter.Eventually.of_forall
    fun s => (scaled_row hp n A (V s) x i).symm))

omit [DecidableEq ι] [DecidableEq κ] [IsFiniteMeasure μ] in
theorem column_budget (hv : SquareIntegrable μ V) (n : ℝ)
    {z : κ → ℝ} {Z : S → κ → ℝ}
    (hz : ∀ᵐ s ∂μ, ∀ j, 0 < Z s j ∧ Z s j ≤ z j)
    (hi : Integrable (fun s => avg n (fun j => energy (V s j)/Z s j)) μ)
    (hn : 0 < n) : avg n (fun j => integratedGram μ V j j/z j) ≤
      ∫ s, avg n (fun j => energy (V s j)/Z s j) ∂μ := by
  have h := integrate_avg (f := fun j s => energy (V s j)/z j)
    (fun j => (col_energy hv j).1.div_const (z j)) n
  simp only [integral_div,(col_energy hv _).2] at h
  rw [← h.2]
  apply integral_mono_ae h.1 hi
  filter_upwards [hz] with s hs
  exact avg_mono hn.le (fun j => div_le_div_of_nonneg_left (energy_nonneg _) (hs j).1 (hs j).2)

end RegularCapacity.Endpoint
end
