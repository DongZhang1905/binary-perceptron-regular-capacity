import RegularCapacity.Spectral.Interval

/-!
# Integrated row variances and the interval form of the joint bound

The row power is computed directly from the entries of the noise map
and the matrix integrand. Passing from representatives to L² uses
almost-everywhere equalities for finitely many sums.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory
open scoped InnerProductSpace ENNReal
variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
variable {V : T → Matrix κ (ι × κ) ℝ} {n : ℝ}

omit [DecidableEq κ] [IsFiniteMeasure μ] in
theorem lp_sum_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : κ → Lp E 2 μ) (g : κ → T → E) (x : κ → ℝ) (hf : ∀ j, f j =ᵐ[μ] g j) :
    ∀ᵐ t ∂μ, (∑ j, x j • f j : Lp E 2 μ) t = ∑ j, x j • g j t := by
  have he : ∀ᵐ t ∂μ, ∀ j, (x j • f j : Lp E 2 μ) t = x j • g j t := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Lp.coeFn_smul (x j) (f j),hf j] with t ht hu
    exact ht.trans (congrArg (x j • ·) hu)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => x j • f j),he] with t ht hu
  rw [ht,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hu j

omit [IsFiniteMeasure μ] in
theorem lp_square_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 μ) (g : T → E) (hf : ∀ᵐ t ∂μ, f t = g t) :
    ‖f‖^2 = ∫ t, ‖g t‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with t ht
  rw [ht,real_inner_self_eq_norm_sq]

def noiseMatrix (n : ℝ) (x : κ → ℝ) : Matrix ι (ι × κ) ℝ :=
  Matrix.of fun i p => if p.1 = i then x p.2 / √n else 0

def integratedRow (μ : Measure T) (n : ℝ) (V : T → Matrix κ (ι × κ) ℝ)
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (i : ι) :=
  ∫ t, energy ((A*V t + noiseMatrix (ι := ι) n x) i) ∂μ

def instantaneous (n : ℝ) (V : T → Matrix κ (ι × κ) ℝ) (A : Matrix ι κ ℝ)
    (x : κ → ℝ) (i : ι) (t : T) :=
  (∑ j, A i j • rowVector V j t) + (∑ j, x j • direction n i j)


omit [Fintype ι] [MeasurableSpace T] in
theorem instantaneous_apply (n : ℝ) (V : T → Matrix κ (ι × κ) ℝ) (A : Matrix ι κ ℝ)
    (x : κ → ℝ) (i : ι) (t : T) :
    (instantaneous n V A x i t).ofLp = (A*V t + noiseMatrix (ι := ι) n x) i := by
  funext p
  obtain ⟨a,b⟩ := p
  simp only [instantaneous,PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul,direction_apply,Matrix.add_apply,Matrix.mul_apply,noiseMatrix,Matrix.of_apply]
  by_cases ha : i = a
  · simp [ha,rowVector,div_eq_mul_inv]
  · simp [ha,Ne.symm ha,rowVector]

omit [MeasurableSpace T] in
theorem instantaneous_energy (n : ℝ) (V : T → Matrix κ (ι × κ) ℝ) (A : Matrix ι κ ℝ)
    (x : κ → ℝ) (i : ι) (t : T) :
    ‖instantaneous n V A x i t‖^2 = energy ((A*V t + noiseMatrix (ι := ι) n x) i) := by
  rw [← real_inner_self_eq_norm_sq,inner_noise,instantaneous_apply,energy_dot]

theorem instantaneous_ae (hv : SquareIntegrable μ V) (n : ℝ) (A : Matrix ι κ ℝ)
    (x : κ → ℝ) (i : ι) :
    ∀ᵐ t ∂μ, (act A (lifted hv) i + noise (intervalFrame μ n) x i :
      Lp (NoiseSpace ι κ) 2 μ) t = instantaneous n V A x i t := by
  have ha := lp_sum_ae (lifted hv) (rowVector V) (A i) (fun j => (hv j).coeFn_toLp)
  have hb := lp_sum_ae (intervalFrame μ n i) (fun j _ => direction n i j) x
    (fun j => Lp.coeFn_const 2 μ (direction n i j))
  filter_upwards [ha,hb,Lp.coeFn_add (act A (lifted hv) i) (noise (intervalFrame μ n) x i)]
    with t ht hu hx
  exact hx.trans (congrArg₂ (· + ·) ht hu)

theorem integrated_row_eq (hv : SquareIntegrable μ V) (n : ℝ) (A : Matrix ι κ ℝ)
    (x : κ → ℝ) (i : ι) :
    ‖act A (lifted hv) i + noise (intervalFrame μ n) x i‖^2 = integratedRow μ n V A x i := by
  rw [lp_square_integral _ _ (instantaneous_ae hv n A x i),integratedRow]
  exact integral_congr_ae (Filter.Eventually.of_forall (instantaneous_energy n V A x i))

end RegularCapacity.Spectral
end
