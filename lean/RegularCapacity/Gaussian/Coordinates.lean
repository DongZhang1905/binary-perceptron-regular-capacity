import RegularCapacity.Gaussian.Entries

/-!
# From iid matrix entries to the standard Euclidean Gaussian
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Matrix Spectral
open Smoothing (normal)
open scoped Real
variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n K R ε : ℝ} {d : ℕ}
variable {A : Ω → Matrix ι κ ℝ}
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
variable {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ} {M : ℝ} {z : ℝ → ℝ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def euclidean (d : ℕ) := (Measure.pi (fun _ : Fin d => normal)).map
  (EuclideanSpace.equiv (Fin d) ℝ).symm

theorem joint [IsProbabilityMeasure μ] {X : Fin d → Ω → ℝ} (h : Standard μ X) :
    HasLaw (fun ω => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => X j ω)) (euclidean d) μ := by
  let ν := Measure.pi (fun _ : Fin d => normal)
  have h₁ : HasLaw (fun ω j => X j ω) ν μ := by
    have hm := fun i => (h.law i).aemeasurable
    refine ⟨AEMeasurable.of_eval hm,?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp h.indep]
    simp only [(h.law _).map_eq,ν]
  have h₂ : HasLaw (EuclideanSpace.equiv (Fin d) ℝ).symm (euclidean d) ν :=
    ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.aemeasurable,rfl⟩
  exact h₂.comp h₁

def flatten (e : ι × κ ≃ Fin d) (n : ℝ) (B : Matrix ι κ ℝ) : E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => √n*B (e.symm k).1 (e.symm k).2)

def matrixOf (e : ι × κ ≃ Fin d) (n : ℝ) (x : E d) : Matrix ι κ ℝ :=
  Matrix.of (fun i j => x (e (i,j))/√n)

theorem recover (e : ι × κ ≃ Fin d) (hn : 0 < n) (B : Matrix ι κ ℝ) :
    matrixOf e n (flatten e n B) = B := by
  ext i j
  change √n*B (e.symm (e (i,j))).1 (e.symm (e (i,j))).2/√n = B i j
  rw [e.symm_apply_apply,mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hn).ne']

theorem flatten_law [IsProbabilityMeasure μ] (ha : Entries μ A n) (e : ι × κ ≃ Fin d) :
    HasLaw (fun ω => flatten e n (A ω)) (euclidean d) μ :=
  joint (ha.standard.precomp e.symm.injective)

end RegularCapacity.Gaussian
end
