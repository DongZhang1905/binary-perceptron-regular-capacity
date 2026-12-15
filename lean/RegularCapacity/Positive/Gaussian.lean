import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The second and sixth moments of centered Gaussian increments

Differentiating G'(t) = vtG(t) gives the moment recurrence directly.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory ProbabilityTheory

def gen (v : NNReal) := mgf (fun x : ℝ => x) (gaussianReal 0 v)

theorem gen_derivative (v : NNReal) (n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv n (gen v)) (iteratedDeriv (n+1) (gen v) t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_mgf (X := fun x : ℝ => x)
    (μ := gaussianReal 0 v) (v := t) (by simp) n).hasDerivAt

theorem first (v : NNReal) :
    iteratedDeriv 1 (gen v) = fun t => (v:ℝ)*t*gen v t := by
  ext t
  rw [iteratedDeriv_one,gen,mgf_fun_id_gaussianReal]
  simp only [zero_mul,zero_add]
  have h := ((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2).exp
  simp at h
  have he : HasDerivAt (fun s : ℝ => Real.exp ((v:ℝ)*s^2/2)) _ t := h
  rw [he.deriv]
  ring

theorem recurrence (v : NNReal) (n : ℕ) :
    iteratedDeriv (n+2) (gen v) = fun t =>
      (v:ℝ)*(((n:ℝ)+1)*iteratedDeriv n (gen v) t+t*iteratedDeriv (n+1) (gen v) t) := by
  induction n with
  | zero =>
    ext t
    rw [iteratedDeriv_succ (n := 1)]
    conv_lhs => rw [first]
    have h := (((hasDerivAt_id' t).const_mul (v:ℝ)).mul
      (by simpa only [iteratedDeriv_zero] using gen_derivative v 0 t :
        HasDerivAt (gen v) (iteratedDeriv 1 (gen v) t) t))
    refine h.deriv.trans ?_
    simp only [iteratedDeriv_zero,Nat.cast_zero]
    ring
  | succ n ih =>
    ext t
    rw [show n.succ+2 = (n+2)+1 from rfl,iteratedDeriv_succ (n := n+2)]
    conv_lhs => rw [ih]
    have h := (((gen_derivative v n t).const_mul ((n:ℝ)+1)).add
      ((hasDerivAt_id' t).mul (gen_derivative v (n+1) t))).const_mul (v:ℝ)
    refine h.deriv.trans ?_
    push_cast
    ring

theorem gen_zero (v : NNReal) : iteratedDeriv 0 (gen v) 0 = 1 := by
  simp [gen,mgf_fun_id_gaussianReal]

theorem moment (v : NNReal) (n : ℕ) :
    (∫ x, x^n ∂gaussianReal 0 v) = iteratedDeriv n (gen v) 0 :=
  (iteratedDeriv_mgf_zero (X := fun x => x) (μ := gaussianReal 0 v) (by simp) n).symm

theorem second_moment (v : NNReal) : (∫ x, x^2 ∂gaussianReal 0 v) = (v:ℝ) := by
  rw [moment,recurrence v 0]
  simp [gen_zero]

theorem sixth_moment (v : NNReal) :
    (∫ x, x^6 ∂gaussianReal 0 v) = 15*(v:ℝ)^3 := by
  rw [moment,recurrence v 4,recurrence v 2,recurrence v 0]
  simp only [gen_zero]
  push_cast
  ring
end RegularCapacity.Positive
end
