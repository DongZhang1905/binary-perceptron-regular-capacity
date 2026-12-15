import RegularCapacity.Spectral.Fixed

/-!
# Gordon trial point at a fixed time

The vectors g and h already include the factor 1 / √n. The expression
for the cost uses real division with value zero at a zero denominator.
The admissible set separately requires the corresponding coordinates
of w to vanish.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def moment (r g : ι → ℝ) := ∑ i, r i * g i ^ 2

def moment2 (r g : ι → ℝ) := moment (fun i => r i ^ 2) g

def trial (t X : ℝ) (r g : ι → ℝ) (i : ι) := t*√X*r i*g i

def trialCost (r w : ι → ℝ) := ∑ i, w i^2 / penalty (r i)

def Allowed (r w : ι → ℝ) (K : ℝ) : Prop :=
  energy w ≤ K ∧ ∀ i, r i = 0 → w i = 0

def auxiliary (n t : ℝ) (B : κ → ℝ) (r g : ι → ℝ) (h v : κ → ℝ) (w : ι → ℝ) :=
  let x := rootMat B *ᵥ v
  1 - t*avg n r*energy x + 2*√(energy x)*(g ⬝ᵥ w) +
    2*√(energy w)*(h ⬝ᵥ x) - trialCost (tilt r t) w

def primary (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) (v : κ → ℝ) (w : ι → ℝ) :=
  let x := rootMat B *ᵥ v
  1 - avg n r*energy x + 2*(w ⬝ᵥ A *ᵥ x) - trialCost r w

omit [DecidableEq ι] in
theorem moment2_nonneg (r g : ι → ℝ) : 0 ≤ moment2 r g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem energy_diagonal (r g : ι → ℝ) : energy (diagonal r *ᵥ g) = moment2 r g := by
  simp [energy,moment2,moment,Matrix.mulVec,dotProduct,diagonal_apply,mul_pow]

theorem energy_root {B : κ → ℝ} (hb : ∀ j, 0 < B j) (v : κ → ℝ) :
    energy (rootMat B *ᵥ v) = moment B v := by
  simp [rootMat,energy_diagonal,moment2,Real.sq_sqrt (hb _).le]

theorem root_twice {B : κ → ℝ} (hb : ∀ j, 0 < B j) (v : κ → ℝ) :
    rootMat B *ᵥ rootMat B *ᵥ v = diagonal B *ᵥ v := by
  rw [mulVec_mulVec,rootMat,diagonal_mul_diagonal]
  simp only [Real.mul_self_sqrt (hb _).le]

theorem root_pair (B v h : κ → ℝ) :
    v ⬝ᵥ rootMat B *ᵥ h = h ⬝ᵥ rootMat B *ᵥ v := by
  have he := dotProduct_transpose_mulVec (rootMat B) v h
  rwa [rootMat_T] at he

omit [DecidableEq ι] in
theorem trial_energy (t : ℝ) {X : ℝ} (hx : 0 ≤ X) (r g : ι → ℝ) :
    energy (trial t X r g) = t^2*X*moment2 r g := by
  simp only [energy,trial,moment2,moment,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [mul_pow,Real.sq_sqrt hx]; ring

omit [DecidableEq κ] in
theorem energy_add (x y : κ → ℝ) (z : ℝ) :
    energy (x + z • y) = energy x + 2*z*(x ⬝ᵥ y) + z^2*energy y := by
  simp only [energy,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring


theorem cost_scalar (a u g : ℝ) :
    2*u*(g*(u*a*g)) - (u*a*g)^2/penalty a = u^2*(a*g^2 + a^2*g^2) := by
  by_cases h : a = 0
  · simp [h]
  rw [penalty,div_div_eq_mul_div]
  field_simp
  ring

omit [DecidableEq ι] in
theorem trial_payoff (t : ℝ) {X : ℝ} (hx : 0 ≤ X) (r g : ι → ℝ) :
    2*√X*(g ⬝ᵥ trial t X r g) - trialCost (tilt r t) (trial t X r g) =
    X*(t*moment r g + t^2*moment2 r g) := by
  simp only [dotProduct,trialCost,trial,tilt,moment2,moment,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show t*√X*r i*g i = √X*(t*r i)*g i by ring,cost_scalar,Real.sq_sqrt hx]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem trial_support (t X : ℝ) (r g : ι → ℝ) (i : ι) (h : tilt r t i = 0) :
    trial t X r g i = 0 := by
  rw [trial,mul_right_comm t,mul_comm t,show r i*t = 0 by rw [mul_comm]; exact h]
  ring

def displaced (B v h : κ → ℝ) (W : ℝ) := v + √W • (rootMat B *ᵥ h)

omit [DecidableEq ι] in
theorem auxiliary_identity (n t : ℝ) {B : κ → ℝ} (r g : ι → ℝ) (h v : κ → ℝ)
    (hb : ∀ j, 0 < B j) (hv : energy v = 1) :
    let X := energy (rootMat B *ᵥ v)
    let W := energy (trial t X r g)
    auxiliary n t B r g h v (trial t X r g) =
    energy (displaced B v h W) +
      X*(t*(moment r g - avg n r) + t^2*moment2 r g*(1-moment B h)) := by
  intro X W
  have hw : W = t^2*X*moment2 r g := trial_energy t (energy_nonneg _) r g
  have hp := trial_payoff t (show 0 ≤ X from energy_nonneg _) r g
  change 1-t*avg n r*X + 2*√X*(g ⬝ᵥ trial t X r g) +
      2*√W*(h ⬝ᵥ rootMat B *ᵥ v) - trialCost (tilt r t) (trial t X r g) = _
  rw [displaced,energy_add,hv,root_pair,energy_root hb,Real.sq_sqrt (energy_nonneg _)]
  linarith only [hp,hw,congrArg (fun z => z*moment B h) hw]


theorem diagonal_dot (r g : ι → ℝ) : g ⬝ᵥ diagonal r *ᵥ g = moment r g := by
  simp only [dotProduct,Matrix.mulVec,diagonal_apply,moment]
  simp
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem whiten_quadratic (A : Matrix ι κ ℝ) (n : ℝ) {B : κ → ℝ}
    (r : ι → ℝ) (v : κ → ℝ) (hb : ∀ j, 0 < B j) :
    v ⬝ᵥ whiten A n B r *ᵥ v = energy v - avg n r*energy (rootMat B *ᵥ v) +
      moment (penalty ∘ r) (A *ᵥ rootMat B *ᵥ v) := by
  rw [whiten_eq A n r hb,add_mulVec,dotProduct_add,sub_mulVec,dotProduct_sub,
    one_mulVec,← energy_dot,diagonal_dot,congruence,← mulVec_mulVec,diagonal_dot,
    energy_root hb]
  simp only [moment,Finset.mul_sum,mul_assoc]

theorem primary_scalar {d w : ℝ} (x : ℝ) (hd : 0 ≤ d) (hw : d = 0 → w = 0) :
    2*(w*x)-w^2/d ≤ d*x^2 := by
  rcases hd.eq_or_lt with h|h
  · simp [hw h.symm,← h]
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ h]
  nlinarith [sq_nonneg (w-d*x)]

theorem primary_le (A : Matrix ι κ ℝ) (n : ℝ) {B v : κ → ℝ} {r w : ι → ℝ}
    {η K : ℝ} (hp : 0 < η) (had : Admissible n η B r) (hv : energy v = 1)
    (hw : Allowed r w K) :
    primary A n B r v w ≤ v ⬝ᵥ whiten A n B r *ᵥ v := by
  rw [whiten_quadratic A n r v (had.column_pos hp),hv,primary,add_sub_assoc]
  apply add_le_add le_rfl
  simp only [trialCost,dotProduct,moment,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he := penalty_facts hp (had.rows i)
  exact primary_scalar _ he.1.1 (fun z => hw.2 i (by rw [← he.2,z,zero_div]))


omit [DecidableEq κ] in
theorem gap_of_unit {F : Matrix κ κ ℝ} {c : ℝ}
    (h : ∀ v, energy v = 1 → c ≤ v ⬝ᵥ F *ᵥ v) : Gap F c := by
  intro v
  by_cases hv : v = 0
  · simp [hv,energy]
  have hp := energy_pos hv
  let a := (√(energy v))⁻¹
  have ha : a^2 * energy v = 1 := by
    rw [show a = (√(energy v))⁻¹ from rfl,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have he := h (a • v) (by rw [energy_smul,ha])
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq] at he
  apply le_of_mul_le_mul_left _ (by unfold a; positivity : 0 < a^2)
  rw [mul_left_comm,ha,mul_one]
  exact he

end RegularCapacity.Spectral
end
