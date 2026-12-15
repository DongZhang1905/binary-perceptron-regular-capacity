import RegularCapacity.Spectral.Trial

/-!
# A uniform positive lower bound in the auxiliary problem

The proof uses four scalar quadratic forms. Their tolerances and the
radius of the trial ball depend on the cutoff alone. For the geometric
step it suffices to take one inner product with the original vector.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {B : κ → ℝ} {r : ι → ℝ} {n η t ε : ℝ}

omit [DecidableEq κ] in
theorem displacement_lower {x y : κ → ℝ} (hp : 0 < η)
    (hy : energy y ≤ (1-η/2)*energy x) :
    η^2/16 * energy x ≤ energy (x+y) := by
  have hd : 2*((x+y) ⬝ᵥ x) = energy x - energy y + energy (x+y) := by
    simp only [energy_dot,add_dotProduct,dotProduct_add,dotProduct_comm y x]
    ring
  have hx := energy_nonneg x
  have hxy := energy_nonneg (x+y)
  have hl : η/4 * energy x ≤ (x+y) ⬝ᵥ x := by linarith
  have h := (pow_le_pow_left₀ (by positivity) hl 2).trans (sq_dot_le (x+y) x)
  rcases hx.eq_or_lt with hz|hs
  · rwa [← hz,mul_zero]
  exact le_of_mul_le_mul_right (by linarith only [h]) hs

omit [DecidableEq ι] in
theorem energy_root_bounds (h : Admissible n η B r) (hp : 0 < η)
    {v : κ → ℝ} (hv : energy v = 1) :
    energy (rootMat B *ᵥ v) ∈ Set.Icc (η/2) (1/η^2) := by
  refine ⟨?_,by simpa only [hv,mul_one] using h.root_bound hp v⟩
  rw [energy_root (h.column_pos hp)]
  calc
    _ = η/2 * energy v := by rw [hv,mul_one]
    _ ≤ _ := by
      rw [energy,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.low i) (sq_nonneg _)

omit [DecidableEq ι] in
theorem displaced_bound (had : Admissible n η B r) (hp : 0 < η)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {g : ι → ℝ} {h : κ → ℝ}
    (hprod : moment2 r g * moment2 B h ≤ 1-η/2) (v : κ → ℝ) :
    let X := energy (rootMat B *ᵥ v)
    let W := energy (trial t X r g)
    η^4/16 * X ≤ energy (displaced B v h W) := by
  intro X W
  have hW : 0 ≤ W := energy_nonneg _
  have hX : 0 ≤ X := energy_nonneg _
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hy : energy (√W • (diagonal B *ᵥ h)) ≤ (1-η/2)*X := by
    rw [energy_smul,Real.sq_sqrt hW,energy_diagonal,show W = t^2*X*moment2 r g from
      trial_energy t hX r g,mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (mul_nonneg (moment2_nonneg _ _) (moment2_nonneg _ _))
        ht').trans hprod) hX
  have he := had.root_bound hp (displaced B v h W)
  conv_lhs at he => rw [displaced,mulVec_add,mulVec_smul,root_twice (had.column_pos hp)]
  have hle := (displacement_lower hp (x := rootMat B *ᵥ v) hy).trans he
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hle
  change η^2/16 * X * η^2 ≤ _ at hle
  linarith


def gordonTol (η : ℝ) := min 1 (min (η/(2*(1/η^2+2))) (η^4/96))
def gordonGap (η : ℝ) := η^5/64
def trialBudget (η : ℝ) := 2*(1/η^2)

theorem gordonTol_pos (hp : 0 < η) : 0 < gordonTol η := by unfold gordonTol; positivity

theorem gordonGap_pos (hp : 0 < η) : 0 < gordonGap η := by unfold gordonGap; positivity

structure Moments (n ε : ℝ) (B : κ → ℝ) (r g : ι → ℝ) (h : κ → ℝ) : Prop where
  row : |moment r g - avg n r| ≤ ε
  rowSq : |moment2 r g - avg n (fun i => r i ^ 2)| ≤ ε
  col : |moment B h - avg n B| ≤ ε
  colSq : |moment2 B h - avg n (fun j => B j ^ 2)| ≤ ε

variable {g : ι → ℝ} {h : κ → ℝ}
omit [DecidableEq ι] [DecidableEq κ] in
theorem Moments.product (hm : Moments n (gordonTol η) B r g h)
    (had : Admissible n η B r) (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hp : 0 < η) :
    moment2 r g ≤ 2 ∧ moment2 r g * moment2 B h ≤ 1-η/2 := by
  let ε := gordonTol η
  obtain ⟨hb,hr⟩ := had.second hn hc hp
  have h₁ := (abs_le.mp hm.rowSq).2
  have h₂ := (abs_le.mp hm.colSq).2
  have he : 0 ≤ ε := (gordonTol_pos hp).le
  have ht : ε ≤ 1 := min_le_left _ _
  have hu : ε ≤ η/(2*(1/η^2+2)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at hu
  have hj : moment2 r g ≤ 2 := by linarith only [hr.2,h₁,ht]
  refine ⟨hj,?_⟩
  have ha := mul_le_mul_of_nonneg_left h₂ (moment2_nonneg r g)
  have hb' := mul_le_mul_of_nonneg_right h₁ (le_trans zero_le_one hb.1)
  linarith only [ha,hb',had.stable,hu,mul_le_mul_of_nonneg_right hj he,
    mul_le_mul_of_nonneg_right hb.2 he]

omit [DecidableEq ι] [DecidableEq κ] in
theorem Moments.error (hm : Moments n (gordonTol η) B r g h)
    (had : Admissible n η B r) (hp : 0 < η)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hj : moment2 r g ≤ 2) :
    -(η^4/32) ≤ t*(moment r g - avg n r) + t^2*moment2 r g*(1-moment B h) := by
  have he := (gordonTol_pos hp).le
  have hu : gordonTol η ≤ η^4/96 := (min_le_right _ _).trans (min_le_right _ _)
  have ha := (abs_le.mp hm.row).1
  have hb := (abs_le.mp hm.col).2
  rw [had.mean] at hb
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have hd := (mul_le_of_le_one_left (moment2_nonneg r g) ht').trans hj
  linarith only [hu,mul_le_mul_of_nonneg_left ha ht.1,
    mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg t) (moment2_nonneg r g)),
    mul_le_mul_of_nonneg_right ht.2 he,mul_le_mul_of_nonneg_right hd he]


omit [DecidableEq ι] in
/-- The trial ball and the lower bound are uniform in the unit vector,
time, dimension, and the two admissible arrays. -/
theorem Moments.trial_bound (hm : Moments n (gordonTol η) B r g h)
    (had : Admissible n η B r) (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hp : 0 < η) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : κ → ℝ) (hv : energy v = 1) :
    ∃ w, Allowed (tilt r t) w (trialBudget η) ∧
      gordonGap η ≤ auxiliary n t B r g h v w := by
  let X := energy (rootMat B *ᵥ v)
  let W := energy (trial t X r g)
  have hX : 0 ≤ X := energy_nonneg _
  obtain ⟨hx,hx'⟩ := energy_root_bounds had hp hv
  obtain ⟨hj,hprod⟩ := hm.product had hn hc hp
  refine ⟨trial t X r g,⟨?_,trial_support t X r g⟩,?_⟩
  · rw [trial_energy t hX,mul_right_comm]
    have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    exact mul_le_mul ((mul_le_of_le_one_left (moment2_nonneg r g) ht').trans hj)
      hx' hX (by norm_num)
  · rw [auxiliary_identity n t r g h v (had.column_pos hp) hv]
    have hdisp : η^4/16 * X ≤ energy (displaced B v h W) :=
      displaced_bound had hp ht hprod v
    have he := mul_le_mul_of_nonneg_left (hm.error had hp ht hj) hX
    calc
      gordonGap η = η^4/32 * (η/2) := by unfold gordonGap; ring
      _ ≤ η^4/32 * X := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ _ := by linarith only [he,hdisp]

end RegularCapacity.Spectral
end
