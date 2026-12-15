import RegularCapacity.Spectral.Means

/-!
# Admissible diagonal tests

One positive cutoff controls both tails of the column weights. The
row test is scaled down as necessary to enforce the joint stability
condition. All bounds on the admissible set depend only on the cutoff.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {n η : ℝ} {w : κ → ℝ}

def cut (η x : ℝ) := min (1/η) (max η x)

theorem cut_limits (hp : 0 < η) (hs : η < 1) {x : ℝ} (hx : 0 ≤ x) :
    η ≤ cut η x ∧ cut η x ≤ 1/η ∧ cut η x ≤ x+η ∧
    cut η x ^ 2 ≤ x^2 + η^2 ∧ x^2 / cut η x ≤ x + η*x^2 := by
  have hlo : η ≤ 1/η := (le_div_iff₀ hp).mpr (by nlinarith)
  have hpx := hp.trans_le (le_min hlo (le_max_left η x))
  refine ⟨le_min hlo (le_max_left η x),min_le_left _ _,?_,?_,?_⟩
  · exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))
  · have he : cut η x ≤ max η x := min_le_right _ _
    have hl : 0 < cut η x := hpx
    rcases le_total η x with h|h
    · rw [max_eq_right h] at he
      nlinarith [sq_nonneg η]
    · rw [max_eq_left h] at he
      nlinarith [sq_nonneg x]
  · by_cases h : 1/η ≤ max η x
    · rw [cut,min_eq_left h,one_div, div_inv_eq_mul]
      nlinarith
    · rw [cut,min_eq_right (le_of_not_ge h)]
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg x)))
      rw [div_le_iff₀ (hp.trans_le (le_max_left η x)),sq]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hx

structure Weights (n : ℝ) (w : κ → ℝ) : Prop where
  pos : 0 < n
  card : (Fintype.card κ : ℝ) = n
  nonneg : ∀ j, 0 ≤ w j
  square : avg n (fun j => w j ^ 2) ≤ 1

theorem Weights.bounds (hw : Weights n w) (hp : 0 < η) (hs : η < 1) :
    let z := fun j => cut η (w j)
    η ≤ avg n z ∧ avg n z ≤ avg n w + η ∧ avg n w ≤ 1 ∧
    avg n (fun j => z j ^ 2) ≤ 1 + η^2 ∧
    avg n (fun j => w j ^ 2 / z j) ≤ avg n w + η := by
  have hc := fun j => cut_limits hp hs (hw.nonneg j)
  have hn := hw.pos
  have hm := avg_const_of_card hn hw.card
  refine ⟨?_,?_,avg_le_one hn hw.card hw.square,?_,?_⟩
  · exact (hm η).symm.le.trans (avg_mono hn.le fun j => (hc j).1)
  · have he := avg_mono hn.le fun j => (hc j).2.2.1
    rw [avg_add,hm] at he
    exact he
  · have he := avg_mono hn.le fun j => (hc j).2.2.2.1
    rw [avg_add,hm] at he
    exact he.trans (by linarith [hw.square])
  · have he := avg_mono hn.le fun j => (hc j).2.2.2.2
    rw [avg_add,avg_mul] at he
    exact he.trans (by nlinarith [hw.square])


def penalty (r : ℝ) := r/(1-r)

structure Admissible (n η : ℝ) (B : κ → ℝ) (r : ι → ℝ) : Prop where
  low : ∀ j, η/2 ≤ B j
  high : ∀ j, B j ≤ 1/η^2
  mean : avg n B = 1
  rows : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1-η)
  stable : avg n (fun j => (B j)^2) * avg n (fun i => (r i)^2) ≤ 1-η

theorem penalty_facts (hp : 0 < η) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1-η)) :
    penalty r ∈ Set.Icc (0 : ℝ) (1/η) ∧ penalty r / (1+penalty r) = r := by
  have hpos : 0 < 1-r := by linarith [hr.2]
  have hle : r ≤ 1 := by linarith [hr.2]
  refine ⟨⟨div_nonneg hr.1 hpos.le,?_⟩,?_⟩
  · rw [penalty,div_le_div_iff₀ hpos hp]
    nlinarith [hr.2]
  · have he : 1+penalty r = 1/(1-r) := by
      rw [penalty,add_div' _ _ _ hpos.ne']
      ring
    rw [he,penalty,one_div,div_inv_eq_mul,div_mul_cancel₀ _ hpos.ne']

/-- The scale is continuous in the row root mean square, including at zero. -/
def scale (η Z U : ℝ) := (1-η)*Z / max Z U

theorem scale_bounds (hp : 0 < η) (hs : η < 1) {Z U : ℝ} (hz : η ≤ Z) :
    0 < scale η Z U ∧ scale η Z U ≤ 1-η ∧
    scale η Z U * U ≤ (1-η)*Z := by
  have hz0 := hp.trans_le hz
  have hm := hz0.trans_le (le_max_left Z U)
  have hr := sub_pos.mpr hs
  have h : 0 < scale η Z U := div_pos (mul_pos hr hz0) hm
  refine ⟨h,(div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le),?_⟩
  exact (mul_le_mul_of_nonneg_left (le_max_right Z U) h.le).trans_eq
    (div_mul_cancel₀ _ hm.ne')


theorem Weights.admissible (hw : Weights n w) (hp : 0 < η) (hs : η < 1)
    {u : ι → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    let z := fun j => cut η (w j)
    let Z := avg n z
    let U := √(avg n (fun i => (u i)^2))
    Admissible n η (fun j => z j / Z) (fun i => scale η Z U * u i) := by
  intro z Z U
  obtain ⟨hz,hzu,hm,hz2,_⟩ := hw.bounds hp hs
  have hz0 : 0 < Z := hp.trans_le hz
  have hu2 : U^2 = avg n (fun i => (u i)^2) :=
    Real.sq_sqrt (avg_nonneg hw.pos.le fun i => sq_nonneg _)
  have hub : 0 ≤ U := Real.sqrt_nonneg _
  obtain ⟨ht,htb,hst⟩ := scale_bounds (U := U) hp hs hz
  have hc := fun j => cut_limits hp hs (hw.nonneg j)
  constructor
  · intro j
    rw [le_div_iff₀ hz0]
    have h2 : Z ≤ 2 := hzu.trans (by linarith)
    have hcut : η ≤ z j := (hc j).1
    nlinarith
  · intro j
    exact (div_le_div_of_nonneg_right (hc j).2.1 hz0.le).trans
      (by
        rw [div_div, sq]
        exact one_div_le_one_div_of_le (mul_pos hp hp) (mul_le_mul_of_nonneg_left hz hp.le))
  · rw [avg_div,div_self hz0.ne']
  · intro i
    exact ⟨mul_nonneg ht.le (hu i).1,(mul_le_of_le_one_right ht.le (hu i).2).trans htb⟩
  · simp only [div_pow,mul_pow,avg_div,avg_mul,← hu2]
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hz0)]
    have hcl : (1+η^2) * (1-η)^2 ≤ 1-η := by
      have h₁ : (1+η^2)*(1-η) ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg η) hp.le]
      nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hs.le)]
    calc
      _ ≤ (1+η^2) * (scale η Z U * U)^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hz2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ (1+η^2) * ((1-η)*Z)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.le hub) hst 2)
          (by positivity)
      _ ≤ _ := by
        rw [mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcl (sq_nonneg Z)

end RegularCapacity.Spectral
end
