import RegularCapacity.Spectral.Comparison

/-!
# A finite mesh in time

The positive semidefinite part of the whitened coefficient increases
with time. A one-sided mesh therefore suffices for the gap, without
any bound on the norm of the random matrix. A row deletion is handled
by setting its weight to zero and accounting for the change of center.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

structure TimeMesh (s : Finset ℝ) (δ : ℝ) : Prop where
  inside : ∀ u ∈ s, u ∈ Set.Icc (0 : ℝ) 1
  cover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ s, u ≤ t ∧ t-u ≤ δ

theorem time_mesh {δ : ℝ} (hd : 0 < δ) : ∃ s, TimeMesh s δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  refine ⟨(Finset.range (m+1)).image (fun i : ℕ => (i:ℝ)/m),?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ⟨by positivity,(div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hi')⟩
  · intro t ht
    have hmt : t*m ≤ m := mul_le_of_le_one_left hp.le ht.2
    let i := ⌊t*m⌋₊
    have hi : i ≤ m := Nat.floor_le_of_le hmt
    refine ⟨i/m,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩,
      (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ht.1 hp.le)),?_⟩
    have hl : t*m < (i:ℝ)+1 := Nat.lt_floor_add_one _
    rw [sub_le_comm,le_div_iff₀ hp]
    linarith [(div_lt_iff₀ hd).mp hm]

variable {A : Matrix ι κ ℝ} {n η M t u δ c : ℝ} {B : κ → ℝ} {r : ι → ℝ}

theorem penalty_mono {x y : ℝ} (h : x ≤ y) (hy : y < 1) : penalty x ≤ penalty y := by
  rw [penalty,penalty,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

omit [DecidableEq ι] in
theorem moment_mono {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) (g : ι → ℝ) :
    moment a g ≤ moment b g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hab i) (sq_nonneg _)

theorem Gap.advance (h : Gap (whiten A n B (tilt r u)) c)
    (had : Admissible n η B r) (hp : 0 < η) (hn : 0 < n)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ≤ t) (hd : t-u ≤ δ) :
    Gap (whiten A n B (tilt r t)) (c-δ*M*(1/η^2)) := by
  apply gap_of_unit
  intro v hv
  have hq := h v
  rw [whiten_quadratic _ _ _ _ (had.column_pos hp),hv,mul_one] at hq
  rw [whiten_quadratic _ _ _ _ (had.column_pos hp),hv]
  have hpay : ∀ i, (penalty ∘ tilt r u) i ≤ (penalty ∘ tilt r t) i :=
    fun i => penalty_mono (mul_le_mul_of_nonneg_right hu (had.rows i).1) (had.tilt_le hp ht i)
  have hav := had.row_mean hn hp hm
  have hd' := (sub_nonneg.mpr hu).trans hd
  have he := mul_le_mul (mul_le_mul hd hav.2 hav.1 hd')
    (energy_root_bounds had hp hv).2 (energy_nonneg _) (mul_nonneg hd' (hav.1.trans hav.2))
  rw [show avg n (tilt r u) = u*avg n r from avg_mul n u r] at hq
  rw [show avg n (tilt r t) = t*avg n r from avg_mul n t r]
  linarith only [hq,he,moment_mono hpay (A *ᵥ rootMat B *ᵥ v)]


def eraseWeight (r : ι → ℝ) (i j : ι) := if j = i then 0 else r j

omit [DecidableEq κ] in
theorem Admissible.erase (h : Admissible n η B r) (hn : 0 < n) (i : ι) :
    Admissible n η B (eraseWeight r i) := by
  have hl : ∀ j, eraseWeight r i j ∈ Set.Icc 0 (r j) := by
    intro j
    rw [eraseWeight]
    split
    · exact ⟨le_rfl,(h.rows j).1⟩
    · exact ⟨(h.rows j).1,le_rfl⟩
  refine ⟨h.low,h.high,h.mean,fun j => ⟨(hl j).1,(hl j).2.trans (h.rows j).2⟩,?_⟩
  apply le_trans _ h.stable
  exact mul_le_mul_of_nonneg_left
    (avg_mono hn.le fun j => pow_le_pow_left₀ (hl j).1 (hl j).2 2)
    (avg_nonneg hn.le fun _ => sq_nonneg _)

theorem avg_erase (n : ℝ) (r : ι → ℝ) (i : ι) :
    avg n r - avg n (eraseWeight r i) = r i / n := by
  rw [← avg_sub,avg]
  have he : ∀ j, r j - eraseWeight r i j = if j = i then r j else 0 := by
    intro j
    unfold eraseWeight
    split <;> simp
  simp [he]

theorem keep_vec (i j : ι) (x : ι → ℝ) :
    (keep i *ᵥ x) j = if j = i then 0 else x j := by
  rw [keep,sub_mulVec,one_mulVec,Pi.sub_apply,pivot]
  simp [Matrix.mulVec,dotProduct,diagonal_apply]
  split <;> simp_all

theorem moment_erase (t : ℝ) (r x : ι → ℝ) (i : ι) :
    moment (penalty ∘ tilt (eraseWeight r i) t) x =
    moment (penalty ∘ tilt r t) (keep i *ᵥ x) := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,eraseWeight,tilt,keep_vec]
  split <;> simp [penalty]

theorem Gap.erase (i : ι) (h : Gap (whiten A n B (tilt (eraseWeight r i) t)) c)
    (had : Admissible n η B r) (hp : 0 < η) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Gap (whiten (keep i*A) n B (tilt r t)) (c-1/n*(1/η^2)) := by
  apply gap_of_unit
  intro v hv
  have hq := h v
  rw [whiten_quadratic _ _ _ _ (had.column_pos hp),hv,mul_one,moment_erase,
    show avg n (tilt (eraseWeight r i) t) = t*avg n (eraseWeight r i) from avg_mul _ _ _] at hq
  rw [whiten_quadratic _ _ _ _ (had.column_pos hp),hv,← mulVec_mulVec,
    show avg n (tilt r t) = t*avg n r from avg_mul _ _ _]
  have he : t * (avg n r - avg n (eraseWeight r i)) ≤ 1/n := by
    rw [avg_erase,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (had.tilt_le hp ht i).le hn.le
  have hx := mul_le_mul he (energy_root_bounds had hp hv).2 (energy_nonneg _) (by positivity)
  linarith only [hq,hx]

end RegularCapacity.Spectral
end
