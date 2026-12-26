import RegularCapacity.Extension.Seeds

/-!
# Reserving one coordinate for exact normalization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}
variable {θ : ℝ} {x y : Vec q} {i : Fin q}

def atCoord (i : Fin q) (x : Vec q) (r : ℝ) : Vec q := Function.update x i r

theorem atCoord_sub (i : Fin q) (x y : Vec q) (u v : ℝ) :
    atCoord i x u - atCoord i y v = atCoord i (x-y) (u-v) := by
  ext j
  by_cases h : j = i
  · simp [atCoord,h]
  simp [atCoord,h]

theorem energy_update (i : Fin q) (x : Vec q) (r : ℝ) :
    energy (atCoord i x r) = r^2 + (energy x - (x i)^2) := by
  have h := Finset.mem_univ i
  unfold energy
  rw [← Finset.add_sum_erase _ _ h,← Finset.add_sum_erase _ (fun j => (x j)^2) h]
  simp only [atCoord,Function.update_self,add_sub_cancel_left]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

theorem gap_update (i : Fin q) (x y : Vec q) (u v : ℝ) :
    gap (atCoord i x u) (atCoord i y v) ≤ gap x y + |u-v| := by
  rw [gap,atCoord_sub,length,energy_update]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (length_nonneg _) (abs_nonneg _),?_⟩
  rw [gap,add_sq,length_sq,sq_abs]
  linarith [mul_nonneg (length_nonneg (x-y)) (abs_nonneg (u-v)),sq_nonneg ((x-y) i)]

theorem erase_small (i : Fin q) (x : Vec q) : length (atCoord i x 0) ≤ length x := by
  apply Real.sqrt_le_sqrt
  rw [energy_update,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact sub_le_self _ (sq_nonneg _)

def contract (i : Fin q) (θ : ℝ) (x : Vec q) : Vec q :=
  atCoord i ((1-θ) • clipBall q (√(q:ℝ)) x) 0

theorem contract_length (i : Fin q) (hθ : θ ≤ 1) (x : Vec q) :
    length (contract i θ x) ≤ (1-θ)*√(q:ℝ) := by
  apply (erase_small _ _).trans
  rw [length_scale,abs_of_nonneg (sub_nonneg.mpr hθ)]
  exact mul_le_mul_of_nonneg_left ((ball_spec _ (Real.sqrt_nonneg _)).range x)
    (sub_nonneg.mpr hθ)

theorem contract_lip (i : Fin q) (hp : 0 ≤ θ) (hθ : θ ≤ 1) (x y : Vec q) :
    gap (contract i θ x) (contract i θ y) ≤ gap x y := by
  refine (gap_update i _ _ 0 0).trans ?_
  rw [sub_self,abs_zero,add_zero,gap_scale,abs_of_nonneg (sub_nonneg.mpr hθ)]
  exact (mul_le_of_le_one_left (length_nonneg _) (sub_le_self _ hp)).trans
    ((ball_spec _ (Real.sqrt_nonneg _)).lip _ _)

end RegularCapacity.Extension
end

/-!
# Dimension-free control of the missing coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}
variable {θ : ℝ} {x y : Vec q} {i : Fin q}

def height (x : Vec q) : ℝ := √((q:ℝ)-energy x)

theorem height_min (hp : 0 < θ) (h : length x ≤ (1-θ)*√(q:ℝ)) :
    θ*√(q:ℝ) ≤ height x := by
  have hx : length x + θ*√(q:ℝ) ≤ √(q:ℝ) := by linarith
  have hy := pow_le_pow_left₀ (add_nonneg (length_nonneg _) (by positivity)) hx 2
  rw [add_sq,length_sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hy
  have hm : 0 ≤ 2 * length x * (θ*√(q:ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (length_nonneg _)) (by positivity)
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem height_sq (h : length x ≤ √(q:ℝ)) : height x ^ 2 = q - energy x := by
  apply Real.sq_sqrt
  have hx := pow_le_pow_left₀ (length_nonneg _) h 2
  rw [length_sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hx
  exact sub_nonneg.mpr hx

theorem height_side (hq : 0 < q) (hp : 0 < θ)
    (hx : length x ≤ (1-θ)*√(q:ℝ)) (hy : length y ≤ (1-θ)*√(q:ℝ)) :
    height x - height y ≤ (1/θ) * gap x y := by
  have h₀ := mul_le_of_le_one_left (Real.sqrt_nonneg (q:ℝ)) (sub_le_self 1 hp.le)
  have hu := hx.trans h₀
  have hv := hy.trans h₀
  have hsum := add_le_add (height_min hp hx) (height_min hp hy)
  have hs : 0 < height x + height y := lt_of_lt_of_le (by positivity) hsum
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = (length y - length x) * (length y + length x) := by
      rw [mul_comm (height x - _),mul_comm (length y - _),← sq_sub_sq,← sq_sub_sq,height_sq hu,height_sq hv,length_sq,length_sq];ring
    _ ≤ gap x y * (√(q:ℝ) + √(q:ℝ)) := by
      have hn := near_length y x
      rw [gap_comm y x] at hn
      exact mul_le_mul (by linarith) (add_le_add hv hu)
        (add_nonneg (length_nonneg _) (length_nonneg _)) (length_nonneg _)
    _ = (1/θ)*gap x y * (θ*√(q:ℝ) + θ*√(q:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (by positivity) (length_nonneg _))

theorem height_lip (hq : 0 < q) (hp : 0 < θ)
    (hx : length x ≤ (1-θ)*√(q:ℝ)) (hy : length y ≤ (1-θ)*√(q:ℝ)) :
    |height x - height y| ≤ (1/θ) * gap x y := by
  have ht := height_side hq hp hy hx
  rw [gap_comm y x] at ht
  exact abs_sub_le_iff.mpr ⟨height_side hq hp hx hy,ht⟩

end RegularCapacity.Extension
end

/-!
# A global sphere-valued approximation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}
variable {θ : ℝ} {x y : Vec q} {i : Fin q}

def normalized (i : Fin q) (θ : ℝ) (x : Vec q) : Vec q :=
  atCoord i (contract i θ x) (height (contract i θ x))

theorem normalized_energy (i : Fin q) (hp : 0 < θ) (hθ : θ ≤ 1) (x : Vec q) :
    energy (normalized i θ x) = q := by
  have he : length (contract i θ x) ≤ √(q:ℝ) := (contract_length i hθ _).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (sub_le_self _ hp.le))
  have hz : contract i θ x i = 0 := by simp [contract,atCoord]
  rw [normalized,energy_update,height_sq he,hz];ring

theorem normalized_lip (i : Fin q) (hp : 0 < θ) (hθ : θ ≤ 1) (x y : Vec q) :
    gap (normalized i θ x) (normalized i θ y) ≤ (1+1/θ)*gap x y := by
  have hh := height_lip (Nat.zero_lt_of_lt i.isLt) hp
    (contract_length i hθ x) (contract_length i hθ y)
  have hg := contract_lip i hp.le hθ x y
  rw [add_mul,one_mul]
  exact (gap_update _ _ _ _ _).trans
    (add_le_add hg (hh.trans (mul_le_mul_of_nonneg_left hg (by positivity))))

def sphere (θ : ℝ) (x : Vec q) : Vec q :=
  if h : 0 < q then normalized ⟨0,h⟩ θ x else 0

theorem sphere_energy (hp : 0 < θ) (hθ : θ ≤ 1) (x : Vec q) :
    energy (sphere θ x) = q := by
  unfold sphere
  split
  · exact normalized_energy _ hp hθ _
  next h => simp [energy,Nat.eq_zero_of_not_pos h]

theorem sphere_lip (hp : 0 < θ) (hθ : θ ≤ 1) (x y : Vec q) :
    gap (sphere θ x) (sphere θ y) ≤ (1+1/θ)*gap x y := by
  unfold sphere
  split
  · exact normalized_lip _ hp hθ _ _
  simpa [gap,length,energy] using mul_nonneg (show 0 ≤ 1+1/θ by positivity) (length_nonneg (x-y))

theorem sign_length (hy : ∀ j, |y j| = 1) : length y = √(q:ℝ) := by
  have h (j : Fin q) : (y j)^2 = 1 := by rw [← sq_abs,hy,one_pow]
  simp [length,energy,h]

end RegularCapacity.Extension
end

/-!
# Cost of normalization on signs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}
variable {θ : ℝ} {x y : Vec q} {i : Fin q}

theorem contract_def (i : Fin q) (θ : ℝ) (hy : ∀ j, |y j| = 1) :
    contract i θ y = atCoord i ((1-θ) • y) 0 := by
  rw [contract,(ball_spec _ (Real.sqrt_nonneg _)).fixed _ (sign_length hy).le]

theorem height_sign (i : Fin q) (hp : 0 < θ) (hθ : θ ≤ 1) (hy : ∀ j, |y j| = 1) :
    height (contract i θ y) ≤ √(2*θ)*√(q:ℝ) + 1 := by
  have he : energy ((1-θ) • y) = (1-θ)^2*(q:ℝ) := by
    rw [← length_sq,length_scale,mul_pow,sq_abs,sign_length hy,Real.sq_sqrt (by positivity)]
  have hj : ((1-θ) • y : Vec q) i ^ 2 = (1-θ)^2 := by
    rw [Pi.smul_apply,smul_eq_mul,mul_pow,← sq_abs (y i),hy];ring
  refine (Real.sqrt_le_sqrt (y := 2*θ*(q:ℝ) + 1) ?_).trans ?_
  · rw [contract_def _ _ hy,energy_update,hj,he]
    nlinarith [mul_nonneg (sq_nonneg θ) (Nat.cast_nonneg (α := ℝ) q)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith [show 0 ≤ √(2*θ)*√(q:ℝ) by positivity]

theorem normalized_sign (i : Fin q) (hp : 0 < θ) (hθ : θ ≤ 1) (hy : ∀ j, |y j| = 1) :
    gap (normalized i θ y) y ≤ (θ+√(2*θ))*√(q:ℝ) + 2 := by
  have he : normalized i θ y = atCoord i ((1-θ) • y) (height (contract i θ y)) := by
    simp only [normalized,contract_def _ _ hy,atCoord,Function.update_idem]
  have h := gap_update i ((1-θ) • y) y (height (contract i θ y)) (y i)
  rw [show atCoord i y (y i) = y by simp [atCoord],← he] at h
  have hx : gap ((1-θ) • y) y = θ*√(q:ℝ) := by
    rw [gap,sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,← neg_smul,
      length_scale,abs_neg,abs_of_pos hp,sign_length hy]
  have hu := abs_sub (height (contract i θ y)) (y i)
  rw [hy,abs_of_nonneg (show 0 ≤ height (contract i θ y) from Real.sqrt_nonneg _)] at hu
  linarith [height_sign i hp hθ hy]

theorem sphere_close (hq : 0 < q) (hp : 0 < θ) (hθ : θ ≤ 1) (hy : ∀ j, |y j| = 1)
    (x : Vec q) :
    gap (sphere θ x) y ≤ (1+1/θ) * gap y x + (θ+√(2*θ))*√(q:ℝ) + 2 := by
  refine (triangle _ (sphere θ y) _).trans ?_
  rw [add_assoc,gap_comm y x]
  apply add_le_add (sphere_lip hp hθ _ _)
  rw [sphere,dite_eq_left hq]
  exact normalized_sign _ hp hθ hy

end RegularCapacity.Extension
end
