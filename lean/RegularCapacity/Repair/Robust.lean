import RegularCapacity.Repair.Box

/-!
# Quantization of the lower constraints and the center
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}

theorem Room.transfer (h : Room A v d θ t)
    (hr : ∀ z, InBox z → gap (floorTest B b (mix θ w z)) (floorTest A d (mix θ v z)) ≤ ξ) :
    Room B w b θ (t-ξ) := by
  intro u hu
  obtain ⟨z,hz,he⟩ := h _ hu
  refine ⟨z,hz,?_⟩
  specialize hr z hz
  rw [gap_comm] at hr
  have hm := (le_abs_self _).trans ((abs_dot_le u _).trans (mul_le_mul_of_nonneg_left hr
    (length_nonneg u)))
  rw [dotProduct_sub] at hm
  linarith only [hm,he]

theorem floor_gap (A B : Extension.Mat p q) (d b : ℝ) (x : Vec q) :
    gap (floorTest B b x) (floorTest A d x) ≤ normF (B-A)*length x + |b-d| *√(p:ℝ) := by
  have he : floorTest B b x - floorTest A d x =
      (B-A) *ᵥ x + (d-b) • (fun _ => (1:ℝ) : Vec p) := by
    ext i
    simp only [floorTest,Pi.sub_apply,sub_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [gap,he]
  refine (energy_triangle _ _).trans (add_le_add (Obstruction.action _ _) ?_)
  change length ((d-b) • (fun _ => (1:ℝ) : Vec p)) ≤ _
  rw [Extension.length_scale,Extension.one_length,abs_sub_comm]

theorem center_gap (hA : Bound A K) (hk : 0 ≤ K) (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (d : ℝ) (w v z : Vec q) :
    gap (floorTest A d (mix θ w z)) (floorTest A d (mix θ v z)) ≤ √K*gap w v := by
  have he : floorTest A d (mix θ w z) - floorTest A d (mix θ v z) =
      A *ᵥ ((1-θ) • (w-v)) := by
    rw [floorTest,floorTest,sub_sub_sub_cancel_right,← mulVec_sub,mix,mix,
      add_sub_add_right_eq_sub,smul_sub]
  rw [gap,he]
  refine (bounded hA hk _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Extension.length_scale,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact mul_le_of_le_one_left (length_nonneg _) (sub_le_self _ ht)

theorem Room.rounded (h : Room A v d θ t) (hA : Bound A K) (hk : 0 ≤ K)
    (hw : InBox w) (ht : 0 ≤ θ) (hu : θ ≤ 1) (B : Extension.Mat p q) (b : ℝ) :
    Room B w b θ (t - (normF (B-A)*√(q:ℝ) + |b-d| *√(p:ℝ) + √K*gap w v)) := by
  apply h.transfer
  intro z hz
  refine (triangle _ (floorTest A d (mix θ w z)) _).trans
    (add_le_add ((floor_gap _ _ _ _ _).trans ?_) (center_gap hA hk ht hu d _ _ _))
  exact add_le_add (mul_le_mul_of_nonneg_left (hw.mix_mem hz ht hu).length_le
    (Real.sqrt_nonneg _)) le_rfl

end RegularCapacity.Repair
end

/-!
# An explicit descent direction over the cube
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}

def short (A : Extension.Mat p q) (d : ℝ) (x : Vec q) := Empirical.deficit d (A *ᵥ x)
def vertex (A : Extension.Mat p q) (d : ℝ) (x : Vec q) :=
  Readout.sign (Aᵀ *ᵥ short A d x)

theorem dot_le_l1 (x : Vec q) (hz : InBox z) : x ⬝ᵥ z ≤ l1 x := by
  apply Finset.sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz i)

theorem center_test (A : Extension.Mat p q) (v z : Vec q) (θ d : ℝ) (u : Vec p) :
    u ⬝ᵥ floorTest A d (mix θ v z) =
      ((1-θ)*(u ⬝ᵥ A *ᵥ v) + θ*((Aᵀ *ᵥ u) ⬝ᵥ z)) - u ⬝ᵥ (fun _ => d) := by
  rw [floorTest,mix,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_sub,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← dotProduct_transpose_mulVec A z u,dotProduct_comm z]

theorem Room.support (h : Room A v d θ t) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (x : Vec q) :
    0 ≤ short A d x ⬝ᵥ floorTest A d (mix θ v (vertex A d x)) := by
  obtain ⟨z,hz,he⟩ := h (short A d x) (fun _ => le_max_right _ _)
  rw [center_test] at he ⊢
  rw [vertex,dot_sign]
  refine ((mul_nonneg ht (length_nonneg _)).trans he).trans ?_
  exact sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (dot_le_l1 _ hz) hθ)) _

theorem self_test (A : Extension.Mat p q) (d : ℝ) (x : Vec q) :
    short A d x ⬝ᵥ floorTest A d x = -energy (short A d x) := by
  rw [energy,dotProduct,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [floorTest,Pi.sub_apply,short,Empirical.deficit]
  rcases le_total (d-(A *ᵥ x) i) 0 with h|h
  · rw [max_eq_right h];ring
  rw [max_eq_left h];ring

theorem Room.direction (h : Room A v d θ t) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (x : Vec q) :
    energy (short A d x) ≤ short A d x ⬝ᵥ A *ᵥ (mix θ v (vertex A d x) - x) := by
  rw [mulVec_sub,← sub_sub_sub_cancel_right _ _ (fun _ => d)]
  change _ ≤ short A d x ⬝ᵥ (floorTest A d (mix θ v (vertex A d x)) - floorTest A d x)
  rw [dotProduct_sub,self_test]
  linarith only [h.support ht hθ x]

end RegularCapacity.Repair
end

/-!
# One projected step reduces squared shortfall
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}
variable {α δ : ℝ}

theorem pos_step (a b : ℝ) : max (a-b) 0 ^ 2 ≤ max a 0 ^ 2 - 2 * (max a 0) * b + b^2 := by
  rcases le_total (a-b) 0 with h|h
  · rw [max_eq_right h];nlinarith [sq_nonneg (max a 0-b)]
  rw [max_eq_left h]
  have hx : a-b ≤ max a 0 - b := sub_le_sub_right (le_max_left a 0) b
  nlinarith [pow_le_pow_left₀ h hx 2]

theorem short_step (A : Extension.Mat p q) (d α : ℝ) (x y : Vec q) :
    energy (short A d (mix α x y)) ≤ energy (short A d x) -
      2*α*(short A d x ⬝ᵥ A *ᵥ (y-x)) + α^2*energy (A *ᵥ (y-x)) := by
  simp only [energy,short,Empirical.deficit,dotProduct,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : d - (A *ᵥ mix α x y) i = (d - (A *ᵥ x) i) - α*(A *ᵥ (y-x)) i := by
    simp only [mix,mulVec_add,mulVec_sub,mulVec_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  refine (pos_step _ _).trans_eq ?_
  ring

theorem mix_switch (v w z : Vec q) (θ α : ℝ) :
    mix θ v (mix α w z) = mix α (mix θ v w) (mix θ v z) := by
  ext i
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem box_energy (hx : InBox x) (hy : InBox y) : energy (x-y) ≤ 4*q := by
  have h := pow_le_pow_left₀ (length_nonneg _) (gap_le hx hy) 2
  rw [length_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h
  linarith

theorem Room.decrease (h : Room A v d θ t) (ht : 0 ≤ t) (hv : InBox v)
    (hθ : 0 ≤ θ) (h₁ : θ ≤ 1) (hk : 0 ≤ K) (ho : Bound A K)
    (hα : 0 ≤ α) (hδ : α*K*(4*q) ≤ δ^2) (hx : InBox x) (hl : δ^2 ≤ energy (short A d x)) :
    energy (short A d (mix α x (mix θ v (vertex A d x)))) + α*δ^2 ≤ energy (short A d x) := by
  have hy : InBox (mix θ v (vertex A d x)) :=
    hv.mix_mem (box_sign _) hθ h₁
  have hu := (ho _).trans (mul_le_mul_of_nonneg_left (box_energy hy hx) hk)
  have hd := hl.trans (h.direction ht hθ x)
  linarith only [short_step A d α x (mix θ v (vertex A d x)),mul_le_mul_of_nonneg_left hd hα,
    mul_le_mul_of_nonneg_left hu (sq_nonneg α),mul_le_mul_of_nonneg_left hδ hα]

end RegularCapacity.Repair
end
