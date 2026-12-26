import RegularCapacity.Extension.Distance
import RegularCapacity.Static.Separation

/-!
# Moving a short distance inside the cube
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}

def InBox (x : Vec q) : Prop := ∀ j, |x j| ≤ 1

def mix (θ : ℝ) (v z : Vec q) := (1-θ) • v + θ • z

theorem InBox.mix_mem (hv : InBox v) (hz : InBox z) (ht : 0 ≤ θ) (hu : θ ≤ 1) :
    InBox (mix θ v z) := by
  intro j
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left (hv j) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (hz j) ht]

theorem InBox.length_le (hx : InBox x) : length x ≤ √(q:ℝ) := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin q, (1:ℝ)^2 := Finset.sum_le_sum fun j _ =>
      sq_le_sq.mpr (by rw [abs_one];exact hx j)
    _ = _ := by simp

theorem gap_le (hx : InBox x) (hy : InBox y) : gap x y ≤ 2*√(q:ℝ) := by
  have h := triangle x 0 y
  rw [gap_comm 0 y] at h
  simp only [gap,sub_zero] at h ⊢
  exact h.trans (by linarith only [hx.length_le,hy.length_le])

theorem mix_gap (hv : InBox v) (hz : InBox z) (ht : 0 ≤ θ) :
    gap (mix θ v z) v ≤ 2*θ*√(q:ℝ) := by
  rw [gap,mix,show (1-θ) • v + θ • z - v = θ • (z-v) by
    rw [sub_smul,one_smul,smul_sub];abel,Extension.length_scale,abs_of_nonneg ht]
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (gap_le hz hv) ht

def l1 (x : Vec q) := ∑ j, |x j|

theorem dot_sign (x : Vec q) : x ⬝ᵥ Readout.sign x = l1 x := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [Readout.sign]
  split
  · next h => rw [mul_one,abs_of_nonneg h]
  next h => rw [mul_neg_one,abs_of_neg (not_le.mp h)]

theorem box_sign (x : Vec q) : InBox (Readout.sign x) :=
  fun j => (sign_abs x j).le

theorem l1_nonneg (x : Vec q) : 0 ≤ l1 x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_dot_le (x y : Vec q) : |x ⬝ᵥ y| ≤ length x * length y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (length_nonneg _) (length_nonneg _))
  rw [sq_abs,mul_pow,length_sq,length_sq]
  exact sq_dot_le _ _

theorem l1_le (x : Vec q) : l1 x ≤ length x * √(q:ℝ) := by
  rw [← dot_sign]
  exact (le_abs_self _).trans ((abs_dot_le _ _).trans
    (mul_le_mul_of_nonneg_left (box_sign x).length_le (length_nonneg _)))

end RegularCapacity.Repair
end

/-!
# A strictly improving cube vertex for each nonnegative test
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}

def SmallBall (A : Extension.Mat p q) (κ c : ℝ) : Prop :=
  ∀ u : Vec p, 0 ≤ u → length u = 1 → l1 u ≤ κ*√(q:ℝ) → c*√(q:ℝ) ≤ l1 (Aᵀ *ᵥ u)

theorem l1_smul (x : Vec q) (ht : 0 ≤ t) : l1 (t • x) = t * l1 x := by
  simp [l1,abs_mul,abs_of_nonneg ht,Finset.mul_sum]

theorem SmallBall.scale (h : SmallBall A κ c) (hu : 0 ≤ u)
    (hl : l1 u ≤ κ*√(q:ℝ)*length u) :
    c*√(q:ℝ)*length u ≤ l1 (Aᵀ *ᵥ u) := by
  rcases (length_nonneg u).eq_or_lt with hz|hp
  · rw [← hz,mul_zero];exact l1_nonneg _
  have he : length ((length u)⁻¹ • u) = 1 := by
    rw [Extension.length_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  have he' : l1 ((length u)⁻¹ • u) ≤ κ*√(q:ℝ) := by
    rw [l1_smul _ (by positivity),inv_mul_le_iff₀ hp,mul_comm]
    exact hl
  have hy := h _ (smul_nonneg (by positivity) hu) he he'
  rw [mulVec_smul,l1_smul _ (by positivity),le_inv_mul_iff₀ hp,mul_comm] at hy
  exact hy

def floorTest (A : Extension.Mat p q) (d : ℝ) (x : Vec q) : Vec p :=
  A *ᵥ x - fun _ => d

theorem margin_lower (hu : 0 ≤ u) (b : ℝ) (x : Vec p) :
    b*l1 u - length u*length (Empirical.deficit b x) ≤ u ⬝ᵥ x := by
  have h : b*l1 u ≤ u ⬝ᵥ x + u ⬝ᵥ Empirical.deficit b x := by
    simp only [l1,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_of_nonneg (hu i),mul_comm b,← mul_add]
    exact mul_le_mul_of_nonneg_left (by unfold Empirical.deficit;linarith [le_max_left (b-x i) 0]) (hu i)
  linarith [le_abs_self (u ⬝ᵥ Empirical.deficit b x),abs_dot_le u (Empirical.deficit b x)]

theorem test_value (hu : 0 ≤ u) (A : Extension.Mat p q) (v : Vec q) (θ d : ℝ) :
    u ⬝ᵥ floorTest A d (mix θ v (Readout.sign (Aᵀ *ᵥ u))) =
      (1-θ)*(u ⬝ᵥ A *ᵥ v) + θ*l1 (Aᵀ *ᵥ u) - d*l1 u := by
  rw [floorTest,mix,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_sub,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have hm : u ⬝ᵥ A *ᵥ Readout.sign (Aᵀ *ᵥ u) = l1 (Aᵀ *ᵥ u) := by
    rw [← dotProduct_transpose_mulVec,dotProduct_comm,dot_sign]
  rw [hm]
  congr 1
  simp [l1,dotProduct,abs_of_nonneg (hu _),Finset.mul_sum,mul_comm]

end RegularCapacity.Repair
end

/-!
# The small-ball inequality gives a uniform separation margin
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}

structure Budget (κ c b d θ γ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  upper : θ ≤ 1
  pos : 0 < γ
  slack : 0 ≤ (1-θ)*b-d
  dense : 2*γ ≤ ((1-θ)*b-d)*κ
  sparse : 2*γ ≤ θ*c

theorem Budget.dual (h : Budget κ c b d θ γ) (hs : SmallBall A κ c)
    (hu : 0 ≤ u) :
    2*γ*√(q:ℝ)*length u ≤ ((1-θ)*b-d)*l1 u + θ*l1 (Aᵀ *ᵥ u) := by
  have hm {r : ℝ} (hr : 2*γ ≤ r) : 2*γ*√(q:ℝ)*length u ≤ r*√(q:ℝ)*length u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _))
      (length_nonneg _)
  rcases le_total (l1 u) (κ*√(q:ℝ)*length u) with ht|ht
  · have hy := hm h.sparse
    rw [mul_assoc θ,mul_assoc θ] at hy
    exact (hy.trans (mul_le_mul_of_nonneg_left (hs.scale hu ht) h.nonneg)).trans
      (le_add_of_nonneg_left (mul_nonneg h.slack (l1_nonneg _)))
  have hy := hm h.dense
  rw [mul_assoc ((1-θ)*b-d),mul_assoc ((1-θ)*b-d)] at hy
  exact (hy.trans (mul_le_mul_of_nonneg_left ht h.slack)).trans
    (le_add_of_nonneg_right (mul_nonneg h.nonneg (l1_nonneg _)))

def Room (A : Extension.Mat p q) (v : Vec q) (d θ t : ℝ) : Prop :=
  ∀ u : Vec p, 0 ≤ u → ∃ z : Vec q, InBox z ∧ t * length u ≤ u ⬝ᵥ floorTest A d (mix θ v z)

theorem Budget.room (h : Budget κ c b d θ γ) (hs : SmallBall A κ c)
    (hv : length (Empirical.deficit b (A *ᵥ v)) ≤ γ*√(q:ℝ)) :
    Room A v d θ (γ*√(q:ℝ)) := by
  intro u hu
  refine ⟨_,box_sign (Aᵀ *ᵥ u),?_⟩
  rw [test_value hu]
  have he := mul_le_mul_of_nonneg_left hv (length_nonneg u)
  have h₁ : b*l1 u - length u*(γ*√(q:ℝ)) ≤ u ⬝ᵥ A *ᵥ v :=
    (sub_le_sub_left he _).trans (margin_lower hu _ _)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h.upper)
  have h₃ := mul_nonneg h.nonneg
    (mul_nonneg (length_nonneg u) (mul_nonneg h.pos.le (Real.sqrt_nonneg (q:ℝ))))
  linarith only [h.dual hs hu,h₂,h₃]

theorem choose (hκ : 0 < κ) (hc : 0 < c) (hb : 0 < b) (ht : 0 < θ) (hu : θ ≤ 1/4) :
    ∃ γ > 0, Budget κ c b (b/2) θ γ := by
  have hz : 0 < (1-θ)*b-b/2 := by nlinarith
  let γ := min (((1-θ)*b-b/2)*κ) (θ*c) / 2
  have hg : 0 < γ := by unfold γ;positivity
  refine ⟨γ,hg,ht.le,by linarith,hg,hz.le,?_,?_⟩
  · unfold γ;rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact min_le_left _ _
  · unfold γ;rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact min_le_right _ _

end RegularCapacity.Repair
end

/-!
# Feasibility of the cube correction by convex separation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Repair

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {v w x y z : Vec q} {u : Vec p}
variable {a b d θ γ κ c K t ξ : ℝ}

theorem cube_set (q : ℕ) : {x : Vec q | InBox x} = Icc (-1) 1 := by
  ext x
  change (∀ j, |x j| ≤ 1) ↔ (∀ j, -1 ≤ x j) ∧ ∀ j, x j ≤ 1
  simp_rw [abs_le,forall_and]

def scores (A : Extension.Mat p q) (v : Vec q) (θ d : ℝ) :=
  (fun z => floorTest A d (mix θ v z)) '' {z | InBox z}

theorem scores_compact (A : Extension.Mat p q) (v : Vec q) (θ d : ℝ) :
    IsCompact (scores A v θ d) := by
  unfold scores
  rw [cube_set]
  apply isCompact_Icc.image
  exact (continuous_const.matrix_mulVec
    (continuous_const.add (continuous_id.const_smul θ))).sub continuous_const

theorem scores_convex (A : Extension.Mat p q) (v : Vec q) (θ d : ℝ) :
    Convex ℝ (scores A v θ d) := by
  rw [scores,cube_set]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ s t hs ht he
  refine ⟨_,convex_Icc _ _ hx hy hs ht he,?_⟩
  simp only [floorTest,mix,mulVec_add,mulVec_smul]
  ext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show s = 1-t by linarith]
  ring

theorem Room.feasible (h : Room A v d θ t) (ht : 0 ≤ t) :
    ∃ z : Vec q, InBox z ∧ ∀ i, d ≤ (A *ᵥ mix θ v z) i := by
  have hn : (scores A v θ d).Nonempty := ⟨_,0,by simp [InBox],rfl⟩
  have hi : ¬ Disjoint (scores A v θ d) (Ici 0) := by
    intro hd
    obtain ⟨u,hu,_,hu'⟩ := Static.weights hn (scores_convex _ _ _ _) (scores_compact _ _ _ _) hd
    obtain ⟨z,hz,he⟩ := h u hu
    exact (not_lt.mpr ((mul_nonneg ht (length_nonneg u)).trans he)) (hu' _ ⟨z,hz,rfl⟩)
  obtain ⟨_,⟨z,hz,rfl⟩,hu⟩ := not_disjoint_iff.mp hi
  exact ⟨z,hz,fun i => sub_nonneg.mp (mem_Ici.mp hu i)⟩

theorem correction (h : Budget κ c b d θ γ) (hs : SmallBall A κ c) (hv : InBox v)
    (he : length (Empirical.deficit b (A *ᵥ v)) ≤ γ*√(q:ℝ)) :
    ∃ x : Vec q, InBox x ∧ gap x v ≤ 2*θ*√(q:ℝ) ∧ ∀ i, d ≤ (A *ᵥ x) i := by
  obtain ⟨z,hz,hm⟩ := (h.room hs he).feasible (mul_nonneg h.pos.le (Real.sqrt_nonneg _))
  exact ⟨_,hv.mix_mem hz h.nonneg h.upper,mix_gap hv hz h.nonneg,hm⟩

end RegularCapacity.Repair
end
