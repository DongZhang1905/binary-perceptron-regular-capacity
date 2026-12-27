import RegularCapacity.GridGame.Residual

/-!
# The exact value and the normalized convex dual
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε : ℝ}
  {K : Set (Lp ℝ 2 μ)} {X Y Z U V : Lp ℝ 2 μ}
variable (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}

omit [IsFiniteMeasure μ] in
theorem charge (ht : Times n t) (hf : Feasible F t Z b) (hX : X ∈ Tests Z) :
    b ≤ support t (F.sizes X) := by
  obtain ⟨Y,hY,hy⟩ := hf
  apply le_trans _ (inner_bound F ht X hY)
  have h := hX.1.pair hy
  rw [inner_add_right,real_inner_smul_right,real_inner_comm Z X] at h
  linarith only [h,congrArg (fun a => b*a) hX.2]

theorem dual (ht : Times n t) (hb : 0 ≤ b) :
    Feasible F t Z b ↔ ∀ ξ ∈ Tests Z, b ≤ support t (F.sizes ξ) := by
  refine ⟨fun h _ => charge F ht h,fun h => ?_⟩
  by_contra hf
  obtain ⟨ξ,hξ,he⟩ := positive_separator (closed F ht) (convex F t)
    (fun _ => bounded F) (zero F ht) hf
  have hs (X) (hx : X ∈ Admissible F t) :
      ⟪ξ,X⟫_ℝ < b * (-⟪Z,ξ⟫_ℝ) := by
    rw [mul_neg,← real_inner_smul_left]
    exact he X hx
  have hp : 0 < -⟪Z,ξ⟫_ℝ := by
    have h₀ := hs 0 (zero F ht)
    rw [inner_zero_right] at h₀
    exact pos_of_mul_pos_right h₀ hb
  obtain ⟨X,hx,hX⟩ := attained F ht ((-⟪Z,ξ⟫_ℝ)⁻¹ • ξ)
  have hh := h _ (normalize hξ hp)
  rw [← hX,real_inner_smul_left,le_inv_mul_iff₀] at hh
  · exact (hs X hx).not_ge (by rwa [mul_comm])
  · exact hp

def bounds (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ) :=
  (fun ξ => support t (F.sizes ξ)) '' Tests Z

def radius (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ) :=
  sInf (bounds F t Z)

def capacity (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ) :=
  sSup {a | 0 ≤ a ∧ Load F t Z a}

omit [IsFiniteMeasure μ] in
theorem bounds_pos (ht : Times n t) : ∀ s ∈ bounds F t Z, 0 ≤ s := by
  rintro s ⟨ξ,hξ,rfl⟩
  exact charge F ht (free F ht Z) hξ

omit [IsFiniteMeasure μ] in
theorem radius_pos (ht : Times n t) (Z : Lp ℝ 2 μ) : 0 ≤ radius F t Z :=
  Real.sInf_nonneg (bounds_pos F ht)

theorem optimum (ht : Times n t) (Z : Lp ℝ 2 μ) :
    Feasible F t Z (radius F t Z) :=
  (dual F ht (radius_pos F ht Z)).mpr fun ξ hξ =>
    csInf_le ⟨0,fun _ => bounds_pos F ht _⟩ ⟨ξ,hξ,rfl⟩

theorem radius_iff (ht : Times n t) (hz : ¬Up Z) (hb : 0 ≤ b) :
    Feasible F t Z b ↔ b ≤ radius F t Z := by
  rw [dual F ht hb]
  refine ⟨fun h => le_csInf ((nonempty hz).image _) (forall_mem_image.mpr h),?_⟩
  exact fun h _ hx => h.trans (charge F ht (optimum F ht Z) hx)

theorem max_load (ht : Times n t) (hz : ¬Up Z) :
    IsGreatest {a | 0 ≤ a ∧ Load F t Z a} ((radius F t Z)^2) := by
  refine ⟨⟨sq_nonneg _,(sq_iff F ht (radius_pos F ht Z)).mpr (optimum F ht Z)⟩,?_⟩
  rintro a ⟨ha,h⟩
  exact (Real.sqrt_le_iff.mp ((radius_iff F ht hz (Real.sqrt_nonneg _)).mp
    ((load_iff F ht ha).mp h))).2

theorem value (ht : Times n t) (hz : ¬Up Z) :
    capacity F t Z = (radius F t Z)^2 :=
  (max_load F ht hz).csSup_eq

theorem dual_formula (ht : Times n t) (hz : ¬Up Z) :
    √(capacity F t Z) = sInf (bounds F t Z) := by
  rw [value F ht hz,Real.sqrt_sq (radius_pos F ht Z)]
  rfl

theorem capacity_iff (ht : Times n t) (hz : ¬Up Z) (ha : 0 ≤ a) :
    a ≤ capacity F t Z ↔ Load F t Z a := by
  rw [value F ht hz,load_iff F ht ha,radius_iff F ht hz (Real.sqrt_nonneg _),
    Real.sqrt_le_iff, and_iff_right (radius_pos F ht Z)]

end RegularCapacity.GridGame
end

/-!
# The row value and the saddle objective on the simplex
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε : ℝ}
  {K : Set (Lp ℝ 2 μ)} {X Y Z U V : Lp ℝ 2 μ}
variable (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}

def simplex (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem simplex_compact (n : ℕ) : IsCompact (simplex n) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · change IsClosed ({w : Fin n → ℝ | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1})
    exact (closed_forall (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  intro w hw
  exact ⟨hw.1,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
    (Finset.mem_univ i)).trans_eq hw.2⟩

theorem simplex_ne (hn : 0 < n) : (simplex n).Nonempty := by
  let i : Fin n := ⟨0,hn⟩
  exact ⟨fun j => if j = i then 1 else 0,fun j => by by_cases h : j = i <;> simp [h],by simp⟩

theorem price_smul (a : ℝ) (w g : Fin n → ℝ) :
    price (a • w) g = a * price w g := by
  simp only [price,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem price_right (a : ℝ) (w g : Fin n → ℝ) :
    price w (a • g) = a * price w g := by
  simp only [price,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem price_mono (hw : ∀ i, 0 ≤ w i) {v : Fin n → ℝ} (h : ∀ i, g i ≤ v i) :
    price w g ≤ price w v :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

def offers (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (w : Fin n → ℝ) :=
  (fun Y => price w (F.sizes (Y-Z))) '' {Y | Up Y}

def cost (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (w : Fin n → ℝ) :=
  sInf (offers F Z w)

def gap (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ)
    (b : ℝ) (w : Fin n → ℝ) := b * cost F Z w - support t w

def theta (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ) (b : ℝ) :=
  sSup (gap F t Z b '' simplex n)

omit [IsFiniteMeasure μ] in
theorem offers_ne (Z : Lp ℝ 2 μ) (w : Fin n → ℝ) : (offers F Z w).Nonempty :=
  ⟨_,0,up_zero,rfl⟩

omit [IsFiniteMeasure μ] in
theorem cost_le (Z : Lp ℝ 2 μ) (hw : ∀ i, 0 ≤ w i) (hy : Up Y) :
    cost F Z w ≤ price w (F.sizes (Y-Z)) := by
  refine csInf_le (s := offers F Z w) ?_ ⟨Y,hy,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨U,_,rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (norm_nonneg _)

omit [IsFiniteMeasure μ] in
theorem gap_lower_iff (ht : Times n t) (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) :
    a ≤ gap F t Z b w ↔
      ∀ Y, Up Y → ∀ g ∈ body n t, a ≤ b * price w (F.sizes (Y-Z)) - price w g := by
  constructor
  · intro h Y hy g hg
    exact h.trans (sub_le_sub (mul_le_mul_of_nonneg_left (cost_le F Z hw hy) hb)
      (support_bound ht w hg))
  intro h
  obtain ⟨g,hg,he,_⟩ := realizes ht w
  rw [gap,← he]
  rcases hb.eq_or_lt with rfl|hp
  · simpa only [zero_mul] using h 0 up_zero g hg
  rw [le_sub_iff_add_le,← div_le_iff₀' hp]
  refine le_csInf (offers_ne F Z w) ?_
  rintro _ ⟨Y,hy,rfl⟩
  exact (div_le_iff₀' hp).mpr (le_sub_iff_add_le.mp (h Y hy g hg))

end RegularCapacity.GridGame
end

/-!
# Attainment of the maximum and the primal decision rule
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε : ℝ}
  {K : Set (Lp ℝ 2 μ)} {X Y Z U V : Lp ℝ 2 μ}
variable (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}

omit [IsFiniteMeasure μ] in
theorem usc (ht : Times n t) (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) :
    UpperSemicontinuousOn (gap F t Z b) (simplex n) := by
  intro w hw r hr
  have h := not_le.mpr hr
  rw [gap_lower_iff F ht Z hb hw.1] at h
  push Not at h
  obtain ⟨Y,hy,g,hg,he⟩ := h
  let f := fun v => b * price v (F.sizes (Y-Z)) - price v g
  have hc : Continuous f := by unfold f price;fun_prop
  have he' : ∀ᶠ v in 𝓝[simplex n] w, f v < r :=
    hc.continuousWithinAt.eventually (gt_mem_nhds he)
  filter_upwards [he',self_mem_nhdsWithin] with v hv hv'
  exact ((gap_lower_iff F ht Z hb hv'.1).mp le_rfl Y hy g hg).trans_lt hv

omit [IsFiniteMeasure μ] in
theorem max_gap (ht : Times n t) (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) :
    IsGreatest (gap F t Z b '' simplex n) (theta F t Z b) := by
  obtain ⟨w,hw,hm⟩ := (usc F ht Z hb).exists_isMaxOn
    (simplex_ne ht.positive) (simplex_compact _)
  have hh : IsGreatest (gap F t Z b '' simplex n) (gap F t Z b w) :=
    ⟨⟨w,hw,rfl⟩,forall_mem_image.mpr fun _ hv => hm hv⟩
  rwa [theta,hh.csSup_eq]

omit [IsFiniteMeasure μ] in
theorem theta_le (ht : Times n t) (hb : 0 ≤ b) (h : Feasible F t Z b) :
    theta F t Z b ≤ 0 := by
  obtain ⟨w,hw,he⟩ := (max_gap F ht Z hb).1
  obtain ⟨Y,hy,hY⟩ := (row_iff F ht hb).mp h
  rw [← he,gap,sub_nonpos]
  refine (mul_le_mul_of_nonneg_left (cost_le F Z hw.1 hy) hb).trans ?_
  rw [← price_right,← F.scale (Y-Z) hb]
  exact support_bound ht w hY

omit [IsFiniteMeasure μ] in
theorem mass_pos (hx : X ∈ Tests Z) : 0 < ∑ i, F.sizes X i := by
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ F.sizes X i := norm_nonneg _
  by_contra! h
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp
    (le_antisymm h (Finset.sum_nonneg hn))
  have hp := F.parseval X
  simp only [he _ (Finset.mem_univ _),ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero] at hp
  have hz := hx.2
  simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hp)] at hz

omit [IsFiniteMeasure μ] in
theorem rescaled_test (hx : X ∈ Tests Z) (hy : Up Y) :
    1 ≤ price (F.sizes X) (F.sizes (Y-Z)) := by
  apply le_trans _ (pairing_le F X (Y-Z))
  rw [inner_sub_right,real_inner_comm Z X,sub_eq_add_neg,hx.2]
  exact le_add_of_nonneg_left (hx.1.pair hy)

theorem theta_iff (ht : Times n t) (hb : 0 ≤ b) :
    theta F t Z b ≤ 0 ↔ Feasible F t Z b := by
  refine ⟨fun h => (dual F ht hb).mpr fun ξ hξ => ?_,theta_le F ht hb⟩
  let d := (∑ i, F.sizes ξ i)⁻¹
  have hd : 0 < d := inv_pos.mpr (mass_pos F hξ)
  let w := d • F.sizes ξ
  have hw : w ∈ simplex n := by
    refine ⟨fun i => mul_nonneg hd.le (norm_nonneg _),?_⟩
    simp only [w,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ (mass_pos F hξ).ne'
  have hgap : d * (b - support t (F.sizes ξ)) ≤ gap F t Z b w := by
    apply (gap_lower_iff F ht Z hb hw.1).mpr
    intro Y hy g hg
    unfold w
    rw [price_smul,price_smul,mul_left_comm b,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact sub_le_sub (le_mul_of_one_le_right hb (rescaled_test F hξ hy))
      (support_bound ht _ hg)
  have hu : gap F t Z b w ≤ theta F t Z b := (max_gap F ht Z hb).2 ⟨w,hw,rfl⟩
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hgap.trans (hu.trans h)) hd)

theorem primal_formula (ht : Times n t) (hz : ¬Up Z) (hb : 0 ≤ b) :
    b^2 ≤ capacity F t Z ↔ theta F t Z b ≤ 0 := by
  rw [capacity_iff F ht hz (sq_nonneg _),sq_iff F ht hb,theta_iff F ht hb]

end RegularCapacity.GridGame
end
