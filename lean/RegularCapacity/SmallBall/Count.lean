import RegularCapacity.SmallBall.Laplace

/-!
# Counting integer grids by a product of geometric series
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

abbrev Digit (q : ℕ) := Fin (q+1) × Fin (q+1)
abbrev Word (p q : ℕ) := Fin p → Digit q

def cost (w : Digit q) : ℝ := (w.1.val:ℝ) + w.2.val
def bill (w : Word p q) : ℝ := ∑ i, cost (w i)

theorem geometric (q : ℕ) (ht : Real.exp (-T) ≤ 1/2) :
    (∑ j : Fin (q+1), Real.exp (-T*j.val)) ≤ Real.exp (2*Real.exp (-T)) := by
  have h : ∀ j : ℕ, Real.exp (-T*(j:ℝ)) = Real.exp (-T)^j :=
    fun _ => by rw [mul_comm,Real.exp_nat_mul]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.exp (-T)^j)]
  apply le_trans _ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_right _ (show 0 < 1-Real.exp (-T) by linarith)
  rw [geom_sum_mul_neg]
  nlinarith [pow_nonneg (Real.exp_pos (-T)).le (q+1),Real.exp_pos (-T)]

theorem digit_sum (q : ℕ) (ht : Real.exp (-T) ≤ 1/2) :
    (∑ w : Digit q, Real.exp (-T * cost w)) ≤ Real.exp (4*Real.exp (-T)) := by
  have he : (∑ w : Digit q, Real.exp (-T * cost w)) =
      (∑ j : Fin (q+1), Real.exp (-T*j.val))^2 := by
    rw [Fintype.sum_prod_type,sq,Finset.sum_mul]
    simp only [cost,mul_add,Real.exp_add,Finset.mul_sum]
  rw [he,show (4:ℝ) * Real.exp (-T) = (2:ℕ)*(2*Real.exp (-T)) by push_cast;ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (geometric q ht) _

theorem partition (p q : ℕ) (ht : Real.exp (-T) ≤ 1/2) :
    (∑ w : Word p q, Real.exp (-T*bill w)) ≤ Real.exp ((p:ℝ)*(4*Real.exp (-T))) := by
  have he := Fintype.prod_sum (κ := fun _ : Fin p => Digit q)
    (fun _ w => Real.exp (-T * cost w))
  simp only [bill,Finset.mul_sum,Real.exp_sum]
  rw [← he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (digit_sum q ht) _

end RegularCapacity.SmallBall
end

/-!
# An exponential bound for the sparse grid cardinality
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

structure Tuning (B c T t : ℝ) : Prop where
  temp : 0 < T
  decay : Real.exp (-T) ≤ 1/2
  shape : B*(4*Real.exp (-T)) ≤ c/2
  size : 0 < t
  mass : t ≤ 1
  budget : T*t ≤ c/2

theorem tuning (B : ℝ) (hc : 0 < c) : ∃ T t, Tuning B c T t := by
  have ht : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hb : Tendsto (fun r : ℝ => B*(4*Real.exp (-r))) atTop (𝓝 0) := by
    simpa using (ht.const_mul 4).const_mul B
  obtain ⟨T,hT,he,hm⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually_le_const (by norm_num : (0:ℝ)<1/2)).and (hb.eventually_le_const
      (half_pos hc)))).exists
  exact ⟨T,min 1 (c/2/T),hT,he,hm,by positivity,min_le_left _ _,
    (le_div_iff₀' hT).mp (min_le_right _ _)⟩

def net (p q : ℕ) (t : ℝ) := (Finset.univ : Finset (Word p q)).filter (fun w => bill w ≤ t*q)

theorem Tuning.count (h : Tuning B c T t) (hp : (p:ℝ) ≤ B*q) :
    ((net p q t).card:ℝ) ≤ Real.exp (c*q) := by
  have hl : ((net p q t).card:ℝ)*Real.exp (-T*(t*q)) ≤
      Real.exp ((p:ℝ)*(4*Real.exp (-T))) := by
    calc
      _ = ∑ _ ∈ net p q t, Real.exp (-T*(t*q)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ w ∈ net p q t, Real.exp (-T*bill w) := by
        refine Finset.sum_le_sum fun w hw => Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonpos_left (Finset.mem_filter.mp hw).2 (neg_nonpos.mpr h.temp.le)
      _ ≤ ∑ w : Word p q, Real.exp (-T*bill w) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ _ := partition _ _ h.decay
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-T*(t*q)))
  rw [← Real.exp_add]
  apply hl.trans
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right h.budget (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right h.shape (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ 4*Real.exp (-T) by positivity)]

end RegularCapacity.SmallBall
end

/-!
# Rounding signed test vectors toward the origin
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

def value (ρ : ℝ) (d : Digit q) := ρ*((d.1.val:ℝ)-d.2.val)

def center (ρ : ℝ) (w : Word p q) : Vec p := fun i => value ρ (w i)

theorem digit (hρ : 0 < ρ) (x : ℝ) (hx : |x| ≤ ρ*q) :
    ∃ d : Digit q, ρ*cost d ≤ |x| ∧ |value ρ d| ≤ |x| ∧ |x-value ρ d| ≤ ρ := by
  let m := ⌊|x|/ρ⌋₊
  have ha : (m:ℝ) ≤ |x|/ρ := Nat.floor_le (by positivity)
  have hm : m ≤ q := by
    have he : (m:ℝ) ≤ q := ha.trans ((div_le_iff₀' hρ).mpr hx)
    exact_mod_cast he
  let i : Fin (q+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  have hl : ρ*(i.val:ℝ) ≤ |x| := (le_div_iff₀' hρ).mp ha
  have hu : |x| < ρ*((i.val:ℝ)+1) :=
    (div_lt_iff₀' hρ).mp (Nat.lt_floor_add_one _)
  have h₀ : 0 ≤ ρ*i.val := by positivity
  rcases le_total 0 x with h|h
  · refine ⟨(i,0),?_⟩
    simp only [value,cost,Fin.val_zero,Nat.cast_zero,add_zero,sub_zero,abs_of_nonneg h₀]
    rw [abs_of_nonneg h] at hl hu ⊢
    exact ⟨hl,hl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨(0,i),?_⟩
  simp only [value,cost,Fin.val_zero,Nat.cast_zero,zero_add,zero_sub,mul_neg,abs_neg,abs_of_nonneg h₀]
  rw [abs_of_nonpos h] at hl hu ⊢
  exact ⟨hl,hl,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem encode (hρ : 0 < ρ) (ht : t ≤ 1) (hu : l1 u ≤ ρ*(t*q)) :
    ∃ w ∈ net p q t, length (center ρ w) ≤ length u ∧
      gap u (center ρ w) ≤ √(p:ℝ)*ρ := by
  have h (i : Fin p) : |u i| ≤ ρ*q :=
    (Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (hu.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Nat.cast_nonneg q) ht) hρ.le))
  choose w hw using fun i => digit hρ _ (h i)
  refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_,length_error hρ.le fun i => (hw i).2.2⟩
  · apply le_of_mul_le_mul_left _ hρ
    rw [bill,Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => (hw i).1).trans hu
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hw i).2.1

end RegularCapacity.SmallBall
end

/-!
# The net test on an annulus
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

def meshSize (q : ℕ) (ρ : ℝ) := ρ/√(q:ℝ)

theorem shell (h : Tuning B c T t) (hρ : 0 < ρ) (hq : 0 < q) (hp : (p:ℝ) ≤ B*q)
    (hd : √B*ρ ≤ 1/2) (hl : length u = 1) (hu : l1 u ≤ ρ*t*√(q:ℝ)) :
    ∃ w ∈ net p q t, let x := center (meshSize q ρ) w; 1/4 ≤ energy x ∧ energy x ≤ 1 ∧ gap u x ≤ √B*ρ := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hb := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg p).trans hp) hq'
  have he : l1 u ≤ meshSize q ρ*(t*q) := by
    apply hu.trans_eq
    unfold meshSize
    field_simp
    rw [Real.sq_sqrt hq'.le]
  obtain ⟨w,hw,h₁,h₂⟩ := encode (by unfold meshSize;positivity) h.mass he
  have hg : gap u (center (meshSize q ρ) w) ≤ √B*ρ := by
    refine (h₂.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp)
      (by unfold meshSize;positivity))).trans_eq ?_
    rw [Real.sqrt_mul hb,meshSize]
    field_simp
  have hn := near_length u (center (meshSize q ρ) w)
  have h₀ : 1/2 ≤ length (center (meshSize q ρ) w) := by linarith only [hl,hd,hg,hn]
  rw [hl] at h₁
  refine ⟨w,hw,?_,?_,hg⟩
  · rw [← length_sq];nlinarith only [h₀]
  rw [← length_sq];exact pow_le_one₀ (length_nonneg _) h₁

def scale (A : Extension.Mat p q) := (√(q:ℝ))⁻¹ • A

theorem scale_proj (hq : 0 < q) (A : Extension.Mat p q) (u : Vec p) :
    l1 ((scale A)ᵀ *ᵥ u) = (√(q:ℝ))⁻¹ * l1 (Aᵀ *ᵥ u) := by
  rw [scale,transpose_smul,smul_mulVec,l1_smul _ (by positivity)]

def NetTest (B : Extension.Mat p q) (c t ρ : ℝ) :=
  ∀ w ∈ net p q t, let x := center (meshSize q ρ) w; 1/4 ≤ energy x → energy x ≤ 1 → 2*c*√(q:ℝ) ≤ l1 (Bᵀ *ᵥ x)

theorem Design.net_good [IsProbabilityMeasure μ] (h : Design μ A σ) (hq : 0 < q)
    (hp : (p:ℝ) ≤ B*q) (ht : Tuning B (rate σ) T t) (ρ : ℝ) :
    risk μ (fun ω => NetTest (scale (A ω)) (rate σ) t ρ) ≤ Real.exp (-(rate σ*q)) := by
  have he : risk μ (fun ω => NetTest (scale (A ω)) (rate σ) t ρ) ≤
      (net p q t).card * Real.exp (-(2*rate σ*q)) := by
    unfold NetTest
    apply risk_finset
    intro w _
    by_cases hu : 1/4 ≤ energy (center (meshSize q ρ) w) ∧ energy (center (meshSize q ρ) w) ≤ 1
    · refine risk_transfer (h.fixed hu.1 hu.2) ?_
      intro ω hw
      dsimp only
      intro _ _
      rw [scale_proj hq,le_inv_mul_iff₀ (by positivity)]
      rw [mul_left_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
      exact hw
    have hz : ∀ ω : Ω, 1/4 ≤ energy (center (meshSize q ρ) w) →
        energy (center (meshSize q ρ) w) ≤ 1 →
        2*rate σ*√(q:ℝ) ≤ l1 ((scale (A ω))ᵀ *ᵥ center (meshSize q ρ) w) :=
      fun _ h₁ h₂ => False.elim (hu ⟨h₁,h₂⟩)
    exact risk_transfer (P := fun _ => True) (by simp [risk];positivity) fun ω _ => hz ω
  refine (he.trans (mul_le_mul_of_nonneg_right (ht.count hp) (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add];congr 1;ring

end RegularCapacity.SmallBall
end
