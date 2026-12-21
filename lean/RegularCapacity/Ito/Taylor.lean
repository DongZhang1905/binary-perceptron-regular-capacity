import RegularCapacity.Columns.Equation
import RegularCapacity.Step.Characteristics

/-!
# A second order expansion using only the modulus of the second derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Columns Step
variable (T : Test) {x y z ε : ℝ}

def remainder (x y : ℝ) := T.f y - T.f x - T.d x*(y-x) - (T.dd x/2)*(y-x)^2

theorem slope_cont : Continuous T.d :=
  continuous_iff_continuousAt.mpr fun x => (T.second x).continuousAt

theorem segment_norm (hz : z ∈ uIcc x y) : ‖z-x‖ ≤ ‖y-x‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total x y with h|h
  · rw [uIcc_of_le h] at hz
    rw [abs_of_nonneg (sub_nonneg.2 hz.1),abs_of_nonneg (sub_nonneg.2 h)]
    exact sub_le_sub hz.2 le_rfl
  rw [uIcc_of_ge h] at hz
  rw [abs_of_nonpos (sub_nonpos.2 hz.2),abs_of_nonpos (sub_nonpos.2 h)]
  exact neg_le_neg (sub_le_sub hz.1 le_rfl)

theorem remainder_bound (he : 0 ≤ ε) (h : ∀ z ∈ uIcc x y, ‖T.dd z - T.dd x‖ ≤ ε) :
    ‖remainder T x y‖ ≤ ε*(y-x)^2 := by
  let g := fun z => T.d z - T.d x - T.dd x*(z-x)
  have hg (z) : HasDerivAt g (T.dd z - T.dd x) z := by
    have hv := ((T.second z).sub_const (T.d x)).sub
      (((hasDerivAt_id' z).sub_const x).const_mul (T.dd x))
    simp only [mul_one] at hv
    exact hv
  have hv (z) (hz : z ∈ uIcc x y) : ‖g z‖ ≤ ε*‖y-x‖ := by
    have ha := (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hg v).hasDerivWithinAt) h left_mem_uIcc hz
    rw [show g x = 0 by simp [g],sub_zero] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (segment_norm hz) he)
  have hr (z : ℝ) : HasDerivAt (remainder T x) (g z) z := by
    have hu := (hasDerivAt_id' z).sub_const x
    have hh := (((T.first z).sub_const (T.f x)).sub (hu.const_mul (T.d x))).sub
      ((hu.pow 2).const_mul (T.dd x/2))
    norm_num only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_one] at hh
    convert hh using 1 <;> first | rfl | (unfold g; ring)
  have hb := (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hr v).hasDerivWithinAt) hv left_mem_uIcc right_mem_uIcc
  rwa [show remainder T x x = 0 by simp [remainder],sub_zero,
    mul_assoc,← pow_two,Real.norm_eq_abs (y-x),sq_abs] at hb

end RegularCapacity.Ito
end

/-!
# Continuous scalar paths and the drift and diffusion integrals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Columns Step
open GaussianPath (Mesh)
variable (T : Test) {Z M d q : ℝ → ℝ} {s t ε A : ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}

structure Curve (Z M d q : ℝ → ℝ) : Prop where
  state : ContinuousOn Z (Icc 0 1)
  noise : ContinuousOn M (Icc 0 1)
  drift : IntegrableOn d (Ioo 0 1)
  power : IntegrableOn q (Ioo 0 1)
  nonneg : ∀ u, 0 ≤ q u
  increment : ∀ {s t}, 0 ≤ s → s ≤ t → t ≤ 1 →
    Z t-Z s = M t-M s + ∫ v in Ioo s t, d v

def residual (Z d q : ℝ → ℝ) (s t : ℝ) :=
  T.f (Z t) - T.f (Z s) - (∫ v in Ioo s t, T.d (Z v) * d v) -
    (∫ v in Ioo s t, T.dd (Z v) * q v)/2

def error (Z M d q : ℝ → ℝ) (s t : ℝ) :=
  residual T Z d q s t - T.d (Z s)*(M t-M s) -
    (T.dd (Z s)/2)*((M t-M s)^2 - (∫ v in Ioo s t, q v))

theorem relative (hs : 0 ≤ s) (hr : t ≤ 1) : Ioo s t ⊆ Ioo (0:ℝ) 1 :=
  fun _ hu => ⟨hs.trans_lt hu.1,hu.2.trans_le hr⟩

theorem integrable_product {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : IntegrableOn g (Ioo 0 1)) : IntegrableOn (fun x => f x*g x) (Ioo 0 1) := by
  have hi := hg.congr_set_ae (Ioo_ae_eq_Icc (μ := volume)).symm
  exact (hi.continuousOn_mul hf isCompact_Icc).congr_set_ae Ioo_ae_eq_Icc

theorem freeze {f g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1))
    (hi : IntegrableOn (fun u => f u*g u) (Ioo 0 1))
    (hs : 0 ≤ s) (hr : t ≤ 1) (he : ∀ v ∈ Ioo s t, ‖f v-f s‖ ≤ ε) :
    ‖f s * (∫ v in Ioo s t, g v) - (∫ v in Ioo s t, f v*g v)‖ ≤ ε*∫ v in Ioo s t, |g v| := by
  have h₁ := hg.mono_set (relative hs hr)
  have h₂ := hi.mono_set (relative hs hr)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (h₁.const_mul (f s)) h₂]
  refine norm_integral_le_of_norm_le (h₁.abs.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  simp only [← sub_mul,norm_mul,norm_sub_rev (f s),Real.norm_eq_abs (g v)]
  exact mul_le_mul_of_nonneg_right (he v hv) (abs_nonneg _)

variable (h : Curve Z M d q)
include h

theorem Curve.first : ContinuousOn (fun u => T.d (Z u)) (Icc 0 1) :=
  (slope_cont T).comp_continuousOn h.state

theorem Curve.second : ContinuousOn (fun u => T.dd (Z u)) (Icc 0 1) :=
  T.continuous.comp_continuousOn h.state

theorem Curve.first_int : IntegrableOn (fun u => T.d (Z u)*d u) (Ioo 0 1) :=
  integrable_product (h.first T) h.drift

theorem Curve.second_int : IntegrableOn (fun u => T.dd (Z u)*q u) (Ioo 0 1) :=
  integrable_product (h.second T) h.power

end RegularCapacity.Ito
end

/-!
# One interval of the pathwise Itô approximation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Columns Step
open GaussianPath (Mesh)
variable (T : Test) {Z M d q : ℝ → ℝ} {s t ε A : ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}

variable (h : Curve Z M d q)
include h

theorem Curve.square_diff (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (hz : ‖Z t-Z s‖ ≤ ε) (hm : ‖M t-M s‖ ≤ ε) :
    ‖(Z t-Z s)^2-(M t-M s)^2‖ ≤ 2*ε*(∫ v in Ioo s t, |d v|) := by
  have hd : Z t-Z s-(M t-M s) = ∫ v in Ioo s t, d v := by
    rw [h.increment hs ht hr,add_sub_cancel_left]
  rw [sq_sub_sq,norm_mul,hd]
  exact mul_le_mul ((norm_add_le _ _).trans ((add_le_add hz hm).trans (two_mul ε).symm.le))
    (by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (Ioo s t)) d))
    (norm_nonneg _) ((norm_nonneg _).trans
      ((norm_add_le _ _).trans ((add_le_add hz hm).trans (two_mul ε).symm.le)))

theorem Curve.local_bound (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (ha : ‖T.dd (Z s)‖ ≤ A)
    (hz : ‖Z t-Z s‖ ≤ ε) (hm : ‖M t-M s‖ ≤ ε)
    (hd : ∀ u ∈ Icc s t, ‖T.d (Z u)-T.d (Z s)‖ ≤ ε)
    (hdd : ∀ u ∈ Icc s t, ‖T.dd (Z u)-T.dd (Z s)‖ ≤ ε) :
    ‖error T Z M d q s t‖ ≤ ε*((M t-M s)^2 +
      (3+A)*(∫ v in Ioo s t, |d v|) + (∫ v in Ioo s t, q v)) := by
  have hv : ∀ z ∈ uIcc (Z s) (Z t), ‖T.dd z - T.dd (Z s)‖ ≤ ε := by
    intro z hmem
    have hi : uIcc s t ⊆ Icc (0:ℝ) 1 := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Icc hs hr
    obtain ⟨u,hu,rfl⟩ := intermediate_value_uIcc (h.state.mono hi) hmem
    rw [uIcc_of_le ht] at hu
    exact hdd u hu
  have htay := remainder_bound T he hv
  have h₁ := freeze (f := fun u => T.d (Z u)) h.drift (h.first_int T) hs hr
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  have h₂ := freeze (f := fun u => T.dd (Z u)) h.power (h.second_int T) hs hr
    (fun u hu => hdd u (Ioo_subset_Icc_self hu))
  simp only [abs_of_nonneg (h.nonneg _)] at h₂
  have h₃ := h.square_diff hs ht hr hz hm
  have h₄ := mul_le_mul ha h₃ (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [← norm_mul] at h₄
  have h₅ := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (show |(Z t-Z s)^2-(M t-M s)^2| ≤ _ from h₃)) he
  have hD : 0 ≤ ∫ v in Ioo s t, |d v| := integral_nonneg fun _ => abs_nonneg _
  have hQ : 0 ≤ ∫ v in Ioo s t, q v := integral_nonneg h.nonneg
  have h₆ := mul_le_mul_of_nonneg_right he' (mul_nonneg he hD)
  simp only [Real.norm_eq_abs,abs_le] at htay h₁ h₂ h₄
  unfold remainder at htay
  rw [Real.norm_eq_abs,abs_le]
  unfold error residual
  have h₇ := h.increment hs ht hr
  have h₈ := congrArg (fun a => T.d (Z s)*a) h₇
  constructor <;> linarith only [htay,h₁,h₂,h₄,h₅,h₆,h₈,mul_nonneg he hQ]

end RegularCapacity.Ito
end

/-!
# Summing the Taylor formula over a deterministic partition
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Columns Step
open GaussianPath (Mesh)
variable (T : Test) {Z M d q : ℝ → ℝ} {s t ε A : ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}

def pathSum (Z M : ℝ → ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, T.d (Z (τ k))*(M (τ (k+1))-M (τ k))

def varError (Z M q : ℝ → ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (T.dd (Z (τ k))/2)*((M (τ (k+1))-M (τ k))^2 -
    (∫ v in Ioo (τ k) (τ (k+1)), q v))

def variation (M : ℝ → ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (M (τ (k+1))-M (τ k))^2

def variationBound (M d q : ℝ → ℝ) (A : ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  variation M τ n + (3+A)*(∫ v in Ioo (τ 0) (τ n), |d v|) +
    ∫ v in Ioo (τ 0) (τ n), q v

theorem mesh_adjacent {f : ℝ → ℝ} (hi : IntegrableOn f (Ioo 0 1)) (hm : Mesh τ n δ) :
    (∑ k ∈ Finset.range n, ∫ v in Ioo (τ k) (τ (k+1)), f v) =
      ∫ v in Ioo (τ 0) (τ n), f v :=
  adjacent hm.mono (fun k hk => hi.mono_set (relative (hm.nonnegative k) (hm.end_le hk)))

variable (h : Curve Z M d q)
include h

theorem Curve.identity (hm : Mesh τ n δ) :
    (∑ k ∈ Finset.range n, error T Z M d q (τ k) (τ (k+1))) =
      residual T Z d q (τ 0) (τ n) - pathSum T Z M τ n - varError T Z M q τ n := by
  simp only [error,residual,pathSum,varError,Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib (f := fun k => T.f (Z (τ (k+1)))),
    Finset.sum_range_sub (fun k => T.f (Z (τ k))),← Finset.sum_div,
    mesh_adjacent (h.first_int T) hm,mesh_adjacent (h.second_int T) hm]

def Varies (f : ℝ → ℝ) (b ε : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → t-s ≤ b → ‖f t-f s‖ ≤ ε

theorem Curve.global_bound (hm : Mesh τ n δ) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (ha : ∀ v ∈ Icc (0:ℝ) 1, ‖T.dd (Z v)‖ ≤ A)
    (hz : Varies Z δ ε) (hw : Varies M δ ε)
    (hd : Varies (fun v => T.d (Z v)) δ ε) (hdd : Varies (fun v => T.dd (Z v)) δ ε) :
    ‖residual T Z d q (τ 0) (τ n) - pathSum T Z M τ n - varError T Z M q τ n‖ ≤
      ε * variationBound M d q A τ n := by
  rw [← h.identity T hm,variationBound,variation,
    ← mesh_adjacent h.drift.abs hm,← mesh_adjacent h.power hm,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have h₀ := Finset.mem_range.mp hk
  have hs : τ k ∈ Icc (0:ℝ) 1 := ⟨hm.nonnegative k,(hm.intervals k h₀).1.le⟩
  have ht : τ (k+1) ∈ Icc (0:ℝ) 1 := ⟨hm.nonnegative _,hm.end_le h₀⟩
  have hi := (hm.intervals k h₀).2
  have hv {f : ℝ → ℝ} (hf : Varies f δ ε) (v) (hu : v ∈ Icc (τ k) (τ (k+1))) :
      ‖f v-f (τ k)‖ ≤ ε := hf _ hs _ (Icc_subset_Icc hs.1 ht.2 hu) hu.1
        ((sub_le_sub hu.2 le_rfl).trans hi)
  exact h.local_bound T hs.1 (hm.order k) ht.2 he he' (ha _ hs)
    (hz _ hs _ ht (hm.order k) hi) (hw _ hs _ ht (hm.order k) hi) (hv hd) (hv hdd)

end RegularCapacity.Ito
end

/-!
# The pathwise Taylor limit on sequences with convergent quadratic variations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Columns Step
open GaussianPath (Mesh)
variable (T : Test) {Z M d q : ℝ → ℝ} {s t ε A : ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}

theorem varies_eventually {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (he : 0 < ε) (hδ : Tendsto width atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Varies f (width k) ε := by
  obtain ⟨a,ha,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε he
  filter_upwards [hδ.eventually (gt_mem_nhds ha)] with k hk
  intro s hs t ht h h'
  have hi : dist t s < a := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 h)]
    exact h'.trans_lt hk
  simpa only [dist_eq_norm] using (hh _ ht _ hs hi).le

theorem Curve.ito (h : Curve Z M d q) (hm : ∀ k, Mesh (clock k) (count k) (width k))
    (hδ : Tendsto width atTop (𝓝 0)) (hs : ∀ k, clock k 0 = s)
    (ht : ∀ k, clock k (count k) = t) {b : ℝ}
    (hv : Tendsto (fun k => variation M (clock k) (count k)) atTop (𝓝 b))
    (he : Tendsto (fun k => varError T Z M q (clock k) (count k)) atTop (𝓝 0)) :
    Tendsto (fun k => pathSum T Z M (clock k) (count k)) atTop (𝓝 (residual T Z d q s t)) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.second T)
  let C := b+(3+A)*(∫ v in Ioo s t, |d v|) + ∫ v in Ioo s t, q v
  have hV : Tendsto (fun k => variationBound M d q A (clock k) (count k)) atTop (𝓝 C) := by
    simp only [variationBound,hs,ht]
    exact (hv.add_const _).add_const _
  have hh : Tendsto (fun k => residual T Z d q s t - pathSum T Z M (clock k) (count k) -
      varError T Z M q (clock k) (count k)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    have hne : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε*(C+1) < a := by
      have h₀ : Tendsto (fun ε : ℝ => ε*(C+1)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul,id_eq] using
          (tendsto_id'.mpr (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const (C+1)
      exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and
        ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
          (h₀.eventually (gt_mem_nhds ha)))).mono
          (fun _ h => ⟨h.1,h.2.1.2,h.2.2⟩) |>.exists
    obtain ⟨ε,hε,h₁,h₂⟩ := hne
    filter_upwards [varies_eventually h.state hε hδ,varies_eventually h.noise hε hδ,
      varies_eventually (h.first T) hε hδ,varies_eventually (h.second T) hε hδ,
      hV.eventually (gt_mem_nhds (lt_add_one C))] with k hz hm' hd hdd hk
    rw [dist_zero_right]
    have hb := h.global_bound T (hm k) hε.le h₁.le hA hz hm' hd hdd
    rw [hs,ht] at hb
    exact hb.trans_lt ((mul_lt_mul_of_pos_left hk hε).trans h₂)
  have hlim := (hh.add he).const_sub (residual T Z d q s t)
  simpa only [sub_add_cancel,sub_sub_cancel,add_zero,sub_zero] using hlim

end RegularCapacity.Ito
end
