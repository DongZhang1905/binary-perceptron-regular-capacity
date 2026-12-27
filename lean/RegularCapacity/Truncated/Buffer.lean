import RegularCapacity.GridGame.Dual

/-!
# A quantitative converse with no assumption on attainment of a row infimum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε κ ρ : ℝ}
  {X Y Z U V : Lp ℝ 2 μ}
  (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}

/-- For every normalized test the column support pays for all
the coordinates of a strictly positive common feasible vector. -/
theorem pays (ht : Times n t) (hg : (fun _ : Fin n => κ) ∈ body n t) (w : Fin n → ℝ) :
    κ * ∑ i, w i ≤ support t w := by
  have h := support_bound ht w hg
  simpa only [GridGame.price,← Finset.sum_mul,mul_comm κ] using h

omit [IsFiniteMeasure μ] in
theorem perturbed (ht : Times n t) (hb : 0 ≤ b) (htheta : theta F t Z b ≤ ρ)
    (hx : X ∈ Tests Z) :
    b ≤ support t (F.sizes X) + ρ * ∑ i, F.sizes X i := by
  let d := (∑ i, F.sizes X i)⁻¹
  have hd : 0 < d := inv_pos.mpr (mass_pos F hx)
  let v := d • F.sizes X
  have hv : v ∈ simplex n := by
    refine ⟨fun i => mul_nonneg hd.le (norm_nonneg _),?_⟩
    simp only [v,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ (mass_pos F hx).ne'
  have hgap : d * (b-support t (F.sizes X)) ≤ gap F t Z b v := by
    refine (gap_lower_iff F ht Z hb hv.1).mpr ?_
    intro Y hy g hg
    unfold v
    rw [price_smul,price_smul,mul_left_comm b,← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      (le_mul_of_one_le_right hb (rescaled_test F hx hy)) (support_bound ht _ hg)) hd.le
  have hh : gap F t Z b v ≤ theta F t Z b := (max_gap F ht Z hb).2 ⟨v,hv,rfl⟩
  have he := (inv_mul_le_iff₀ (mass_pos F hx)).mp (hgap.trans (hh.trans htheta))
  linarith only [he]

theorem buffer (ht : Times n t) (hb : 0 ≤ b) (hk : 0 < κ) (hr : ρ ∈ Icc (0:ℝ) κ)
    (hg : (fun _ : Fin n => κ) ∈ body n t) (htheta : theta F t Z b ≤ ρ) :
    Feasible F t Z ((1-ρ/κ)*b) := by
  have h : 0 ≤ 1-ρ/κ := sub_nonneg.mpr ((div_le_one hk).mpr hr.2)
  apply (dual F ht (mul_nonneg h hb)).mpr
  intro X hx
  let w := F.sizes X
  have hm : ρ * ∑ i, w i ≤ ρ/κ * support t w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pays ht hg w) (div_nonneg hr.1 hk.le))
    rw [← mul_assoc,div_mul_cancel₀ _ hk.ne']
  have hs := perturbed F ht hb htheta hx
  have hpos : 0 ≤ ρ*∑ i, w i := mul_nonneg hr.1 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  change b ≤ support t w + ρ * ∑ i, w i at hs
  change (1-ρ/κ)*b ≤ support t w
  linarith only [mul_le_mul_of_nonneg_left hs h,hm,
    mul_nonneg (div_nonneg hr.1 hk.le) hpos]

end RegularCapacity.Truncated
end

/-!
# Closed bounded sets of nonnegative terminal rows
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε κ ρ : ℝ}
  {X Y Z U V : Lp ℝ 2 μ}
  (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}
variable {L : ℝ}

def Box (μ : Measure Ω) [IsFiniteMeasure μ] (L : ℝ) :=
  {Y : Lp ℝ 2 μ | Up Y ∧ Up (Lp.const 2 μ L - Y)}

theorem box_iff : Y ∈ Box μ L ↔ ∀ᵐ ω ∂μ, Y ω ∈ Icc 0 L := by
  constructor
  · rintro ⟨h,h'⟩
    filter_upwards [h,h',Lp.coeFn_sub (Lp.const 2 μ L) Y,Lp.coeFn_const 2 μ L] with ω hu he hs hc
    rw [hs,Pi.sub_apply,hc,Function.const_apply] at he
    exact ⟨hu,sub_nonneg.mp he⟩
  intro h
  refine ⟨h.mono fun _ hω => hω.1,?_⟩
  filter_upwards [h,Lp.coeFn_sub (Lp.const 2 μ L) Y,Lp.coeFn_const 2 μ L] with ω hω he hc
  rw [he,Pi.sub_apply,hc,Function.const_apply]
  exact sub_nonneg.mpr hω.2

theorem box_zero (μ : Measure Ω) [IsFiniteMeasure μ] (hL : 0 ≤ L) : (0 : Lp ℝ 2 μ) ∈ Box μ L := by
  apply box_iff.mpr
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω he
  rw [he]; exact ⟨le_rfl,hL⟩

theorem box_bound (hy : Y ∈ Box μ L) : ‖Y‖^2 ≤ ‖Lp.const 2 μ L‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [box_iff.mp hy,Lp.coeFn_const 2 μ L] with ω h he
  rw [Real.norm_of_nonneg h.1,he,Function.const_apply,Real.norm_of_nonneg (h.1.trans h.2)]
  exact h.2

theorem up_closed (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsClosed {Y : Lp ℝ 2 μ | Up Y} := by
  have he : {Y : Lp ℝ 2 μ | Up Y} = {Y | ∀ X, Up X → 0 ≤ ⟪Y,X⟫_ℝ} := by
    ext Y
    exact ⟨fun hy _ hx => Up.pair hy hx,dual_up⟩
  rw [he]
  exact closed_forall (fun X => closed_forall fun _ =>
    isClosed_le continuous_const (continuous_id.inner (𝕜 := ℝ) continuous_const))

theorem box_closed (L : ℝ) : IsClosed (Box μ L) :=
  (up_closed μ).inter ((up_closed μ).preimage
    ((continuous_const (y := Lp.const 2 μ L)).sub continuous_id))

theorem box_convex (L : ℝ) : Convex ℝ (Box μ L) := by
  intro X hx Y hy a b ha hb he
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb),?_⟩
  have hu := (hx.2.smul ha).add (hy.2.smul hb)
  rwa [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul] at hu

def constraints (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (b L ρ : ℝ) (g : Fin n → ℝ) :=
  {Y ∈ Box μ L | ∀ i, b * F.sizes (Y-Z) i ≤ g i + ρ}

theorem closed (Z : Lp ℝ 2 μ) (b L ρ : ℝ) (g : Fin n → ℝ) :
    IsClosed (constraints F Z b L ρ g) := by
  change IsClosed (Box μ L ∩ {Y | ∀ i, b * F.sizes (Y-Z) i ≤ g i + ρ})
  apply (box_closed L).inter
  refine closed_forall (fun i => ?_)
  exact isClosed_le (continuous_const.mul
    ((F.piece i).continuous.comp (continuous_id.sub continuous_const)).norm) continuous_const

theorem convex (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) (L ρ : ℝ) (g : Fin n → ℝ) :
    Convex ℝ (constraints F Z b L ρ g) := by
  intro X hx Y hy u v hu hv he
  refine ⟨box_convex _ hx.1 hy.1 hu hv he,fun i => ?_⟩
  have h : u • X + v • Y - Z = u • (X-Z) + v • (Y-Z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  rw [h,Ladder.sizes,map_add,map_smul,map_smul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hb) ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
  have h₁ := hx.2 i
  have h₂ := hy.2 i
  rw [Ladder.sizes] at h₁ h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hv,
    congrArg (fun s => s * (g i + ρ)) he]

end RegularCapacity.Truncated
end

/-!
# The vectors that dominate a bounded row form a closed upper set
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε κ ρ : ℝ}
  {X Y Z U V : Lp ℝ 2 μ}
  (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}
variable {L : ℝ}

def region (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (b L ρ : ℝ) :=
  {g | (constraints F Z b L ρ g).Nonempty}

theorem convex_region (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) (L ρ : ℝ) :
    Convex ℝ (region F Z b L ρ) := by
  rintro g ⟨X,hx,hg⟩ w ⟨Y,hy,hw⟩ u v hu hv he
  refine ⟨_,box_convex _ hx hy hu hv he,fun i => ?_⟩
  have h : u • X + v • Y - Z = u • (X-Z) + v • (Y-Z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  rw [h,Ladder.sizes,map_add,map_smul,map_smul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hb) ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
  have h₁ := hg i
  have h₂ := hw i
  rw [Ladder.sizes] at h₁ h₂
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hv,
    congrArg (fun a => a * ρ) he]

theorem closed_region (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) (L ρ : ℝ) :
    IsClosed (region F Z b L ρ) := by
  suffices h : closure (region F Z b L ρ) ⊆ region F Z b L ρ by
    exact (subset_antisymm h subset_closure) ▸ isClosed_closure
  intro g hg
  let d := fun i : ℕ => 1/((i:ℝ)+1)
  let C := fun k => constraints F Z b L (ρ+d k) g
  have hm : Antitone C := by
    intro k l h X hx
    have hh : d l ≤ d k := one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact ⟨hx.1,fun i => (hx.2 i).trans (by gcongr)⟩
  have hh (k : ℕ) : ∃ X ∈ C k, ‖X‖^2 ≤ ‖Lp.const 2 μ L‖^2 := by
    obtain ⟨w,⟨X,hx,hw⟩,hd⟩ := Metric.mem_closure_iff.mp hg (d k) (by unfold d;positivity)
    rw [dist_comm,dist_eq_norm] at hd
    refine ⟨X,⟨hx,fun i => ?_⟩,box_bound hx⟩
    have h := (norm_le_pi_norm (w-g) i).trans hd.le
    rw [Pi.sub_apply,Real.norm_eq_abs] at h
    linarith only [(le_abs_self _).trans h,hw i]
  obtain ⟨X,hX⟩ := nested_limit (S := C) (fun _ => closed F Z b L _ g)
    (fun _ => convex F Z hb L _ g) hm hh
  refine ⟨X,(hX 0).1,fun i => ?_⟩
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he := ge_of_tendsto ((hd.const_add ρ).const_add (g i))
    (Eventually.of_forall fun k => (hX k).2 i)
  rwa [add_zero] at he

theorem upper (hg : g ∈ region F Z b L ρ) (hw : ∀ i, g i ≤ w i) : w ∈ region F Z b L ρ := by
  obtain ⟨X,hX,h⟩ := hg
  exact ⟨X,hX,fun i => (h i).trans (by gcongr;exact hw i)⟩

def offer (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (b ρ : ℝ) (Y : Lp ℝ 2 μ) :=
  fun i => b * F.sizes (Y-Z) i - ρ

theorem offer_mem (Z : Lp ℝ 2 μ) (b ρ : ℝ) (hy : Y ∈ Box μ L) :
    offer F Z b ρ Y ∈ region F Z b L ρ :=
  ⟨Y,hy,fun i => by rw [offer,sub_add_cancel]⟩

end RegularCapacity.Truncated
end
