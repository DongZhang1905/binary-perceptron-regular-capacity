import RegularCapacity.Truncated.Buffer
import RegularCapacity.RationalGrid.Scale

/-!
# Positive separating weights with a strict uniform gap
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

def unitVector (i : Fin n) : Fin n → ℝ := Pi.single i 1

def entries (f : (Fin n → ℝ) →L[ℝ] ℝ) := fun i => f (unitVector i)

theorem expansion (w : Fin n → ℝ) : ∑ i, w i • unitVector i = w := by
  ext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [unitVector]
  · intro i _ h
    simp [unitVector,Ne.symm h]
  simp

theorem linear_price (f : (Fin n → ℝ) →L[ℝ] ℝ) (g : Fin n → ℝ) :
    GridGame.price (entries f) g = f g := by
  conv => rhs;rw [← expansion g,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

variable {f : (Fin n → ℝ) →L[ℝ] ℝ} {C : Set (Fin n → ℝ)} {v : ℝ}

theorem positive_entries (hu : ∀ g ∈ C, ∀ w, (∀ i, g i ≤ w i) → w ∈ C) (hg : g ∈ C)
    (hh : ∀ w ∈ C, v < f w) (i : Fin n) : 0 ≤ entries f i := by
  by_contra! h
  change f (unitVector i) < 0 at h
  let c := (v-f g)/f (unitVector i)
  have hc : 0 ≤ c := div_nonneg_of_nonpos (sub_nonpos.mpr (hh g hg).le) h.le
  have hm : g + c • unitVector i ∈ C := by
    apply hu g hg
    intro j
    have hp : 0 ≤ unitVector i j := by rw [unitVector,Pi.single_apply];split <;> simp
    exact le_add_of_nonneg_right (mul_nonneg hc hp)
  have he := hh _ hm
  rw [map_add,map_smul,smul_eq_mul,show c * f (unitVector i) = v-f g from
    div_mul_cancel₀ _ h.ne] at he
  linarith only [he]

theorem weights (ht : Times n t) (hc : IsClosed C) (hv : Convex ℝ C)
    (hu : ∀ g ∈ C, ∀ w, (∀ i, g i ≤ w i) → w ∈ C) (hn : C.Nonempty)
    (hd : Disjoint (body n t) C) :
    ∃ w ∈ simplex n, ∃ r, support t w < r ∧ ∀ g ∈ C, r ≤ GridGame.price w g := by
  obtain ⟨f,u,v,hl,he,hh⟩ := geometric_hahn_banach_compact_closed
    (convex_body n t) (compact_body ht) hv hc hd
  obtain ⟨g,hg⟩ := hn
  have hp := positive_entries hu hg hh
  have hv' : 0 < v := by
    have h := hl 0 (empty_vector ht)
    rw [map_zero] at h
    exact h.trans he
  have hs : 0 < ∑ i, entries f i := by
    have hn (i) (_ : i ∈ Finset.univ) := hp i
    by_contra! hz
    have ht' := (Finset.sum_eq_zero_iff_of_nonneg hn).mp
      (le_antisymm hz (Finset.sum_nonneg hn))
    have h := hv'.trans (hh g hg)
    rw [← linear_price] at h
    simp only [GridGame.price,ht' _ (Finset.mem_univ _),zero_mul,
      Finset.sum_const_zero,lt_self_iff_false] at h
  let d := (∑ i, entries f i)⁻¹
  have hpos : 0 < d := inv_pos.mpr hs
  let w := d • entries f
  have hw : w ∈ simplex n := by
    refine ⟨fun i => mul_nonneg hpos.le (hp i),?_⟩
    simp only [w,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  refine ⟨w,hw,d*v,?_,fun z hz => ?_⟩
  · obtain ⟨y,hy,hey,_⟩ := realizes ht w
    rw [← hey,show w = d • entries f from rfl,price_smul,linear_price]
    exact mul_lt_mul_of_pos_left ((hl y hy).trans he) hpos
  rw [show w = d • entries f from rfl,price_smul,linear_price]
  exact mul_le_mul_of_nonneg_left (hh z hz).le hpos.le

end RegularCapacity.Truncated
end

/-!
# Truncated row criterion and its maximizing weight
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame
open Projection (closed_forall nested_limit)
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε κ ρ : ℝ}
  {X Y Z U V : Lp ℝ 2 μ}
  (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}
variable {L : ℝ}

def prices (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (L : ℝ) (w : Fin n → ℝ) :=
  (fun Y => price w (F.sizes (Y-Z))) '' Box μ L

def R (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (L : ℝ) (w : Fin n → ℝ) :=
  sInf (prices F Z L w)

def score (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ)
    (b L : ℝ) (w : Fin n → ℝ) := b * R F Z L w - support t w

def Θ (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ) (b L : ℝ) :=
  sSup (score F t Z b L '' simplex n)

theorem prices_ne (Z : Lp ℝ 2 μ) (hL : 0 ≤ L) (w : Fin n → ℝ) : (prices F Z L w).Nonempty :=
  ⟨_,0,box_zero μ hL,rfl⟩

theorem R_le (Z : Lp ℝ 2 μ) (hw : ∀ i, 0 ≤ w i) (hy : Y ∈ Box μ L) :
    R F Z L w ≤ price w (F.sizes (Y-Z)) := by
  refine csInf_le (s := prices F Z L w) ?_ ⟨Y,hy,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨U,_,rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (norm_nonneg _)

theorem greater (ht : Times n t) (Z : Lp ℝ 2 μ) (hb : 0 ≤ b)
    (hL : 0 ≤ L) (hw : ∀ i, 0 ≤ w i) :
    a ≤ score F t Z b L w ↔
      ∀ Y ∈ Box μ L, ∀ g ∈ body n t, a ≤ b * price w (F.sizes (Y-Z)) - price w g := by
  constructor
  · intro h Y hy g hg
    exact h.trans (sub_le_sub (mul_le_mul_of_nonneg_left (R_le F Z hw hy) hb)
      (support_bound ht w hg))
  intro h
  obtain ⟨g,hg,he,_⟩ := realizes ht w
  rw [score,← he]
  rcases hb.eq_or_lt with rfl|hp
  · simpa only [zero_mul] using h 0 (box_zero μ hL) g hg
  rw [le_sub_iff_add_le,← div_le_iff₀' hp]
  refine le_csInf (prices_ne F Z hL w) ?_
  rintro _ ⟨Y,hy,rfl⟩
  exact (div_le_iff₀' hp).mpr (le_sub_iff_add_le.mp (h Y hy g hg))

theorem semicont (ht : Times n t) (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    UpperSemicontinuousOn (score F t Z b L) (simplex n) := by
  intro w hw r hr
  have h := not_le.mpr hr
  rw [greater F ht Z hb hL hw.1] at h
  push Not at h
  obtain ⟨Y,hy,g,hg,he⟩ := h
  let f := fun v => b * price v (F.sizes (Y-Z)) - price v g
  have hc : Continuous f := by unfold f price;fun_prop
  have he' : ∀ᶠ v in 𝓝[simplex n] w, f v < r :=
    hc.continuousWithinAt.eventually (gt_mem_nhds he)
  filter_upwards [he',self_mem_nhdsWithin] with v hv hv'
  exact ((greater F ht Z hb hL hv'.1).mp le_rfl Y hy g hg).trans_lt hv

theorem attained (ht : Times n t) (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    IsGreatest (score F t Z b L '' simplex n) (Θ F t Z b L) := by
  obtain ⟨w,hw,hm⟩ := (semicont F ht Z hb hL).exists_isMaxOn
    (simplex_ne ht.positive) (simplex_compact _)
  have hh : IsGreatest (score F t Z b L '' simplex n) (score F t Z b L w) :=
    ⟨⟨w,hw,rfl⟩,forall_mem_image.mpr fun _ hv => hm hv⟩
  rwa [Θ,hh.csSup_eq]

theorem monotone (ht : Times n t) (Z : Lp ℝ 2 μ) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    theta F t Z b ≤ Θ F t Z b L := by
  obtain ⟨w,hw,he⟩ := (max_gap F ht Z hb).1
  have hh : cost F Z w ≤ R F Z L w := by
    refine le_csInf (prices_ne F Z hL w) ?_
    rintro _ ⟨Y,hy,rfl⟩
    exact cost_le F Z hw.1 hy.1
  rw [← he]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hh hb) le_rfl).trans
    ((attained F ht Z hb hL).2 ⟨w,hw,rfl⟩)

end RegularCapacity.Truncated
end

/-!
# One row and one column for every simplex weight
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame
open Projection (closed_forall nested_limit)
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε κ ρ : ℝ}
  {X Y Z U V : Lp ℝ 2 μ}
  (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}
variable {L : ℝ}

omit [IsFiniteMeasure μ] in
theorem price_offer (Z Y : Lp ℝ 2 μ) (b ρ : ℝ) (hw : w ∈ simplex n) :
    price w (offer F Z b ρ Y) = b * price w (F.sizes (Y-Z)) - ρ := by
  simp only [price,offer,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm (w i) b _)

theorem common (ht : Times n t) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    Θ F t Z b L ≤ ρ ↔ ∃ g ∈ body n t, ∃ Y ∈ Box μ L, ∀ i, b * F.sizes (Y-Z) i ≤ g i + ρ := by
  constructor
  · intro h
    by_contra hn
    have hd : Disjoint (body n t) (region F Z b L ρ) := by
      apply Set.disjoint_left.mpr
      exact fun g hg h' => hn ⟨g,hg,h'⟩
    obtain ⟨w,hw,r,hr,he⟩ := weights ht (closed_region F Z hb L ρ)
      (convex_region F Z hb L ρ) (fun _ hg _ => upper F hg)
      ⟨_,offer_mem F Z b ρ (box_zero μ hL)⟩ hd
    have hh : r + ρ - support t w ≤ score F t Z b L w := by
      apply (greater F ht Z hb hL hw.1).mpr
      intro Y hy g hg
      have hv := he _ (offer_mem F Z b ρ hy)
      rw [price_offer F _ _ _ _ hw] at hv
      linarith only [hv,support_bound ht w hg]
    have hu : score F t Z b L w ≤ Θ F t Z b L := (attained F ht Z hb hL).2 ⟨w,hw,rfl⟩
    linarith only [h,hh,hu,hr]
  rintro ⟨g,hg,Y,hy,he⟩
  obtain ⟨w,hw,hw'⟩ := (attained F ht Z hb hL).1
  have hh : price w (offer F Z b ρ Y) ≤ price w g :=
    price_mono hw.1 fun i => sub_le_iff_le_add.mpr (he i)
  rw [price_offer F _ _ _ _ hw] at hh
  rw [← hw',score]
  linarith only [hh,mul_le_mul_of_nonneg_left (R_le F Z hw.1 hy) hb,support_bound ht w hg]

theorem pay (ht : Times n t) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hk : 0 < κ) (hr : ρ ∈ Icc (0:ℝ) κ) (hg : (fun _ : Fin n => κ) ∈ body n t)
    (h : Θ F t Z b L ≤ ρ) :
    Load F t Z (((1-ρ/κ)*b)^2) := by
  have hp := mul_nonneg (sub_nonneg.mpr ((div_le_one hk).mpr hr.2)) hb
  exact (sq_iff _ ht hp).mpr (buffer F ht hb hk hr hg ((monotone F ht Z hb hL).trans h))

open RationalGrid
variable {m : ℕ}

theorem quantitative (hm : 16 ≤ m) (hb : 0 ≤ b) (hL : 0 ≤ L) (hr : 0 ≤ ρ)
    (hρ : 4*(m:ℝ)^5 * ρ ≤ 1)
    (h : Θ (GridObservation.row (times hm).positive) (nodes m (cut hm))
      (GridObservation.endpoint (times hm) (strict hm)) b L ≤ ρ) :
    (1-4*(m:ℝ)^5*ρ)^2*b^2 ≤ RationalGrid.value hm := by
  have hκ := seed_pos hm
  have he : ρ / seed m = 4*(m:ℝ)^5 * ρ := by rw [seed_eq,one_div,div_inv_eq_mul,mul_comm]
  have hr' := (div_le_one hκ).mp (he.trans_le hρ)
  rw [← he,← mul_pow]
  exact (GridObservation.gaussian_iff (times hm) (strict hm) (sq_nonneg _)).mp
    (pay _ (times hm) hb hL hκ ⟨hr,hr'⟩ (RationalGrid.common hm) h)

end RegularCapacity.Truncated
end
