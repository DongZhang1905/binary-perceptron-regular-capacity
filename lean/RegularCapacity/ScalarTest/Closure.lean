import RegularCapacity.ScalarTest.Pairing

/-!
# Vanishing deficits with a different column path at every precision
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

open MeasureTheory Filter Topology Set
open Projection Remaining
open scoped InnerProductSpace
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Lp ℝ 2 μ} {Z : Lp ℝ 2 μ} {F : Information Ω}
  {L : ℕ → Columns.Path} {P : Columns.Path} {a : ℝ}

theorem closed (ha : 0 < a) (hl : Columns.Converges L P)
    (hw : ∀ n, Within (F.past μ) a (capacityAt (L n).h 0) (capacityAt (L n).h) (X n))
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, deficit (Z+X n) ≤ ε) :
    Accept F Z a P := by
  have hb (n) : a * ‖X n‖^2 ≤ 1 :=
    (hw n).1.trans (by simpa using capacity_bound (L n) ⟨le_rfl,zero_le_one⟩)
  obtain ⟨D,hD⟩ := tail_point (B := 1/a)
    (Eventually.of_forall fun n => (le_div_iff₀' ha).mpr (hb n))
  have hz : deficit (Z+D) ≤ 0 := by
    by_contra! he
    have hu := hD _ (target_closed (F.past μ) a 1 (fun _ => 1) Z (deficit (Z+D)/2))
      (target_convex _ ha.le _ _ _ _) (by
        filter_upwards [hd _ (half_pos he)] with n hn
        refine target_iff.mpr ⟨⟨hb n,?_⟩,hn⟩
        intro r hr
        exact ((hw n).2 r hr).trans
          ((capacity_bound (L n) hr).trans (sub_le_self _ hr.1)))
    exact (half_lt_self he).not_ge (target_iff.mp hu).2
  refine accept_iff.mpr ⟨D,?_,?_,?_⟩
  · filter_upwards [deficit_zero (le_antisymm hz (deficit_nonneg _)),Lp.coeFn_add Z D]
      with ω hω he
    exact hω.trans_eq he
  · refine hD.bound ha tendsto_const_nhds (hl.weak.remaining 0 le_rfl) (fun d => ‖d‖^2)
      (continuous_norm.pow 2) ?_ (Eventually.of_forall fun n => (hw n).1)
    intro r x hx y hy u v hu hv hs
    change ‖u • x + v • y‖^2 ≤ r
    simpa only [one_mul] using norm_mix zero_le_one hu hv hs
      (show 1*‖x‖^2 ≤ r by rw [one_mul]; exact hx)
      (show 1*‖y‖^2 ≤ r by rw [one_mul]; exact hy)
  intro r hr
  let G := F.past μ
  refine hD.bound ha tendsto_const_nhds (hl.weak.remaining r hr.1)
    (fun d => ‖G.residual r d‖^2)
    ((continuous_id.sub (G.space r).starProjection.continuous).norm.pow 2) ?_
    (Eventually.of_forall fun n => (hw n).2 r hr)
  intro c x hx y hy u v hu hv hs
  have he : G.residual r (u • x+v • y) = u • G.residual r x+v • G.residual r y := by
    simp only [Past.residual,Past.predict,map_add,map_smul,smul_sub]
    abel
  change ‖G.residual r _‖^2 ≤ c
  rw [he]
  simpa only [one_mul] using norm_mix zero_le_one hu hv hs
    (show 1*‖G.residual r x‖^2 ≤ c by rw [one_mul]; exact hx)
    (show 1*‖G.residual r y‖^2 ≤ c by rw [one_mul]; exact hy)

theorem limit (ha : 0 < a)
    (he : ∀ ε > 0, ∃ (P : Columns.Path) (D : Lp ℝ 2 μ), Columns.Full P ∧
      Within (F.past μ) a (capacityAt P.h 0) (capacityAt P.h) D ∧ deficit (Z+D) ≤ ε) :
    TestR F Z a := by
  choose L X hf hw hd using fun n : ℕ => he (1 / ((n:ℝ)+1)) (by positivity)
  obtain ⟨r,P,hr,hp⟩ := Columns.sequential L hf
  refine ⟨P,hp.full (fun n => hf (r n)),closed (X := X ∘ r) ha hp (fun n => hw (r n)) ?_⟩
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.comp hr.tendsto_atTop).eventually (gt_mem_nhds hε)] with n hn
  exact (hd (r n)).trans hn.le

end RegularCapacity.ScalarTest
end

/-!
# Exact zero-deficit threshold for the relaxation with full column paths
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}
open ScalarClock
open Stochastic (ito integralAt)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {g : Integrand H} {s : ℝ}
variable {b : ℝ → Lp ℝ 2 μ} {a : ℝ} {u : ℝ → ℝ}
open ScalarRow (reference_mem offset)

open ScalarRow (charge Control)

/-- The row can use any absolutely continuous schedule. The column is
specified by its full marginal path, with no Brownian realization assumed. -/
def Relaxed (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ (P : Columns.Path) (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H),
    Columns.Full P ∧ Adapted H p b ∧ AEStronglyMeasurable b timeMeasure ∧
    (∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ P.h t ^ 2) ∧
    deficit (Positive.endpoint H + offset H p b g) ≤ ε

def Exact (a : ℝ) : Prop :=
  ∃ (P : Columns.Path) (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H),
    Columns.Full P ∧ Control H p b g ∧
    (∀ᵐ z ∂Stochastic.ν H, 1 + g z ≤ 1) ∧
    (∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ P.h t ^ 2) ∧
    (∀ᵐ ω ∂μ, 0 ≤ (Positive.endpoint H + offset H p b g) ω)

theorem necessary (ha : 0 < a) (he : Relaxed H a) : a ≤ Canonical.value := by
  apply (Canonical.natural_iff H ha).mp
  apply limit ha
  intro ε hε
  obtain ⟨P,p,b,g,hp,hb,hm,hc,hd⟩ := he ε hε
  exact ⟨P,offset H p b g,hp,hb.within hm ha (P.integrable_sq 0 1) hc,hd⟩

theorem sufficient (ha : a ≤ Canonical.value) : Exact H a := by
  obtain ⟨_,P,x,f,hf⟩ := (Carry.maximum H).1
  obtain ⟨p,Q,b,g,_,hc,hs,he,_,ht⟩ := ScalarRow.realize H hf
  refine ⟨P,p,b,g,hf.full,hc,hs,?_,ht⟩
  filter_upwards [he,domain] with t h ht'
  have hn : 0 ≤ charge H p b g t :=
    add_nonneg (sq_nonneg _) (mul_nonneg
      (div_nonneg (velocity_nonneg _ _) (hc.clock.range ht').1)
      (integral_nonneg fun _ => sq_nonneg _))
  exact (mul_le_mul_of_nonneg_right ha hn).trans_eq h

theorem relax (he : Exact H a) : Relaxed H a := by
  obtain ⟨P,p,b,g,hp,hc,_,he,ht⟩ := he
  intro ε hε
  refine ⟨P,p,b,g,hp,adapted hc,hc.measurable,he,le_trans (le_of_eq ?_) hε.le⟩
  apply integral_eq_zero_of_ae
  filter_upwards [ht] with ω hω
  exact max_eq_left (neg_nonpos.mpr hω)

theorem threshold (ha : 0 < a) :
    (Relaxed H a ↔ a ≤ Canonical.value) ∧ (Exact H a ↔ a ≤ Canonical.value) :=
  ⟨⟨necessary H ha,fun h => relax H (sufficient H h)⟩,
    ⟨fun h => necessary H ha (relax H h),sufficient H⟩⟩

end RegularCapacity.ScalarTest
end
