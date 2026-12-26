import RegularCapacity.Action.Finite

/-!
# Nonnegative multipliers and a common correction for a finite family
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Spectral
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {a A : ℝ} {tail : ℝ → ℝ} {Z : Lp ℝ 2 μ} {F : Past (Lp ℝ 2 μ)}

omit [IsFiniteMeasure μ] in
theorem Weighted.nonneg (h : Weighted F Z a A tail) (ha : 0 < a)
    (s : Finset Checkpoint) (l : Checkpoint → ℝ) (hl : ∀ i ∈ s, 0 ≤ l i)
    (w : ℝ) (hw : 0 ≤ w) (M : ℝ) (hM : 0 ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D, a*(w*‖D‖^2 + ∑ i ∈ s, l i*‖F.residual i D‖^2 + M*deficit (Z+D)) ≤
      w*A + ∑ i ∈ s, l i*tail i + δ := by
  let u := (δ/2)/(|A|+1)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨D,hD⟩ := h s l hl (w+u) (by positivity) M hM _ (half_pos hδ)
  have h' : u*A ≤ δ/2 := (mul_le_mul_of_nonneg_left
    ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)) hu.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))
  exact ⟨D,by linarith only [hD,h',mul_nonneg (mul_nonneg ha.le hu.le) (sq_nonneg ‖D‖)]⟩

theorem Weighted.finite (h : Weighted F Z a A tail) (ha : 0 < a)
    (s : Finset Checkpoint) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, a*‖D‖^2 ≤ A+ε ∧ a*deficit (Z+D) ≤ ε ∧
      ∀ i ∈ s, a*‖F.residual (i : ℝ) D‖^2 ≤ tail i+ε := by
  have hw : ∀ w : Option (Option s) → ℝ, 0 ≤ w → ∀ δ : ℝ, 0 < δ →
      ∃ D, ∑ i, w i * gap F Z a A tail s D i ≤ δ := by
    intro w hn δ hδ
    let l (i : Checkpoint) := if h : i ∈ s then w (some (some ⟨i,h⟩)) else 0
    have hl : ∀ i ∈ s, 0 ≤ l i := by
      intro i hi; rw [show l i = _ from dite_eq_left hi]; exact hn _
    obtain ⟨D,hD⟩ := h.nonneg ha s l hl _ (hn none) _ (hn (some none)) δ hδ
    refine ⟨D,?_⟩
    rw [Fintype.sum_option,Fintype.sum_option]
    have he : ∑ i : s, w (some (some i)) * gap F Z a A tail s D (some (some i)) =
        ∑ i ∈ s, l i * (a*‖F.residual i D‖^2-tail i) := by
      rw [← Finset.sum_attach s,Finset.attach_eq_univ]
      apply Finset.sum_congr rfl
      intro i _
      simp [gap,l]
    rw [he]
    simp only [gap,mul_sub,Finset.sum_sub_distrib,mul_left_comm (l _) a,← Finset.mul_sum]
    linarith only [hD]
  obtain ⟨D,hD⟩ := finite_feasible (gap_convex F Z ha.le A tail s) hw hε
  exact ⟨D,by linarith only [show a*‖D‖^2-A < ε from hD none],(hD (some none)).le,
    fun i hi => by linarith only [show a*‖F.residual (i : ℝ) D‖^2-tail i < ε from hD (some (some ⟨i,hi⟩))]⟩

end RegularCapacity.Action
end

/-!
# One terminal correction at all prediction times
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Spectral
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {a A : ℝ} {tail : ℝ → ℝ} {Z : Lp ℝ 2 μ} {F : Past (Lp ℝ 2 μ)}

def tests (F : Past (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (a A : ℝ) (tail : ℝ → ℝ)
    (j : Finset Checkpoint × ℕ) : Set (Lp ℝ 2 μ) :=
  {D | a*‖D‖^2 ≤ A+accuracy j.2 ∧ (∀ ξ, UnitTest ξ → a*(-⟪Z+D,ξ⟫_ℝ) ≤ accuracy j.2) ∧
    ∀ i ∈ j.1, a*‖F.residual (i : ℝ) D‖^2 ≤ tail i+accuracy j.2}

variable {j : Finset Checkpoint × ℕ} {D : Lp ℝ 2 μ}

omit [IsFiniteMeasure μ] in
theorem tests_closed : IsClosed (tests F Z a A tail j) := by
  unfold tests
  simp only [ofPred_and]
  refine (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const).inter
    (IsClosed.inter ?_ ?_)
  · exact closed_forall fun _ => closed_forall fun _ => isClosed_le
      (continuous_const.mul ((continuous_const.add continuous_id).inner
        (𝕜 := ℝ) continuous_const).neg) continuous_const
  exact closed_forall fun i => closed_forall fun _ => isClosed_le (continuous_const.mul
    ((continuous_id.sub (F.space i).starProjection.continuous).norm.pow 2)) continuous_const

omit [IsFiniteMeasure μ] in
theorem tests_convex (ha : 0 ≤ a) : Convex ℝ (tests F Z a A tail j) := by
  intro X hX Y hY u v hu hv hs
  refine ⟨norm_mix ha hu hv hs hX.1 hY.1,?_,?_⟩
  · intro ξ hξ
    have he : Z+(u • X+v • Y) = u • (Z+X)+v • (Z+Y) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hs,one_smul]
    rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left (hX.2.1 ξ hξ) hu,
      mul_le_mul_of_nonneg_left (hY.2.1 ξ hξ) hv,congrArg (fun t => t*accuracy j.2) hs]
  · intro i hi
    have he : F.residual i (u • X+v • Y) = u • F.residual i X+v • F.residual i Y := by
      simp only [Past.residual,Past.predict,map_add,map_smul,smul_sub]
      abel
    rw [he]
    exact norm_mix ha hu hv hs (hX.2.2 i hi) (hY.2.2 i hi)

omit [IsFiniteMeasure μ] in
theorem tests_anti : Antitone (tests F Z a A tail) := by
  intro i j hij D hD
  have ht : accuracy j.2 ≤ accuracy i.2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (i.2:ℝ)+1)
      (add_le_add (Nat.cast_le.mpr hij.2) le_rfl)
  exact ⟨hD.1.trans (add_le_add le_rfl ht),fun ξ hξ => (hD.2.1 ξ hξ).trans ht,
    fun r hr => (hD.2.2 r (hij.1 hr)).trans (add_le_add le_rfl ht)⟩

end RegularCapacity.Action
end

/-!
# Passing to the exact constraints
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Spectral
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {a A : ℝ} {tail : ℝ → ℝ} {Z : Lp ℝ 2 μ} {F : Past (Lp ℝ 2 μ)}

theorem Weighted.within (h : Weighted F Z a A tail) (ha : 0 < a) :
    ∃ D, Within F a A tail D ∧ deficit (Z+D) ≤ 0 := by
  have hb (j : Finset Checkpoint × ℕ) :
      ∃ D ∈ tests F Z a A tail j, ‖D‖^2 ≤ (A+1)/a := by
    obtain ⟨D,hD,hd,ht⟩ := h.finite ha j.1 (accuracy_pos j.2)
    have h₁ : accuracy j.2 ≤ 1 := (div_le_iff₀ (by positivity : 0 < (j.2:ℝ)+1)).2
      (by simp)
    exact ⟨D,⟨hD,fun ξ hξ => (mul_le_mul_of_nonneg_left
      (deficit_bound _ hξ) ha.le).trans hd,ht⟩,(le_div_iff₀ ha).2
      ((mul_comm _ _).le.trans (hD.trans (add_le_add le_rfl h₁)))⟩
  obtain ⟨D,hD⟩ := directed_limit (fun _ => tests_closed)
    (fun _ => tests_convex ha.le) tests_anti hb
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · exact sub_nonpos.mp (ge_of_tendsto accuracy_zero
      (Eventually.of_forall fun n => by linarith only [(hD (∅,n)).1]))
  · intro r hr
    exact sub_nonpos.mp (ge_of_tendsto accuracy_zero (Eventually.of_forall fun n => by
      have hx := (hD ({⟨r,hr⟩},n)).2.2 ⟨r,hr⟩ (Finset.mem_singleton_self _)
      change a*‖F.residual r D‖^2 ≤ tail r + accuracy n at hx
      linarith only [hx]))
  obtain ⟨ξ,hξ,he⟩ := deficit_attained (Z+D)
  rw [← he]
  apply nonpos_of_mul_nonpos_right _ ha
  exact ge_of_tendsto accuracy_zero (Eventually.of_forall fun n => (hD (∅,n)).2.1 ξ hξ)

theorem Weighted.feasible {G : Information Ω}
    (h : Weighted (G.past μ) Z a A tail) (ha : 0 < a) : Feasible G Z a A tail := by
  obtain ⟨D,hw,hd⟩ := h.within ha
  have hz := deficit_zero (le_antisymm hd (deficit_nonneg _))
  refine ⟨D,?_,(G.within_iff _ _ _ _).mp hw⟩
  filter_upwards [hz,Lp.coeFn_add Z D] with ω hω he
  exact hω.trans_eq he

end RegularCapacity.Action
end

/-!
# How an adapted displacement changes weighted prediction errors
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {r v w c : ℝ} {F : Past H} {Y : H}

def radius (w : ℝ) := 1/(2*w)

theorem radius_pos (hw : 0 < w) : 0 < radius w := by unfold radius; positivity

theorem radius_mono (hw : 0 < w) (h : w ≤ v) : radius v ≤ radius w :=
  div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)

theorem sq_scaled (r : ℝ) (X : H) : ‖r • X‖^2 = r^2 * ‖X‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem initial_change (hw : 0 < w) (X : H) :
    w*‖-(radius w • X)‖^2 = radius w/2 * ‖X‖^2 := by
  rw [norm_neg,sq_scaled,radius]; field_simp

theorem change_square (hw : 0 < w) (hv : 0 < v) (X Y : H) :
    v*‖X‖^2+(radius w-radius v)/2*‖Y‖^2 - w*‖X-(radius w-radius v) • Y‖^2 =
      (v-w)*‖X+radius v • Y‖^2 := by
  rw [norm_sub_sq_real,norm_add_sq_real,sq_scaled,sq_scaled,real_inner_smul_right,
    real_inner_smul_right,radius,radius]
  field_simp
  ring

theorem split_norm (F : Past H) (X : H) (r : ℝ) :
    ‖F.predict r X‖^2 + ‖F.residual r X‖^2 = ‖X‖^2 := by
  have he : F.predict r X = X-F.residual r X := (sub_sub_cancel X _).symm
  rw [he,norm_sub_sq_real,F.residual_inner]; ring

theorem residual_shift (hY : Y ∈ F.space r) (X : H) (c : ℝ) :
    F.residual r (X-c • Y) = F.residual r X := by
  simp only [Past.residual,Past.predict,map_sub,map_smul,Submodule.starProjection_eq_self_iff.mpr hY]
  abel

theorem change_energy (hY : Y ∈ F.space r) (hw : 0 < w) (hc : 0 ≤ c) (X : H) :
    w*‖X-(radius w-radius (w+c)) • Y‖^2 + c*‖F.residual r X‖^2 ≤
      (w+c)*‖X‖^2+(radius w-radius (w+c))/2*‖Y‖^2 := by
  have h := change_square hw (add_pos_of_pos_of_nonneg hw hc) (F.predict r X) Y
  rw [add_sub_cancel_left] at h
  have hle := sub_nonneg.mp ((mul_nonneg hc (sq_nonneg _)).trans h.ge)
  have ht := split_norm F (X-(radius w-radius (w+c)) • Y) r
  rw [residual_shift hY,show F.predict r (X-(radius w-radius (w+c)) • Y) =
      F.predict r X-(radius w-radius (w+c)) • Y by
    simp only [Past.predict,map_sub,map_smul,Submodule.starProjection_eq_self_iff.mpr hY]] at ht
  rw [← ht,← split_norm F X r]
  linarith only [hle]

end RegularCapacity.Action
end

/-!
# Displacements at the ordered prediction times
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {r v w c : ℝ} {F : Past H} {Y : H}

def expense (F : Past H) (w : ℝ) (s : Finset Checkpoint)
    (l : Checkpoint → ℝ) (X : H) :=
  w*‖X‖^2 + ∑ i ∈ s, l i*‖F.residual i X‖^2

theorem expense_empty (F : Past H) (hw : 0 < w) (l : Checkpoint → ℝ) (Y : H) :
    expense F w ∅ l (-(radius w • Y)) = radius w/2 * ‖Y‖^2 := by
  simpa only [expense,Finset.sum_empty,add_zero] using initial_change hw Y

theorem expense_step {s : Finset Checkpoint} {i : Checkpoint} {l : Checkpoint → ℝ}
    (hi : i ∉ s) (hmin : ∀ j ∈ s, i ≤ j) (hY : Y ∈ F.space i)
    (hw : 0 < w) (hl : 0 ≤ l i) (X : H) :
    expense F w (insert i s) l (X-(radius w-radius (w+l i)) • Y) ≤
      expense F (w+l i) s l X+(radius w-radius (w+l i))/2*‖Y‖^2 := by
  have he (d : ℝ) : ∑ j ∈ s, l j * ‖F.residual j (X-d • Y)‖^2 =
      ∑ j ∈ s, l j * ‖F.residual j X‖^2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [residual_shift (F.increasing (hmin j hj) hY)]
  rw [expense,expense,Finset.sum_insert hi,he,residual_shift hY]
  linarith only [change_energy hY hw hl X]

end RegularCapacity.Action
end

/-!
# Column budgets for the Brownian prediction times
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns Projection
variable {a B r w u v x : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}

def remaining (P : Path) (t : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioc x 2, funds P t y

theorem remaining_add (he : Evolution a p t D P B) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    remaining P t u = (∫ y in Ioc u v, funds P t y) + remaining P t v := by
  have h (i j : ℝ) (hi : 0 ≤ i) (hj : j ≤ 2) : IntegrableOn (funds P t) (Ioc i j) :=
    (funds_int he).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hi hj) le_rfl)
  have hd : Disjoint (Ioc u v) (Ioc v 2) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  rw [remaining,← Ioc_union_Ioc_eq_Ioc huv hv,
    setIntegral_union hd measurableSet_Ioc (h u v hu hv) (h v 2 (hu.trans huv) le_rfl)]
  rfl

theorem remaining_le (he : Evolution a p t D P B) (hx : 0 ≤ x)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : r ≤ t x) :
    remaining P t x ≤ capacityAt P.h r := by
  let C := he.clocks.var.change
  let f (y : ℝ) := (P.h y)^2
  have hc := C.total_eq (Integrable.indicator (P.integrable_sq 0 1)
    (measurableSet_Ici (a := r)))
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,← integral_indicator
    measurableSet_Ioi,← C.total_eq (Integrable.indicator (P.integrable_sq 0 1)
      (measurableSet_Ioi (a := r)))] at hc
  have hi : ∀ s : Set ℝ, MeasurableSet s →
      (∫ y, C.T y * s.indicator f (t y) ∂window) = ∫ y in t ⁻¹' s, funds P t y ∂window := by
    intro s h
    rw [← integral_indicator (C.monotone.measurable h)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases hy : t y ∈ s <;> simp [hy,f,funds,C,Shape.change]
  rw [hi _ measurableSet_Ici,hi _ measurableSet_Ioi] at hc
  have hI := (C.bound (P.integrable_sq 0 1) (fun _ => sq_nonneg _)).2 r hr
  change (∫ y in t ⁻¹' Ioi r, funds P t y ∂window) ≤ capacityAt P.h r at hI
  rw [← hc] at hI
  apply le_trans _ hI
  have hsub : Ioc x 2 ⊆ t ⁻¹' Ici r := fun y hy => hs.trans (C.monotone hy.1.le)
  have h := setIntegral_mono_set (funds_int he).integrableOn
    (Eventually.of_forall (funds_nonneg he)) (Eventually.of_forall hsub)
  rwa [window,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hx le_rfl)] at h

theorem hit (he : Evolution a p t D P B) (hx : x ≤ 2) (hr : r ≤ 1)
    (hs : qtime p t x ≤ r) : ∃ y ∈ Icc x 2, qtime p t y = r := by
  exact intermediate_value_Icc hx he.clocks.q_shape.lip.continuous.continuousOn
    ⟨hs,hr.trans_eq he.clocks.q_shape.endval.symm⟩

theorem remaining_q (he : Evolution a p t D P B) (hx : 0 ≤ x) :
    remaining P t x ≤ capacityAt P.h (qtime p t x) :=
  remaining_le he hx (he.clocks.q_shape.mem x)
    (mul_le_of_le_one_left (he.clocks.var.mem x).1 (he.clocks.phys.mem x).2)

end RegularCapacity.Action
end
