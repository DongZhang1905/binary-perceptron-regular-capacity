import RegularCapacity.Ito.Second

/-!
# A square-integrable running maximum for continuous processes
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
variable {m : ℝ → MeasurableSpace Ω} {F : ℝ → Ω → ℝ} {a b : ℝ}
variable {X Y Z : Ω → ℝ}

section
omit m₀
def peak (F : ℝ → Ω → ℝ) (s : Finset ℝ) (w : Ω) :=
  ((s.sup (fun t => (F t w).toNNReal) : NNReal) : ℝ)

theorem peak_pos (F : ℝ → Ω → ℝ) (s : Finset ℝ) (w : Ω) : 0 ≤ peak F s w :=
  NNReal.coe_nonneg _

theorem peak_empty (F : ℝ → Ω → ℝ) : peak F ∅ = 0 := by ext; simp [peak]

theorem peak_insert (F : ℝ → Ω → ℝ) (s : Finset ℝ) (a : ℝ) :
    peak F (insert a s) = F a ⊔ peak F s := by
  ext w
  change _ = max (F a w) (peak F s w)
  simp only [peak,Finset.sup_insert,NNReal.coe_max,Real.coe_toNNReal']
  rw [max_assoc,max_eq_right (NNReal.coe_nonneg _)]

theorem le_peak {t : ℝ} {s : Finset ℝ} (F : ℝ → Ω → ℝ) (ht : t ∈ s) (w : Ω) :
    F t w ≤ peak F s w := (Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun u => (F u w).toNNReal) ht))

theorem peak_le {s : Finset ℝ} {c : ℝ} (hc : 0 ≤ c)
    {w : Ω} (h : ∀ t ∈ s, F t w ≤ c) : peak F s w ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa only [peak_empty,Pi.zero_apply] using hc
  | @insert a s ha ih =>
    rw [peak_insert,Pi.sup_apply]
    exact sup_le (h _ (Finset.mem_insert_self _ _)) (ih fun _ he => h _ (Finset.mem_insert_of_mem he))

end

theorem peak_two {s : Finset ℝ} (h : ∀ t ∈ s, MemLp (F t) 2 μ) :
    MemLp (peak F s) 2 μ := by
  induction s using Finset.induction_on with
  | empty => rw [peak_empty]; exact MemLp.zero
  | @insert a s ha ih =>
    rw [peak_insert]
    exact (h _ (Finset.mem_insert_self _ _)).sup (ih fun _ he => h _ (Finset.mem_insert_of_mem he))

theorem peak_known {s : Finset ℝ} (h : ∀ t ∈ s, StronglyMeasurable (F t)) :
    StronglyMeasurable (peak F s) := by
  induction s using Finset.induction_on with
  | empty => rw [peak_empty]; exact stronglyMeasurable_const
  | @insert a s ha ih =>
    rw [peak_insert]
    exact (h _ (Finset.mem_insert_self _ _)).sup (ih fun _ he => h _ (Finset.mem_insert_of_mem he))

end RegularCapacity.Step
end

/-!
# The finite maximum inequality by summing the successive increases of the maximum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
variable {m : ℝ → MeasurableSpace Ω} {F : ℝ → Ω → ℝ} {a b : ℝ}
variable {X Y Z : Ω → ℝ}

theorem pair_sub_left (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) :
    pair μ (X-Y) Z = pair μ X Z-pair μ Y Z := by
  rw [swap,Step.sub hz hx hy,swap Z X,swap Z Y]

theorem max_step (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    second μ (X ⊔ Y) - second μ Y ≤ 2*pair μ (X ⊔ Y-Y) X := by
  rw [second,second,pair,← integral_sub (hx.sup hy).integrable_sq hy.integrable_sq,
    ← integral_const_mul]
  refine integral_mono ((hx.sup hy).integrable_sq.sub hy.integrable_sq)
    ((((hx.sup hy).sub hy).integrable_mul hx).const_mul 2) ?_
  intro w
  change (max (X w) (Y w))^2-Y w^2 ≤ 2*((max (X w) (Y w)-Y w)*X w)
  rcases le_total (X w) (Y w) with h|h
  · rw [max_eq_right h,sub_self,sub_self,zero_mul,mul_zero]
  rw [max_eq_left h]
  nlinarith [sq_nonneg (X w-Y w)]

theorem close_square (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (h : second μ X ≤ 2*pair μ X Y) :
    second μ X ≤ 4 * second μ Y := by
  have he : pair μ X ((2:ℝ) • Y) = 2*pair μ X Y := by
    simp only [pair,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm _ (2:ℝ),integral_const_mul]
  have h₀ := second_nonneg (μ := μ) (X-(2:ℝ) • Y)
  rw [minus hx (hy.const_smul _),he,second_scaling] at h₀
  linarith

/-- The terminal variable can dominate a signed process. -/
structure Dominates (μ : Measure Ω) (m : ℝ → MeasurableSpace Ω)
    (F : ℝ → Ω → ℝ) (Y : Ω → ℝ) (a b : ℝ) : Prop where
  mono : Monotone m
  last : MemLp Y 2 μ
  known : ∀ t ∈ Icc a b, StronglyMeasurable[m t] (F t)
  two : ∀ t ∈ Icc a b, MemLp (F t) 2 μ
  test : ∀ t ∈ Icc a b, ∀ W : Ω → ℝ, StronglyMeasurable[m t] W → MemLp W 2 μ →
    (∀ w, 0 ≤ W w) → pair μ W (F t) ≤ pair μ W Y

theorem Dominates.finite (h : Dominates μ m F Y a b)
    {s : Finset ℝ} (hs : ∀ t ∈ s, t ∈ Icc a b) :
    second μ (peak F s) ≤ 2*pair μ (peak F s) Y := by
  induction s using Finset.induction_on_max with
  | empty => simp [peak_empty,second,pair]
  | insert t s ht ih =>
    have hu := hs _ (Finset.mem_insert_self _ _)
    have hv (r) (hr : r ∈ s) := hs r (Finset.mem_insert_of_mem hr)
    have hg : StronglyMeasurable[m t] (peak F s) :=
      peak_known (m₀ := m t) (fun r hr => (h.known r (hv r hr)).mono (h.mono (ht r hr).le))
    have hi := peak_two (fun r hr => h.two r (hv r hr))
    have hf := h.two t hu
    have hp := h.test t hu _ ((@StronglyMeasurable.sup _ _ _ _ (m t) _ _ _ (h.known t hu) hg).sub hg) ((hf.sup hi).sub hi)
      (fun _ => sub_nonneg.2 (le_sup_right))
    rw [pair_sub_left (hf.sup hi) hi h.last] at hp
    rw [peak_insert]
    linarith only [ih hv,max_step hf hi,hp]

end RegularCapacity.Step
end

/-!
# The maximum inequality on a closed time interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
variable {m : ℝ → MeasurableSpace Ω} {F : ℝ → Ω → ℝ} {a b : ℝ}
variable {X Y Z : Ω → ℝ}

section
omit m₀

def upperPeak (F : ℝ → Ω → ℝ) (a b : ℝ) (w : Ω) :=
  max 0 (sSup ((fun t => F t w) '' Icc a b))

theorem upperPeak_eq {w : Ω} (hab : a ≤ b) (hc : ContinuousOn (fun t => F t w) (Icc a b)) :
    ∃ t ∈ Icc a b, upperPeak F a b w = max 0 (F t w) ∧ ∀ u ∈ Icc a b, F u w ≤ F t w := by
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  have hg : IsGreatest ((fun t => F t w) '' Icc a b) (F t w) :=
    ⟨mem_image_of_mem _ ht,by rintro _ ⟨u,hu,rfl⟩; exact h hu⟩
  exact ⟨t,ht,congrArg (max 0) hg.csSup_eq,fun _ hu => h hu⟩

theorem upperPeak_pos (F : ℝ → Ω → ℝ) (a b : ℝ) (w : Ω) :
    0 ≤ upperPeak F a b w := le_max_left _ _

theorem le_upperPeak {w : Ω} (hc : ContinuousOn (fun t => F t w) (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : F t w ≤ upperPeak F a b w := by
  obtain ⟨u,_,he,hh⟩ := upperPeak_eq (ht.1.trans ht.2) hc
  exact (hh t ht).trans ((le_max_right _ _).trans he.ge)

theorem peak_limit {u : ℕ → Icc a b} (hu : DenseRange u) {w : Ω}
    (hc : ContinuousOn (fun t => F t w) (Icc a b)) :
    Tendsto (fun n => peak F ((Finset.range n).image fun i => (u i).val) w)
      atTop (𝓝 (upperPeak F a b w)) := by
  let s := fun n => (Finset.range n).image (fun i => (u i).val)
  have hv (i n) (hi : i < n) : F (u i) w ≤ peak F (s n) w :=
    le_peak F (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) w
  have hb (n) : peak F (s n) w ≤ upperPeak F a b w := by
    refine peak_le (upperPeak_pos _ _ _ _) ?_
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact le_upperPeak hc (u i).property
  refine tendsto_order.2 ⟨?_,fun _ h => .of_forall fun n => (hb n).trans_lt h⟩
  intro x hx
  rcases lt_or_ge x 0 with hx'|hx'
  · exact .of_forall fun n => hx'.trans_le (peak_pos F (s n) w)
  obtain ⟨t,ht,he,_⟩ := upperPeak_eq ((u 0).property.1.trans (u 0).property.2) hc
  have he' : ∃ i, x < F (u i) w := by
    by_contra! hh
    have hc' : Continuous (fun z : Icc a b => F z w) :=
      continuousOn_iff_continuous_domRestrict.mp hc
    have ht' := hu.induction_on (p := fun r => F r w ≤ x) ⟨t,ht⟩
      (isClosed_le hc' continuous_const) hh
    exact hx.not_ge (he.le.trans (max_le hx' ht'))
  obtain ⟨i,hi⟩ := he'
  exact (eventually_gt_atTop i).mono fun n hn => hi.trans_le (hv i n hn)

end

theorem Dominates.maximal (h : Dominates μ m F Y a b) (hab : a ≤ b)
    (hc : ∀ w, ContinuousOn (fun t => F t w) (Icc a b)) :
    MemLp (upperPeak F a b) 2 μ ∧ second μ (upperPeak F a b) ≤ 4*second μ Y := by
  let _ : Nonempty (Icc a b) := ⟨a,le_rfl,hab⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq (Icc a b)
  let s := fun n => (Finset.range n).image (fun i => (u i).val)
  have hs (n) (t) (ht : t ∈ s n) : t ∈ Icc a b := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (u i).property
  have hi (n) : MemLp (peak F (s n)) 2 μ := peak_two fun t ht => h.two _ (hs n t ht)
  exact Ito.fatou hi (fun n => close_square (hi n) h.last (h.finite (hs n)))
    (.of_forall fun w => peak_limit hu (hc w))

end RegularCapacity.Step
end

/-!
# A coordinate maximum inequality with the exact terminal variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
variable {m : ℝ → MeasurableSpace Ω} {F : ℝ → Ω → ℝ} {a b : ℝ}
variable {X Y Z : Ω → ℝ}

variable [IsProbabilityMeasure μ]

theorem abs_test {m' : MeasurableSpace Ω} (hm : m' ≤ m₀) (hk : StronglyMeasurable[m'] X)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (he : μ[Y-X | m'] =ᵐ[μ] 0)
    (hw : StronglyMeasurable[m'] Z) (hz : MemLp Z 2 μ) (hp : ∀ w, 0 ≤ Z w) :
    pair μ Z (fun w => |X w|) ≤ pair μ Z (fun w => |Y w|) := by
  let W := fun w => if 0 ≤ X w then Z w else -Z w
  have hk' : StronglyMeasurable[m'] W :=
    (Measurable.ite (measurableSet_le measurable_const hk.measurable)
      hw.measurable hw.measurable.neg).stronglyMeasurable
  let _ : MeasurableSpace Ω := m₀
  have hi : MemLp W 2 μ := by
    refine hz.mono (hk'.mono hm).aestronglyMeasurable (.of_forall fun w => ?_)
    simp only [W]
    split <;> simp
  have h₀ := orthogonal hm hk' hi (hy.sub hx) he
  rw [Step.sub hi hy hx,sub_eq_zero] at h₀
  have hh : pair μ Z (fun w => |X w|) = pair μ W X := by
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    simp only [Pi.mul_apply,W]
    split
    · rw [abs_of_nonneg ‹_›]
    · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_mul,mul_neg]
  rw [hh,← h₀]
  refine integral_mono (hi.integrable_mul hy) (hz.integrable_mul hy.norm) ?_
  intro w
  simp only [Pi.mul_apply,W]
  split
  · exact mul_le_mul_of_nonneg_left (le_abs_self _) (hp w)
  · rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hp w)

def absPeak (F : ℝ → Ω → ℝ) (a b : ℝ) :=
  upperPeak (fun t w => |F t w|) a b

theorem abs_maximal (hm : Monotone m) (hl : ∀ t, m t ≤ m₀) (hab : a ≤ b)
    (hk : ∀ t ∈ Icc a b, StronglyMeasurable[m t] (F t))
    (hi : ∀ t ∈ Icc a b, MemLp (F t) 2 μ)
    (he : ∀ t ∈ Icc a b, μ[F b-F t | m t] =ᵐ[μ] 0)
    (hc : ∀ w, ContinuousOn (fun t => F t w) (Icc a b)) :
    MemLp (absPeak F a b) 2 μ ∧ second μ (absPeak F a b) ≤ 4*second μ (F b) := by
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have h : Dominates μ m (fun t w => |F t w|) (fun w => |F b w|) a b :=
    ⟨hm,(hi _ hb).norm,fun _ ht => (hk _ ht).norm,fun _ ht => (hi _ ht).norm,
      fun t ht _ => abs_test (hl t) (hk t ht) (hi t ht) (hi _ hb) (he t ht)⟩
  simpa only [absPeak,second,sq_abs] using h.maximal hab (fun w => (hc w).abs)

end RegularCapacity.Step
end
