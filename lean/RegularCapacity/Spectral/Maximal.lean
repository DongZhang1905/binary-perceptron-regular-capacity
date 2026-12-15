import RegularCapacity.Spectral.Conditioning
import Mathlib.Probability.IdentDistrib

/-!
# A maximal bound for matrix processes with symmetric increments

Reflect the last increment after the first threshold crossing on a
finite set of times. Pass to continuous time by a countable dense
sequence. This avoids a separate covering argument on the two spheres.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a b K : ℝ} {Y : ℝ → Ω → Matrix ι κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem midpoint_bound {X Z : Matrix ι κ ℝ} (hl : Bound (X+Z) K) (hr : Bound (X-Z) K) :
    Bound X K := by
  intro v
  have he (x y : ι → ℝ) : energy (x+y)+energy (x-y) = 2*energy x + 2*energy y := by
    simp only [energy,Pi.add_apply,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₁ := hl v
  have h₂ := hr v
  rw [add_mulVec] at h₁
  rw [sub_mulVec] at h₂
  linarith only [h₁,h₂,he (X *ᵥ v) (Z *ᵥ v),energy_nonneg (Z *ᵥ v)]

/-- The last increment is independent of every finite history and
is symmetric about zero. -/
structure SymmetricIncrements (μ : Measure Ω) (Y : ℝ → Ω → Matrix ι κ ℝ)
    (a b : ℝ) : Prop where
  meas : ∀ t ∈ Set.Icc a b, Measurable (Y t)
  symmetric : ∀ t ∈ Set.Icc a b,
    IdentDistrib (fun ω => Y b ω-Y t ω) (fun ω => -(Y b ω-Y t ω)) μ μ
  indep : ∀ t ∈ Set.Icc a b, ∀ s : Finset ℝ, (∀ u ∈ s, u ∈ Set.Icc a t) →
    IndepFun (fun ω (u : s) => Y u ω) (fun ω => Y b ω-Y t ω) μ

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem flip_map {α : Type*} [MeasurableSpace α] {X : Ω → α} {Z : Ω → Matrix ι κ ℝ}
    (hx : Measurable X) (hi : IndepFun X Z μ)
    (hs : IdentDistrib Z (fun ω => -Z ω) μ μ) :
    μ.map (fun ω => (X ω,Z ω)) = μ.map (fun ω => (X ω,-Z ω)) := by
  have hneg : Measurable (fun M : Matrix ι κ ℝ => -M) := continuous_id.neg.measurable
  have hi' : IndepFun X (fun ω => -Z ω) μ := hi.comp measurable_id hneg
  rw [hi.map_prod_eq_prod_map_map hx.aemeasurable hs.aemeasurable_fst,
    hi'.map_prod_eq_prod_map_map hx.aemeasurable hs.aemeasurable_snd,hs.map_eq]

omit [DecidableEq ι] [DecidableEq κ] in
theorem reflected_mass {α : Type*} [MeasurableSpace α] {X : Ω → α} {Z : Ω → Matrix ι κ ℝ}
    (hx : Measurable X) (hi : IndepFun X Z μ)
    (hs : IdentDistrib Z (fun ω => -Z ω) μ μ)
    {S : Set α} (hS : MeasurableSet S) (V : α → Matrix ι κ ℝ) (hv : Measurable V)
    (hbad : ∀ x ∈ S, ¬ Bound (V x) K) :
    μ.real (X ⁻¹' S) ≤ 2*μ.real ((X ⁻¹' S) ∩ {ω | ¬ Bound (V (X ω)+Z ω) K}) := by
  let F := {p : α × Matrix ι κ ℝ | p.1 ∈ S ∧ ¬ Bound (V p.1+p.2) K}
  have hf : MeasurableSet F := by
    let _ : SecondCountableTopology (Matrix ι κ ℝ) :=
      inferInstanceAs (SecondCountableTopology (ι → κ → ℝ))
    have hadd : Measurable (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ => p.1+p.2) :=
      (continuous_fst.add continuous_snd).measurable
    have hm := hadd.comp ((hv.comp measurable_fst).prodMk measurable_snd)
    exact (hS.preimage measurable_fst).inter (((bound_closed K).measurableSet.preimage hm).compl)
  let p := fun ω => (X ω,Z ω)
  let q := fun ω => (X ω,-Z ω)
  have he : μ.real (p ⁻¹' F) = μ.real (q ⁻¹' F) := by
    have hq : IdentDistrib p q μ μ := ⟨hx.aemeasurable.prodMk hs.aemeasurable_fst,
      hx.aemeasurable.prodMk hs.aemeasurable_snd,flip_map hx hi hs⟩
    exact congrArg ENNReal.toReal (hq.measure_mem_eq hf)
  have hsub : X ⁻¹' S ⊆ p ⁻¹' F ∪ q ⁻¹' F := by
    intro ω hw
    by_cases hb : Bound (V (X ω)+Z ω) K
    · right
      exact ⟨hw,fun h => hbad _ hw (midpoint_bound hb (by rwa [sub_eq_add_neg]))⟩
    · exact Or.inl ⟨hw,hb⟩
  have hu := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [← he,← two_mul] at hu
  exact hu


def firstExit (Y : ℝ → Ω → Matrix ι κ ℝ) (K : ℝ) (s : Finset ℝ) (t : ℝ) :=
  {ω | ¬ Bound (Y t ω) K ∧ ∀ u ∈ s, u < t → Bound (Y u ω) K}

omit [DecidableEq ι] [DecidableEq κ] in
theorem SymmetricIncrements.first (h : SymmetricIncrements μ Y a b)
    {s : Finset ℝ} (hs : ∀ t ∈ s, t ∈ Set.Icc a b) {t : ℝ} (ht : t ∈ s) (K : ℝ) :
    MeasurableSet (firstExit Y K s t) ∧
    μ.real (firstExit Y K s t) ≤ 2*μ.real (firstExit Y K s t ∩ {ω | ¬ Bound (Y b ω) K}) := by
  let u := s.filter (· ≤ t)
  let j : u := ⟨t,Finset.mem_filter.mpr ⟨ht,le_rfl⟩⟩
  let X := fun ω (i : u) => Y i ω
  let S := {x : u → Matrix ι κ ℝ | ¬ Bound (x j) K ∧ ∀ i : u, i.val < t → Bound (x i) K}
  have hu : ∀ r ∈ u, r ∈ Set.Icc a t := by
    intro r hr
    obtain ⟨hs',ht'⟩ := Finset.mem_filter.mp hr
    exact ⟨(hs _ hs').1,ht'⟩
  have hx : Measurable X := Measurable.of_eval fun i =>
    h.meas _ (hs _ (Finset.mem_filter.mp i.property).1)
  have hS : MeasurableSet S := by
    change MeasurableSet ({x : u → Matrix ι κ ℝ | Bound (x j) K}ᶜ ∩
      {x : u → Matrix ι κ ℝ | ∀ i : u, i.val < t → Bound (x i) K})
    apply MeasurableSet.inter
    · exact ((bound_closed K).measurableSet.preimage (measurable_pi_apply j)).compl
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      (bound_closed K).measurableSet.preimage (measurable_pi_apply i)
  have he : firstExit Y K s t = X ⁻¹' S := by
    ext ω
    refine and_congr Iff.rfl ⟨fun ha i hi => ha i.val (Finset.mem_filter.mp i.property).1 hi,
      fun ha i hi hu' => ha ⟨i,Finset.mem_filter.mpr ⟨hi,hu'.le⟩⟩ hu'⟩
  rw [he]
  have hf := reflected_mass hx (h.indep t (hs t ht) u hu) (h.symmetric t (hs t ht)) hS
    (fun x => x j) (measurable_pi_apply j) (K := K) (fun _ he' => he'.1)
  have he' : ∀ ω, X ω j + (Y b ω - Y t ω) = Y b ω :=
    fun ω => add_sub_cancel _ _
  simp only [he'] at hf
  exact ⟨hS.preimage hx,hf⟩


omit [DecidableEq ι] [DecidableEq κ] in
theorem SymmetricIncrements.max_finset (h : SymmetricIncrements μ Y a b)
    (hab : a ≤ b) {s : Finset ℝ} (hs : ∀ t ∈ s, t ∈ Set.Icc a b) (K : ℝ) :
    risk μ (fun ω => ∀ t ∈ s, Bound (Y t ω) K) ≤ 2*risk μ (fun ω => Bound (Y b ω) K) := by
  classical
  let F := {ω | ¬ Bound (Y b ω) K}
  let E := fun t => firstExit Y K s t ∩ F
  have hf : MeasurableSet F :=
    ((bound_closed K).measurableSet.preimage (h.meas b ⟨hab,le_rfl⟩)).compl
  have hdis : (s : Set ℝ).PairwiseDisjoint E := by
    intro t ht u hu hne
    rw [Function.onFun,Set.disjoint_left]
    rintro ω ⟨⟨ht₁,ht₂⟩,_⟩ ⟨⟨hu₁,hu₂⟩,_⟩
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact ht₁ (hu₂ t ht hlt)
    · exact hu₁ (ht₂ u hu hgt)
  have hsub : {ω | ¬ ∀ t ∈ s, Bound (Y t ω) K} ⊆ ⋃ t ∈ s, firstExit Y K s t := by
    intro ω hω
    change ¬ ∀ t ∈ s, Bound (Y t ω) K at hω
    push Not at hω
    let u := s.filter (fun t => ¬ Bound (Y t ω) K)
    have hu : u.Nonempty := by
      obtain ⟨t,ht,hb⟩ := hω
      exact ⟨t,Finset.mem_filter.mpr ⟨ht,hb⟩⟩
    obtain ⟨t,ht,hmin⟩ := u.exists_min_image id hu
    obtain ⟨ht',hb⟩ := Finset.mem_filter.mp ht
    refine Set.mem_iUnion₂.mpr ⟨t,ht',hb,?_⟩
    intro r hr hrt
    by_contra he
    exact hrt.not_ge (hmin r (Finset.mem_filter.mpr ⟨hr,he⟩))
  apply (measureReal_mono hsub (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ t ∈ s, 2*μ.real (E t) :=
      Finset.sum_le_sum fun t ht => (h.first hs ht K).2
    _ = 2*μ.real (⋃ t ∈ s, E t) := by
      rw [← Finset.mul_sum,measureReal_biUnion_finset hdis (fun t ht => (h.first hs ht K).1.inter hf) (fun _ _ => measure_ne_top μ _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (by
      intro ω hω
      obtain ⟨t,_,ht⟩ := Set.mem_iUnion₂.mp hω
      exact ht.2)) (by norm_num)


omit [DecidableEq ι] [DecidableEq κ] in
theorem SymmetricIncrements.max_interval (h : SymmetricIncrements μ Y a b)
    (hab : a ≤ b) (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Y t ω) (Set.Icc a b)) (K : ℝ) :
    risk μ (fun ω => ∀ t ∈ Set.Icc a b, Bound (Y t ω) K) ≤
      2*risk μ (fun ω => Bound (Y b ω) K) := by
  let I := Set.Icc a b
  let _ : Nonempty I := ⟨a,le_rfl,hab⟩
  obtain ⟨u,hu⟩ := exists_dense_seq I
  let s := fun m : ℕ => (Finset.range m).image (fun i => (u i).val)
  let E := fun m => {ω | ¬ ∀ t ∈ s m, Bound (Y t ω) K}
  have hsub : {ω | ¬ ∀ t ∈ Set.Icc a b, Bound (Y t ω) K} ≤ᵐ[μ] ⋃ m, E m := by
    filter_upwards [hc] with ω hω
    intro hw
    by_contra hn
    apply hw
    intro t ht
    let f := fun r : I => Y r.val ω
    have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp hω
    apply hu.induction_on (p := fun r => Bound (f r) K) ⟨t,ht⟩
      ((bound_closed K).preimage hf)
    intro i
    have he : ω ∉ E (i+1) := fun he => hn (Set.mem_iUnion.mpr ⟨i+1,he⟩)
    have hm : ∀ t ∈ s (i+1), Bound (Y t ω) K := not_not.mp he
    exact hm (u i).val (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩)
  have hmono : Monotone E := by
    intro i j hij ω hi hj
    exact hi fun t ht => hj t (Finset.image_subset_image (Finset.range_mono hij) ht)
  have hlim : Tendsto (fun i => μ.real (E i)) atTop (nhds (μ.real (⋃ i, E i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hmono)
  apply le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub))
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro m
  apply h.max_finset hab
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact (u i).property

end RegularCapacity.Spectral
end
