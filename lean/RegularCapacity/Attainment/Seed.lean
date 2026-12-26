import RegularCapacity.RowTail.Subset
import RegularCapacity.Action.Exclusion
import RegularCapacity.SingleSplit.Maximum

/-!
# Encoding the regular approximant as a raw-input trial
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Attainment

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Readout RowTail
open scoped Real
variable {p q k : ℕ} {a b ε L : ℝ} {F : Extension.Inputs k}

def transform (F : Extension.Inputs k) (e : Tape k p q) (A : Extension.Mat p q) : Vec q :=
  F p q (e,(√(q:ℝ)) • A)

theorem transform_lip (h : Extension.Regular L F) (e : Tape k p q) :
    LipschitzOutput q L (transform F e) := by
  intro A B
  have ht := h.frozen e ((√(q:ℝ)) • A) ((√(q:ℝ)) • B)
  apply ht.trans_eq
  change L*normF ((√(q:ℝ)) • A - (√(q:ℝ)) • B) = _
  rw [← smul_sub,normF_smul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]

theorem transform_scaled (hq : 0 < q) (F : Extension.Inputs k) (e : Tape k p q)
    (X : Rect p q) : transform F e (scaled q X) = F p q (e,X) := by
  rw [transform,scaled,smul_inv_smul₀ (by positivity : √(q:ℝ) ≠ 0)];rfl

theorem scaled_cont (p q : ℕ) :
    Continuous (fun X : Rect p q => scaled q X) :=
  (show Continuous (fun X : Rect p q => of X) from continuous_id).const_smul (√(q:ℝ))⁻¹

theorem scaled_entries (p : ℕ) (hq : 0 < q) :
    Gaussian.Entries (matrixLaw p q) (fun X => scaled q X) q := by
  have h := entries (MeasurePreserving.id (matrixLaw p q))
  refine ⟨⟨(scaled_cont p q).measurable,?_⟩,?_⟩
  · exact h.indep.comp (fun _ r => (√(q:ℝ))⁻¹*r) (fun _ => measurable_const.mul measurable_id)
  intro i j
  simp only [scaled,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,mul_inv_cancel_left₀
    (by positivity : √(q:ℝ) ≠ 0)]
  exact h.law (i,j)

def base (h : Extension.Regular L F) (hp : 0 < p) (hq : 0 < q) : Experiment.{0} where
  rows := p
  cols := q
  rows_pos := hp
  cols_pos := hq
  Ω := Rect p q
  μ := matrixLaw p q
  D := scaled q
  F := transform F 0
  L := L
  nonneg := h.nonneg
  lip := transform_lip h _

def trial (h : Extension.Regular L F) (hp : 0 < p) (hq : 0 < q) : Trial.{0,0} where
  e := base h hp hq
  Ξ := Tape k p q
  ν := tapes k p q
  G := fun e => transform F e
  lip := transform_lip h
  design := fun i j => ((scaled_cont _ _).matrix_elem i j).measurable
  output := by
    intro j
    change Measurable (fun z : Raw k p q => transform F z.1 (scaled q z.2) j)
    simp only [transform_scaled hq]
    exact ((continuous_apply j).comp (h.continuous _ _)).measurable

end RegularCapacity.Attainment
end

/-!
# A positive shape sequence and its limiting success probability
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Attainment

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Readout RowTail
open scoped Real
variable {p q k : ℕ} {a b ε L : ℝ} {F : Extension.Inputs k}

def dims (a : ℝ) (n : ℕ) := (⌊a*((n:ℝ)+1)⌋₊ + 1,n+1)

theorem shapes (ha : 0 ≤ a) : Tendsto (dims a) atTop (regime a) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_add_atTop_nat 1),tendsto_comap_iff.mpr ?_⟩
  have ht : Tendsto (fun n : ℕ => a + 1/((n:ℝ)+1)) atTop (𝓝 a) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := a) (f := (atTop : Filter ℕ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n
    simp only [Function.comp_apply,Empirical.ratio,dims,Nat.cast_add,Nat.cast_one]
    exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _).le
  intro n
  simp only [Function.comp_apply,Empirical.ratio,dims,Nat.cast_add,Nat.cast_one]
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem chance_lower (h : Extension.Regular L F) (hp : 0 < p) (hq : 0 < q)
    {P : Raw k p q → Prop}
    (hs : ∀ z, P z → ∃ y, (∀ j, |y j| = 1) ∧ gap (F p q z) y ≤ ε*√(q:ℝ) ∧
      ∀ i, 0 ≤ (scaled q z.2 *ᵥ y) i) :
    1 - risk (experiment k p q) P ≤ (trial h hp hq).chance ε 0 := by
  let Y := {z : Raw k p q | Obstruction.near p q ε 0 (scaled q z.2)
    (transform F z.1 (scaled q z.2))}
  have he : Y ∪ {z | ¬ P z} = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : P z
    · apply Or.inl
      change Obstruction.near _ _ _ _ _ _
      rw [transform_scaled hq,near_iff (by positivity)]
      exact hs z hz
    exact Or.inr hz
  have hh := measureReal_union_le (μ := experiment k p q) Y {z | ¬ P z}
  rw [he,probReal_univ] at hh
  exact sub_le_iff_le_add.mpr hh

def experimentSeq (a : ℝ) (h : Extension.Regular L F) (n : ℕ) : Trial.{0,0} :=
  trial (p := (dims a n).1) (q := (dims a n).2) h (Nat.succ_pos _) (Nat.succ_pos _)

theorem aspect_limit (ha : 0 ≤ a) (h : Extension.Regular L F) :
    Tendsto (fun n => (experimentSeq a h n).e.aspect) atTop (𝓝 a) :=
  (aspect a).comp (shapes ha)

end RegularCapacity.Attainment
end

/-!
# The same supremum with explicit sign programs or unrestricted nearby signs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Attainment

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Readout RowTail
open scoped Real
variable {p q k : ℕ} {a b ε L : ℝ} {F : Extension.Inputs k}

def nearby (ε : ℝ) (F : Extension.Inputs k) (z : Raw k p q) : Prop :=
  ∃ y, (∀ j, |y j| = 1) ∧ gap (F p q z) y ≤ ε*√(q:ℝ) ∧ ∀ i, 0 ≤ (scaled q z.2 *ᵥ y) i

def Nearby (a : ℝ) : Prop :=
  0 < a ∧ ∀ ε > 0, ∃ k L, ∃ F : Extension.Inputs k,
    Extension.Regular L F ∧ ∀ᶠ w in typical k a, nearby ε F w.2

def Programs (a : ℝ) : Prop :=
  0 < a ∧ ∃ b > 0, ∀ ε > 0, ∃ k, ∃ s : Solver k, ∃ L, ∃ F : Extension.Inputs k,
    Extension.Regular L F ∧ ∀ᶠ w in typical k a, Succeeds b ε s F w.2

theorem Programs.nearby (h : Programs a) : Nearby a := by
  obtain ⟨ha,b,hb,hs⟩ := h
  refine ⟨ha,fun ε he => ?_⟩
  obtain ⟨k,s,L,F,hF,hP⟩ := hs ε he
  refine ⟨k,L,F,hF,?_⟩
  filter_upwards [hP] with w hw
  exact ⟨_,s.signs w.2,hw.2.le,fun i => hb.le.trans (hw.1 i)⟩

theorem Nearby.witness (h : Nearby a) : Witnessed.{0,0} Gaussian.design a := by
  intro ε he
  obtain ⟨k,L,F,hF,hP⟩ := h.2 ε he
  refine ⟨L,experimentSeq a hF,fun n _ => scaled_entries (dims a n).1
    (q := (dims a n).2) (Nat.succ_pos _),fun _ => le_rfl,?_,aspect_limit h.1.le hF,?_⟩
  · exact tendsto_natCast_atTop_atTop.comp (n_top a |>.comp (shapes h.1.le))
  have ht := (high_iff.mp hP).comp (shapes h.1.le)
  have hn := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hn tendsto_const_nhds ?_
    (fun _ => measureReal_le_one)
  intro n
  exact chance_lower (P := nearby ε F) hF (p := (dims a n).1) (q := (dims a n).2)
    (Nat.succ_pos _) (Nat.succ_pos _) (fun _ hp => hp)

theorem achieves (ha : 0 < a) (h : a < Canonical.value) : Programs a := by
  obtain ⟨r,hr,hp⟩ := gaussian_signs ha h
  exact ⟨ha,1/r,by positivity,hp⟩

theorem squeeze (S : Set ℝ) (hl : ∀ a, Programs a → a ∈ S)
    (hu : ∀ a ∈ S, Witnessed.{0,0} Gaussian.design a) :
    sSup S = Canonical.value := by
  have hb : BddAbove S := ⟨Canonical.value,fun a h => Action.necessary (hu a h)⟩
  apply le_antisymm (Action.upper S hu)
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h Canonical.maximum.1.1)
  have he := hl x (achieves ((le_max_right _ _).trans_lt hx) hx')
  exact (not_lt.mpr (le_csSup hb he)) ((le_max_left _ _).trans_lt hx)

theorem program_capacity : sSup {a | Programs a} = Canonical.value :=
  squeeze _ (fun _ ha => ha) (fun _ ha => (Programs.nearby ha).witness)

theorem nearby_capacity : sSup {a | Nearby a} = Canonical.value :=
  squeeze _ (fun _ ha => ha.nearby) (fun _ ha => Nearby.witness ha)

theorem witness_capacity : sSup {a | Witnessed.{0,0} Gaussian.design a} = Canonical.value :=
  squeeze _ (fun _ ha => ha.nearby.witness) (fun _ ha => ha)

end RegularCapacity.Attainment
end

/-!
# Identifying the program supremum with both Brownian maxima
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Attainment

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Readout RowTail
open scoped Real
variable {p q k : ℕ} {a b ε L : ℝ} {F : Extension.Inputs k}

def value := sSup {a | Programs a}

theorem maximum :
    IsGreatest (Remaining.loads Canonical.past Canonical.Z) value ∧
    IsGreatest (SingleSplit.loads Canonical.law) value := by
  rw [value,program_capacity]
  exact ⟨Canonical.maximum,SingleSplit.maximum Canonical.observations⟩

theorem below (ha : 0 < a) (h : a < value) :
    ∃ r : ℕ, 0 < r ∧ ∀ ε > 0, ∃ k : ℕ, ∃ s : Solver k, ∃ L : ℝ, ∃ F : Extension.Inputs k,
      Extension.Regular L F ∧ ∀ᶠ w in typical k a, Succeeds (1/r) ε s F w.2 := by
  rw [value,program_capacity] at h
  exact gaussian_signs ha h

universe u v

theorem above (h : value < a) :
    ∃ b > 0, ∀ L : ℝ, ∃ d > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, Gaussian.design T.e →
      N ≤ T.e.n → |T.e.aspect-a| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  rw [value,program_capacity] at h
  exact Action.exponential h

end RegularCapacity.Attainment
end
