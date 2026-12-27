import RegularCapacity.Sampling.Rotation
import RegularCapacity.Connector.Duality
import RegularCapacity.Columns.Compactness
import RegularCapacity.Variance.Retiming
import RegularCapacity.Midpoint.Variance

/-!
# Column transitions on a grid, including coincident times
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Mesh

open MeasureTheory Filter Topology Set
open Columns Projection Retiming Flow
open Smoothing (normal)
open scoped Real
variable {n i j : ℕ} {a b c s x y : ℝ} {M N : Law} {t g : ℕ → ℝ} {L : ℕ → Law}
  {P Q R : Columns.Path} {v : ℝ → ℝ}
open Connector
variable {ρ : Measure Static.Triple}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X G Y : Ω → ℝ}

theorem law_eq (h : ∀ f, Continuous f → M.eval f = N.eval f) : M = N := by
  have he : M.μ = N.μ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    exact fun f => h f f.continuous
  cases M
  cases N
  congr

theorem plan_joint [IsProbabilityMeasure ρ] (h : Sampling.Plan M N c ρ) :
    Joint ρ Static.start (fun z => z.1.2) Prod.snd M N := by
  have hi : MeasurePreserving Prod.fst ρ (base M) := ⟨measurable_fst,h.fst⟩
  have hx := (Static.initial M).comp hi
  have hy : MeasurePreserving Prod.snd ρ N.μ := ⟨measurable_snd,h.snd⟩
  refine ⟨hi,hy,?_⟩
  have hg : Measurable[Static.info] Static.start := measurable_iff_comap_le.mpr le_rfl
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.measurable.comap_le (bounded_law hy).int
    (fun _ _ _ => (bounded_law hx).int.integrableOn) ?_ hg.stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨S,hs,rfl⟩ _
  exact (pull_set hx hs measurable_id).symm.trans (h.row S hs).symm

theorem couple (h : Joint μ X G Y M N) : Couple μ X Y M N := by
  refine ⟨h.first,h.last,fun f hf => Polarization.pull h.left hf.aestronglyMeasurable,
    fun f hf => Polarization.pull h.output hf.aestronglyMeasurable,fun f hf => ?_⟩
  simp only [mul_sub]
  rw [integral_sub (h.first.product hf h.last.int) (h.first.product hf h.first.int),sub_eq_zero]
  exact predict (f := id) h.left.measurable h.last h.condition hf.measurable (h.first.test hf)

theorem frozen_eq (h : Joint μ X G Y M N) (he : M.moment = N.moment) :
    Y =ᵐ[μ] X := by
  have ht := predict (f := id) (p := id) h.left.measurable h.last h.condition
    measurable_id h.first.int
  have h₁ := Midpoint.mul_int h.first h.first
  have h₂ := Midpoint.mul_int h.last h.last
  have h₃ := Midpoint.mul_int h.first h.last
  let F := fun ω => X ω*X ω + Y ω*Y ω - 2*(X ω*Y ω)
  have hi : Integrable F μ := (h₁.add h₂).sub (h₃.const_mul 2)
  have hz : (∫ ω, F ω ∂μ) = 0 := by
    change Cov μ X Y = Cov μ X X at ht
    unfold F
    erw [integral_sub (h₁.add h₂) (h₃.const_mul 2),integral_add' h₁ h₂,integral_const_mul]
    change Cov μ X X + Cov μ Y Y - 2*Cov μ X Y = 0
    rw [ht,Midpoint.self h.left,Midpoint.self h.output,he]
    ring
  have hn : ∀ ω, 0 ≤ F ω := by intro ω;unfold F;nlinarith [sq_nonneg (Y ω-X ω)]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with ω hω
  change F ω = 0 at hω
  unfold F at hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (Y ω-X ω)^2 = 0))

omit [IsProbabilityMeasure μ] in
theorem start_cov (h : Joint μ X G Y M N) : Cov μ G X = 0 := by
  unfold Cov
  have hi : AEStronglyMeasurable (fun z : ℝ × ℝ => z.2*z.1) (base M) :=
    (measurable_snd.mul measurable_fst).aestronglyMeasurable
  refine (Polarization.pull h.input hi).trans ?_
  simp only [base,mul_comm]
  have hc := integral_prod_mul (μ := M.μ) (ν := normal) id id
  simpa only [id_eq,Smoothing.zero,mul_zero] using hc

theorem idle (M : Law) : Joint (base M) Prod.fst Prod.snd Prod.fst M M := by
  refine ⟨MeasurePreserving.id _,Static.initial M,?_⟩
  have hg : Measurable[info (Prod.fst : ℝ × ℝ → ℝ)] Prod.fst :=
    measurable_iff_comap_le.mpr le_rfl
  exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable
    (Static.initial M).measurable.comap_le hg.stronglyMeasurable (bounded_law (Static.initial M)).int)

def Edge (M N : Law) (c : ℝ) :=
  0 ≤ c ∧ ∃ ρ : Measure Static.Triple, IsProbabilityMeasure ρ ∧ Sampling.Plan M N c ρ

theorem Edge.step (h : Edge M N c) : Step M N := by
  obtain ⟨ρ,hρ,hp⟩ := h.2
  exact (couple (plan_joint hp)).step

theorem Edge.frozen (h : Edge M N c) (he : M.moment = N.moment) : M = N ∧ c = 0 := by
  obtain ⟨ρ,hρ,hp⟩ := h.2
  have hu := plan_joint hp
  have hy := frozen_eq hu he
  refine ⟨law_eq (fun f hf => ?_),hp.cov.symm.trans ?_⟩
  · rw [Law.eval,Law.eval,← Polarization.pull hu.left hf.aestronglyMeasurable,
      ← Polarization.pull hu.output hf.aestronglyMeasurable]
    exact integral_congr_ae (hy.symm.mono fun _ h => congrArg f h)
  exact (integral_congr_ae (hy.mono fun _ h => congrArg (_ * ·) h)).trans (start_cov hu)

theorem edge_of_path (h : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : c ∈ Icc (0:ℝ) (mass P a b)) : Edge (P.state a) (P.state b) c := by
  refine ⟨hc.1,?_⟩
  rcases hab.eq_or_lt with rfl|hlt
  · have hz : mass P a a = 0 := by simp [mass,spent]
    exact Sampling.prescribe (idle _) ⟨hc.1,hc.2.trans_eq (hz.trans (start_cov (idle _)).symm)⟩
  obtain ⟨ρ,hρ,hj,hk⟩ := exists_joint h ha hlt hb
  exact Sampling.prescribe hj ⟨hc.1,hc.2.trans hk⟩

end RegularCapacity.Mesh
end

/-!
# Interpolation of a finite list of marginals by a path at unit variance speed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Mesh

open MeasureTheory Filter Topology Set
open Columns Projection Retiming Flow
open Smoothing (normal)
open scoped Real
variable {n i j : ℕ} {a b c s x y : ℝ} {M N : Law} {t g : ℕ → ℝ} {L : ℕ → Law}
  {P Q R : Columns.Path} {v : ℝ → ℝ}

open Connector

def ratio (a b s : ℝ) := Flow.stop 1 ((s-a)/(b-a))

theorem ratio_mem (a b s : ℝ) : ratio a b s ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ratio_eq (hab : a < b) (hs : s ∈ Icc a b) : ratio a b s = (s-a)/(b-a) :=
  Flow.stop_eq ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub hs.2 le_rfl)⟩

def affine (M N R : Law) (a b : ℝ) : Columns.Path where
  state t := M.mix N (ratio_mem a b t)
  rate _ := R
  continuous p hp := by
    simp only [Law.mix_eval _ _ _ hp]
    have h : Continuous (ratio a b) := (Flow.stop_cont 1).comp (by fun_prop : Continuous
      (fun t => (t-a)/(b-a)))
    exact ((continuous_const.sub h).mul continuous_const).add (h.mul continuous_const)
  measurable _ _ := measurable_const

theorem affine_start (M N R : Law) (a b : ℝ) : (affine M N R a b).state a = M := by
  apply law_eq
  intro p hp
  simp [affine,Law.mix_eval _ _ _ hp,ratio,Flow.stop]

theorem affine_end (M N R : Law) (hab : a < b) : (affine M N R a b).state b = N := by
  apply law_eq
  intro p hp
  simp [affine,Law.mix_eval _ _ _ hp,ratio_eq hab (right_mem_Icc.mpr hab.le),
    div_self (sub_pos.mpr hab).ne']

theorem Edge.linear (h : Edge M N c) (ha : M.moment = a) (hb : N.moment = b) (hab : a ≤ b) :
    ∃ P : Columns.Path, Evolves P 1 a b ∧ P.state a = M ∧ P.state b = N := by
  rcases hab.eq_or_lt with rfl|hlt
  · have he := (h.frozen (ha.trans hb.symm)).1
    refine ⟨affine M N M a a,?_,affine_start _ _ _ _ _,(affine_start _ _ _ _ _).trans he⟩
    intro T x hx
    simp [le_antisymm hx.2 hx.1]
  obtain ⟨d,_,R,hr⟩ := h.step
  have hd := hr Test.square
  simp only [Test.square,Law.const] at hd
  unfold Law.moment at ha hb
  have he : d = b-a := by linarith
  subst d
  refine ⟨affine M N R a b,?_,affine_start _ _ _ _ _,affine_end _ _ _ hlt⟩
  intro T x hx
  rw [affine_start]
  change (M.mix N (ratio_mem a b x)).eval _ - _ = 1/2*∫ _ in Ioc a x, R.eval T.dd
  rw [Law.mix_eval _ _ _ T.cont,ratio_eq hlt hx,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hx.1),smul_eq_mul]
  have hT := hr T
  field_simp
  linear_combination 2*(x-a)*hT

end RegularCapacity.Mesh
end

/-!
# A grid of weakly ordered times with prescribed state laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Mesh

open MeasureTheory Filter Topology Set
open Columns Projection Retiming Flow
open Smoothing (normal)
open scoped Real
variable {n i j : ℕ} {a b c s x y : ℝ} {M N : Law} {t g : ℕ → ℝ} {L : ℕ → Law}
  {P Q R : Columns.Path} {v : ℝ → ℝ}

structure Times (n : ℕ) (t : ℕ → ℝ) : Prop where
  positive : 0 < n
  start : t 0 = 0
  finish : t n = 1
  ordered : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j

theorem Times.range (ht : Times n t) (hi : i ≤ n) : t i ∈ Icc (0:ℝ) 1 :=
  ⟨ht.start.ge.trans (ht.ordered 0 i (Nat.zero_le _) hi),
    (ht.ordered i n hi le_rfl).trans_eq ht.finish⟩

structure Chain (n : ℕ) (t g : ℕ → ℝ) (L : ℕ → Law) : Prop extends Times n t where
  moment : ∀ i ≤ n, (L i).moment = t i
  edge : ∀ i < n, Edge (L i) (L (i+1)) (g i)

def Through (n : ℕ) (t : ℕ → ℝ) (L : ℕ → Law) (P : Columns.Path) : Prop :=
  Full P ∧ ∀ i ≤ n, P.state (t i) = L i

theorem Chain.build (h : Chain n t g L) (hi : i ≤ n) :
    ∃ P : Columns.Path, Evolves P 1 0 (t i) ∧ ∀ j ≤ i, P.state (t j) = L j := by
  induction i with
  | zero =>
    refine ⟨affine (L 0) (L 0) (L 0) (t 0) (t 0),?_,?_⟩
    · rw [h.start]
      intro T x hx
      simp [le_antisymm hx.2 hx.1]
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact affine_start _ _ _ _ _
  | succ i ih =>
    obtain ⟨P,hP,hp⟩ := ih (Nat.le_of_succ_le hi)
    have hab := h.ordered _ _ (Nat.le_succ i) hi
    obtain ⟨Q,hQ,hl,hr⟩ := (h.edge i hi).linear (h.moment i (Nat.le_of_succ_le hi))
      (h.moment _ hi) hab
    have hm : Meets P Q (t i) := fun f _ => by rw [hp _ le_rfl,hl]
    refine ⟨Columns.join hm,hm.evolves ⟨(h.range (Nat.le_of_succ_le hi)).1,hab⟩ hP hQ,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|hlt
    · simp only [Columns.join,ite_eq_left hab,hr]
    have ht := h.ordered j i (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hi)
    exact (law_eq (fun f hf => hm.before ht hf)).trans (hp _ (Nat.le_of_lt_succ hlt))

theorem Chain.through (h : Chain n t g L) : ∃ P, Through n t L P := by
  obtain ⟨P,hP,hp⟩ := h.build le_rfl
  rw [h.finish] at hP
  refine ⟨P,full_iff.mpr ⟨hP,?_⟩,hp⟩
  have he := hp 0 (Nat.zero_le _)
  rw [h.start] at he
  rw [← Law.zero_iff,he,h.moment 0 (Nat.zero_le _),h.start]

theorem limit (ht : Times n t) {F : ℕ → Columns.Path}
    (h : Converges F P) (hF : ∀ k, Through n t L (F k)) : Through n t L P := by
  refine ⟨h.full fun k => (hF k).1,fun i hi => law_eq fun f hf => ?_⟩
  apply tendsto_nhds_unique (h.state _ (ht.range hi) f hf)
  exact tendsto_const_nhds.congr (fun k => by rw [(hF k).2 _ hi])

theorem extremum (ht : Times n t) (hne : ∃ P, Through n t L P) :
    ∃ P, Through n t L P ∧ ∀ Q, Through n t L Q → capacityAt Q.h 0 ≤ capacityAt P.h 0 := by
  let S := {x : ℝ | ∃ Q, Through n t L Q ∧ capacityAt Q.h 0 = x}
  have hs : S.Nonempty := ⟨_,_,hne.choose_spec,rfl⟩
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨Q,_,rfl⟩
    simpa using Remaining.capacity_bound Q (left_mem_Icc.mpr zero_le_one)
  obtain ⟨u,_,hu,hs'⟩ := exists_seq_tendsto_sSup hs hb
  choose F hF he using hs'
  obtain ⟨r,P,hr,hP⟩ := Columns.sequential F fun k => (hF k).1
  have hh := limit ht hP (fun k => hF (r k))
  refine ⟨P,hh,fun Q hQ => (le_csSup hb ⟨Q,hQ,rfl⟩).trans ?_⟩
  by_contra! hlt
  obtain ⟨d,h₁,h₂⟩ := exists_between hlt
  obtain ⟨k,hk,hl⟩ := ((hP.weak.remaining _ le_rfl d h₁).and
    ((hu.comp hr.tendsto_atTop).eventually (lt_mem_nhds h₂))).exists
  change capacityAt (F (r k)).h 0 < d at hk
  rw [he] at hk
  exact hk.not_ge hl.le

end RegularCapacity.Mesh
end
