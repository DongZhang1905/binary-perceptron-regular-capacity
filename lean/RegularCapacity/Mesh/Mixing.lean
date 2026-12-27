import RegularCapacity.Mesh.Tail

/-!
# Mixing column transitions with arbitrary endpoint laws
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
variable {M' N' : Law} {θ : ℝ} {ρ ρ' : Measure Static.Triple} {t' g' : ℕ → ℝ} {L' : ℕ → Law}

def blend (θ x y : ℝ) := (1-θ)*x+θ*y
def blendLaw {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ) (μ ν : Measure Ω) :=
  ENNReal.ofReal (1-θ) • μ + ENNReal.ofReal θ • ν

theorem blend_same (θ x : ℝ) : blend θ x x = x := by unfold blend;ring

theorem blend_mono (hθ : θ ∈ Icc (0:ℝ) 1) (ha : a ≤ b) (hx : x ≤ y) :
    blend θ a x ≤ blend θ b y :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hx hθ.1)

theorem blend_lower (hθ : θ ∈ Icc (0:ℝ) 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ blend θ a b :=
  (blend_same θ c).symm.le.trans (blend_mono hθ ha hb)

theorem blend_prob [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hθ : θ ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (blendLaw θ ρ ρ') := by
  constructor
  rw [blendLaw,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.2 hθ.2) hθ.1,
    sub_add_cancel,ENNReal.ofReal_one]

theorem blend_integral {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {f : Ω → ℝ}
    (hθ : θ ∈ Icc (0:ℝ) 1) (hf : Integrable f μ) (hg : Integrable f ν) :
    (∫ x, f x ∂blendLaw θ μ ν) = blend θ (∫ x, f x ∂μ) (∫ x, f x ∂ν) := by
  rw [blendLaw,integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    (hg.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 hθ.2),ENNReal.toReal_ofReal hθ.1]
  rfl

theorem blend_set {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {f : Ω → ℝ}
    (hθ : θ ∈ Icc (0:ℝ) 1) (hf : Integrable f μ) (hg : Integrable f ν) (S : Set Ω) :
    (∫ x in S, f x ∂blendLaw θ μ ν) =
      blend θ (∫ x in S, f x ∂μ) (∫ x in S, f x ∂ν) := by
  rw [blendLaw,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul]
  exact blend_integral hθ hf.integrableOn hg.integrableOn

theorem mix_plan [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hθ : θ ∈ Icc (0:ℝ) 1) (h : Sampling.Plan M N x ρ)
    (h' : Sampling.Plan M' N' y ρ') :
    Sampling.Plan (M.mix M' hθ) (N.mix N' hθ) (blend θ x y) (blendLaw θ ρ ρ') := by
  have hi := plan_joint h
  have hj := plan_joint h'
  constructor
  · rw [blendLaw,Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,h.fst,h'.fst]
    unfold base Law.mix
    dsimp only
    rw [Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left]
  · rw [blendLaw,Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,h.snd,h'.snd]
    rfl
  · intro S hS
    rw [blend_set hθ hi.last.int hj.last.int,h.row S hS,h'.row S hS]
    exact (blend_set hθ (M.integrable continuous_id) (M'.integrable continuous_id) S).symm
  rw [blend_integral hθ hi.cost hj.cost,h.cov,h'.cov]

theorem Edge.mix (hθ : θ ∈ Icc (0:ℝ) 1) (h : Edge M N x) (h' : Edge M' N' y) :
    Edge (M.mix M' hθ) (N.mix N' hθ) (blend θ x y) := by
  obtain ⟨hx,ρ,hρ,hp⟩ := h
  obtain ⟨hy,ρ',hρ',hp'⟩ := h'
  exact ⟨blend_lower hθ hx hy,_,blend_prob hθ,mix_plan hθ hp hp'⟩

theorem Edge.decrease (h : Edge M N x) (hy : y ∈ Icc (0:ℝ) x) : Edge M N y := by
  obtain ⟨ρ,hρ,hp⟩ := h.2
  exact ⟨hy.1,Sampling.prescribe (plan_joint hp) ⟨hy.1,hy.2.trans_eq hp.cov.symm⟩⟩

end RegularCapacity.Mesh
end

/-!
# The early column region is convex and closed under coordinatewise decreases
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
variable {M' N' : Law} {θ : ℝ} {ρ ρ' : Measure Static.Triple} {t' g' : ℕ → ℝ} {L' : ℕ → Law}
variable {B u : ℕ → ℝ}

theorem Chain.mix (hθ : θ ∈ Icc (0:ℝ) 1) (h : Chain n t g L) (h' : Chain n t' g' L') :
    Chain n (fun i => blend θ (t i) (t' i)) (fun i => blend θ (g i) (g' i))
      (fun i => (L i).mix (L' i) hθ) := by
  refine ⟨⟨h.positive,?_,?_,fun i j hij hj => blend_mono hθ
    (h.ordered _ _ hij hj) (h'.ordered _ _ hij hj)⟩,?_,fun i hi =>
      Edge.mix hθ (h.edge i hi) (h'.edge i hi)⟩
  · rw [h.start,h'.start,blend_same]
  · rw [h.finish,h'.finish,blend_same]
  intro i hi
  rw [← h.moment i hi,← h'.moment i hi]
  exact Law.mix_eval hθ _ _ (continuous_id.pow 2)

theorem Early.mix (hθ : θ ∈ Icc (0:ℝ) 1) (h : Early n t g) (h' : Early n t g') :
    Early n t (fun i => blend θ (g i) (g' i)) := by
  obtain ⟨τ,A,hA,ha⟩ := h
  obtain ⟨σ,B,hB,hb⟩ := h'
  exact ⟨_,_,Chain.mix hθ hA hB,fun i hi => blend_lower hθ (ha i hi) (hb i hi)⟩

theorem Early.down (h : Early n t g) (hg : ∀ i < n, g' i ∈ Icc (0:ℝ) (g i)) :
    Early n t g' := by
  obtain ⟨τ,A,hA,ha⟩ := h
  exact ⟨τ,A,⟨hA.toTimes,hA.moment,fun i hi => (hA.edge i hi).decrease (hg i hi)⟩,ha⟩

theorem Early.range (h : Early n t g) (hi : i < n) : g i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨τ,A,hA,_⟩ := h
  refine ⟨(hA.edge i hi).1,?_⟩
  have he := (hA.energy hi).trans ((sub_le_self _ (hA.range hi.le).1).trans (hA.range hi).2)
  nlinarith only [he,sq_nonneg (g i-1)]

def pad (x : Fin n → ℝ) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

theorem pad_eq (x : Fin n → ℝ) (hi : i < n) : pad x i = x ⟨i,hi⟩ := dite_eq_left hi

def body (n : ℕ) (t : ℕ → ℝ) := {x : Fin n → ℝ | Early n t (pad x)}

theorem mem_body {x : Fin n → ℝ} (hx : x ∈ body n t) (j : Fin n) : x j ∈ Icc (0:ℝ) 1 := by
  simpa only [pad_eq _ j.isLt] using (Early.range hx j.isLt)

theorem down {x y : Fin n → ℝ} (hx : x ∈ body n t)
    (hy : ∀ j, y j ∈ Icc (0:ℝ) (x j)) : y ∈ body n t := by
  refine Early.down hx fun i hi => ?_
  rw [pad_eq _ hi,pad_eq _ hi]
  exact hy _

theorem convex_body (n : ℕ) (t : ℕ → ℝ) : Convex ℝ (body n t) := by
  intro x hx y hy a b ha hb he
  have hθ : b ∈ Icc (0:ℝ) 1 := ⟨hb,by linarith⟩
  have hs : pad (a • x+b • y) = fun i => blend b (pad x i) (pad y i) := by
    ext i
    by_cases h : i < n
    · rw [pad_eq _ h,pad_eq _ h,pad_eq _ h,blend,show 1-b = a by linarith]
      rfl
    simp [pad,h,blend]
  change Early _ _ _
  rw [hs]
  exact Early.mix hθ hx hy

theorem pack (h : Early n t g) : (fun i : Fin n => g i) ∈ body n t := by
  refine h.down fun i hi => ?_
  rw [pad_eq _ hi]
  exact ⟨(h.range hi).1,le_rfl⟩

theorem body_norm (h : Grid B t n) (ha : 0 ≤ a) (hu : ∀ i < n, 0 ≤ u i)
    (hb : ∀ i < n, B i - B (i+1) = a*u i ^ 2) :
    Tail n t B ↔ (fun i : Fin n => √a*u i) ∈ body n t := by
  rw [norm_iff h ha hu hb]
  constructor
  · rintro ⟨g,hg,hw⟩
    exact down (pack hg) fun i => ⟨mul_nonneg (Real.sqrt_nonneg _) (hu _ i.isLt),hw _ i.isLt⟩
  intro he
  refine ⟨_,he,fun i hi => ?_⟩
  rw [pad_eq _ hi]

end RegularCapacity.Mesh
end

/-!
# Compactness without passing to the limit in moving grid times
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

theorem savings_mono (n : ℕ) (g : ℕ → ℝ) : Antitone (savings n g) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [savings_step n g i]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem savings_grid (ht : Times n t) (g : ℕ → ℝ) : Grid (savings n g) t n :=
  ⟨ht.positive,ht.start,ht.finish,ht.ordered,
    fun _ _ hij _ => savings_mono n g hij,savings_end n g⟩

theorem early_budget (ht : Times n t) :
    Early n t g ↔ (∀ i < n, 0 ≤ g i) ∧ Budget n t (savings n g) := by
  rw [← budget_iff ht,early_iff (savings_grid ht g)]
  constructor
  · exact fun h => ⟨fun _ hi => (h.range hi).1,g,h,fun i _ => by
      rw [savings_step n g i,add_sub_cancel_right]⟩
  rintro ⟨hn,f,hf,hg⟩
  refine hf.down fun i hi => ⟨hn i hi,?_⟩
  have hs := hg _ hi
  rw [savings_step n g i,add_sub_cancel_right] at hs
  exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg (hf.range hi).1))

theorem upper_limit {x y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 a)) (hy : Upper y b)
    (h : ∀ k, x k ≤ y k) : a ≤ b := by
  by_contra! h'
  obtain ⟨c,hc,ha⟩ := exists_between h'
  obtain ⟨k,hk,hl⟩ := ((hx.eventually (lt_mem_nhds ha)).and (hy _ hc)).exists
  exact hl.not_ge (hk.le.trans (h k))

theorem budget_limit (ht : Times n t) {B : ℕ → ℕ → ℝ} {u : ℕ → ℝ}
    (hh : ∀ k, Budget n t (B k))
    (hu : ∀ i ≤ n, Tendsto (fun k => B k i) atTop (𝓝 (u i))) : Budget n t u := by
  choose F hF he using hh
  obtain ⟨r,P,hr,hP⟩ := Columns.sequential F hF
  refine ⟨P,hP.full (fun k => hF (r k)),fun i hi => ?_⟩
  exact upper_limit ((hu i hi).comp hr.tendsto_atTop) (hP.weak.remaining _ (ht.range hi).1)
    (fun k => he (r k) i hi)

theorem savings_limit {f : ℕ → ℕ → ℝ} (h : ∀ i < n, Tendsto (fun k => f k i) atTop (𝓝 (g i)))
    (hi : i ≤ n) : Tendsto (fun k => savings n (f k) i) atTop (𝓝 (savings n g i)) := by
  simp only [savings_sum _ hi]
  exact tendsto_finsetSum _ fun j hj => (h j (Finset.mem_Ico.mp hj).2).pow 2

theorem early_limit (ht : Times n t) {f : ℕ → ℕ → ℝ}
    (hf : ∀ k, Early n t (f k)) (h : ∀ i < n, Tendsto (fun k => f k i) atTop (𝓝 (g i))) :
    Early n t g := by
  apply (early_budget ht).mpr
  exact ⟨fun i hi => ge_of_tendsto (h _ hi)
      (Eventually.of_forall fun k => ((hf k).range hi).1),
    budget_limit ht (fun k => ((early_budget ht).mp (hf k)).2) (fun _ hi => savings_limit h hi)⟩

theorem compact_body (ht : Times n t) : IsCompact (body n t) := by
  have hc : IsCompact (univ.pi (fun _ : Fin n => Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset ?_ (fun x hx => mem_univ_pi.mpr (mem_body hx))
  apply IsSeqClosed.isClosed
  intro f x hf h
  refine early_limit (f := fun k => pad (f k)) ht hf (fun i hi => ?_)
  simp only [pad_eq _ hi]
  exact tendsto_pi_nhds.mp h ⟨i,hi⟩

theorem contains_zero (ht : Times n t) (hp : Full P) : (0 : Fin n → ℝ) ∈ body n t := by
  have he : Early n t (weights P t) := ⟨_,_,realize ht hp,fun _ _ => le_rfl⟩
  exact down (pack he) fun i => ⟨le_rfl,Real.sqrt_nonneg _⟩

end RegularCapacity.Mesh
end
