import RegularCapacity.FlowLP.Path
import RegularCapacity.Mesh.Mixing

/-!
# Conditional forecasts on the Gaussian tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [a : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω} {f g : Ω → ℝ} {K : ℝ} {n i j : ℕ}
open Columns Connector Mesh
variable {T U : Input n → ℝ} {l : Fin n} {L R : Law}

theorem past_zero (n : ℕ) : past n 0 = ⊥ := by
  have ht : tape n 0 = fun _ => 0 := by ext s i <;> simp [tape]
  unfold past Bridge.sees
  rw [ht,MeasurableSpace.comap_const]

theorem forecast_zero (T : Input n → ℝ) :
    forecast T 0 = fun _ => ∫ s, T s ∂iid n := by
  rw [forecast,past_zero,condExp_bot]

theorem forecast_end (h : Before n T) (hi : Integrable T (iid n)) : forecast T n = T :=
  condExp_of_stronglyMeasurable (past_le n n) h.known.stronglyMeasurable hi

theorem forecast_sees (T : Input n → ℝ) (i : ℕ) :
    Measurable[past n i] (forecast T i) := stronglyMeasurable_condExp.measurable

theorem forecast_meas (T : Input n → ℝ) (i : ℕ) : Measurable (forecast T i) :=
  (forecast_sees T i).mono (past_le n i) le_rfl

theorem forecast_before (T : Input n → ℝ) (i : ℕ) : Before i (forecast T i) := by
  obtain ⟨f,_,he⟩ := (forecast_sees T i).stronglyMeasurable.exists_eq_measurable_comp
  refine ⟨forecast_meas T i,?_⟩
  have ht : tape n i ∘ tape n i = tape n i := by
    ext s l <;> by_cases h : l.val < i <;> simp [tape,h]
  rw [he,Function.comp_assoc,ht]

theorem forecast_support (h : Integrable T (iid n)) (i : ℕ) {x y : ℝ}
    (hr : ∀ᵐ s ∂iid n, T s ∈ Icc x y) :
    ∀ᵐ s ∂iid n, forecast T i s ∈ Icc x y := by
  have hl := condExp_mono (m := past n i) (integrable_const x) h
    (hr.mono fun _ hs => hs.1)
  have hu := condExp_mono (m := past n i) h (integrable_const y)
    (hr.mono fun _ hs => hs.2)
  rw [condExp_const (past_le n i)] at hl hu
  exact (hl.and hu).mono fun _ hs => hs

theorem forecast_condition (T : Input n → ℝ) (hi : i ≤ j) :
    (iid n)[forecast T j | info (forecast T i)] =ᵐ[iid n] forecast T i := by
  have hle : info (forecast T i) ≤ past n i := (forecast_sees T i).comap_le
  have hm : Measurable[info (forecast T i)] (forecast T i) := Measurable.of_comap_le le_rfl
  have ht := condExp_condExp_of_le (μ := iid n) (f := forecast T j) hle (past_le n i)
  have hu := condExp_congr_ae (m := info (forecast T i)) (forecast_tower (T := T) hi)
  rw [condExp_of_stronglyMeasurable (hle.trans (past_le n i)) hm.stronglyMeasurable
    integrable_condExp] at hu
  exact ht.symm.trans hu

theorem forecast_indep (T : Input n → ℝ) (l : Fin n) :
    IndepFun (forecast T l.val) (shock l) (iid n) :=
  (forecast_before T l.val).independent.comp measurable_id measurable_fst

theorem forecast_joint (hl : MeasurePreserving (forecast T l.val) (iid n) L.μ)
    (hr : MeasurePreserving (forecast T (l.val+1)) (iid n) R.μ) :
    Joint (iid n) (forecast T l.val) (shock l) (forecast T (l.val+1)) L R := by
  refine ⟨⟨hl.measurable.prodMk (shock_law l).measurable,?_⟩,hr,
    forecast_condition _ (Nat.le_succ l.val)⟩
  unfold Connector.pair
  rw [(forecast_indep T l).map_prod_eq_prod_map_map hl.measurable.aemeasurable
    (shock_law l).measurable.aemeasurable,hl.map_eq,(shock_law l).map_eq]
  rfl

end RegularCapacity.FlowLP
end

/-!
# The column chain of the projected terminal signs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [a : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {K : ℝ} {n i j : ℕ}
open Columns Connector Mesh
variable {T U : Input n → ℝ} {l : Fin n} {L R : Law}

theorem joint_edge {X G Y : Ω → ℝ} (h : Joint μ X G Y L R) :
    Edge L R (max (Cov μ G Y) 0) := by
  rcases le_total 0 (Cov μ G Y) with hc|hc
  · rw [max_eq_left hc]
    exact ⟨hc,prescribe h ⟨hc,le_rfl⟩⟩
  rw [max_eq_right hc]
  have ht := adjusted h (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rw [Real.sqrt_zero,zero_mul] at ht
  exact ⟨le_rfl,ht⟩

theorem edge_moment {c : ℝ} (h : Edge L R c) : L.moment ≤ R.moment := by
  obtain ⟨d,hd,Q,hq⟩ := h.step
  have he := hq Test.square
  simp only [Test.square,Law.const] at he
  unfold Law.moment
  linarith only [hd,he]

theorem edge_first {c : ℝ} (h : Edge L R c) : R.eval id = L.eval id := by
  obtain ⟨d,_,Q,hq⟩ := h.step
  have he := hq Test.linear
  simp only [Test.linear,Law.const,mul_zero,sub_eq_zero] at he
  exact he

theorem mean_zero {t g : ℕ → ℝ} {A : ℕ → Law} (h : Mesh.Chain n t g A)
    (hi : i ≤ n) : (A i).eval id = 0 := by
  induction i with
  | zero =>
    have he := (h.moment 0 (Nat.zero_le _)).trans h.start
    rw [Law.eval,Start.dirac he,integral_dirac,id_eq]
  | succ i ih =>
    exact (edge_first (h.edge i hi)).trans (ih (Nat.le_of_succ_le hi))

theorem chain_moments {g : ℕ → ℝ} {A : ℕ → Law} (hn : 0 < n)
    (hz : (A 0).moment = 0) (ht : (A n).moment = 1)
    (h : ∀ i < n, Edge (A i) (A (i+1)) (g i)) :
    Mesh.Chain n (fun i => (A i).moment) g A := by
  refine ⟨⟨hn,hz,ht,?_⟩,fun _ _ => rfl,h⟩
  intro i j hij hj
  induction hij with
  | refl => exact le_rfl
  | step h₁ ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (edge_moment (h _ hj))

omit [IsProbabilityMeasure μ] in
theorem moment_map {X : Ω → ℝ} (h : MeasurePreserving X μ L.μ) :
    (∫ s, X s ^ 2 ∂μ) = L.moment :=
  Polarization.pull h (g := fun x => x^2) (measurable_id.pow_const _).aestronglyMeasurable

def score (T : Input n → ℝ) (l : Fin n) := max (Cov (iid n) (shock l) (forecast T (l.val+1))) 0

def energy (T : Input n → ℝ) (i : ℕ) := ∫ s, forecast T i s ^ 2 ∂iid n

theorem forecast_chain (hn : 0 < n) (h : Before n T) (hi : Integrable T (iid n))
    (hm : (∫ s, T s ∂iid n) = 0) (hs : ∀ᵐ s ∂iid n, |T s| = 1) :
    ∃ A, Mesh.Chain n (energy T) (pad (score T)) A := by
  have hb (i : ℕ) : ∀ᵐ s ∂iid n, forecast T i s ∈ Icc (-1:ℝ) 1 :=
    forecast_support hi i (hs.mono fun _ he => abs_le.mp he.le)
  let A (i : ℕ) : Law := ⟨(iid n).map (forecast T i),
    ⟨by simp [Measure.map_apply (forecast_meas T i)]⟩,
    (ae_map_iff (forecast_meas T i).aemeasurable measurableSet_Icc).mpr (hb i)⟩
  have hl (i : ℕ) : MeasurePreserving (forecast T i) (iid n) (A i).μ := ⟨forecast_meas _ _,rfl⟩
  have he (i : ℕ) : energy T i = (A i).moment := moment_map (hl i)
  refine ⟨A,?_⟩
  rw [funext he]
  refine chain_moments hn ?_ ?_ ?_
  · simp [← he,energy,forecast_zero,hm]
  · rw [← he,energy,forecast_end h hi]
    have ht : (fun s => T s^2) =ᵐ[iid n] fun _ => (1:ℝ) :=
      hs.mono fun s h' => by change T s^2 = 1;rw [← sq_abs,h',one_pow]
    rw [integral_congr_ae ht]
    simp
  intro i hi'
  rw [pad_eq _ hi']
  exact joint_edge (forecast_joint (l := ⟨i,hi'⟩) (hl i) (hl (i+1)))

end RegularCapacity.FlowLP
end

/-!
# Restoring all early variance inequalities with one mixture
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [a : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω} {f g : Ω → ℝ} {K : ℝ} {n i j : ℕ}
open Columns Connector Mesh
variable {T U : Input n → ℝ} {l : Fin n} {L R : Law}

def immediate (i : ℕ) : ℝ := if i = 0 then 0 else 1

theorem immediate_times (hn : 0 < n) : Times n immediate := by
  refine ⟨hn,by simp [immediate],by simp [immediate,hn.ne'],?_⟩
  intro i j hij _
  by_cases hi : i = 0
  · simp [immediate,hi];split <;> norm_num
  simp [immediate,hi,(lt_of_lt_of_le (Nat.pos_of_ne_zero hi) hij).ne']

theorem restore {t u : ℕ → ℝ} (ht : Times n t) {A : ℕ → Law} {g : Fin n → ℝ}
    (h : Mesh.Chain n u (pad g) A) {θ d : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ∀ i ≤ n, t i - d ≤ u i) (hd : ∀ i < n, d ≤ θ*(1-t i)) :
    (fun i => (1-θ)*g i) ∈ body n t := by
  obtain ⟨P,hP,_⟩ := h.through
  obtain ⟨u',A',h',hu'⟩ := contains_zero (immediate_times ht.positive) hP
  have he' : pad (fun i => (1-θ)*g i) = fun j => Mesh.blend θ (pad g j) (pad (0 : Fin n → ℝ) j) := by
    funext j
    by_cases hj : j < n <;> simp [pad,Mesh.blend,hj]
  change Early n t _
  rw [he']
  refine ⟨_,_,Mesh.Chain.mix hθ h h',?_⟩
  intro i hi
  by_cases hi₀ : i = 0
  · subst i
    rw [ht.start,h.start,h'.start,blend_same]
  rcases hi.eq_or_lt with rfl|hi'
  · rw [ht.finish,h.finish,h'.finish,blend_same]
  have ha := hu' i hi
  rw [immediate,ite_eq_right hi₀] at ha
  have hc' := mul_le_mul_of_nonneg_left (he i hi) (sub_nonneg.mpr hθ.2)
  have hb := mul_le_mul_of_nonneg_left ha hθ.1
  unfold Mesh.blend
  by_cases hp : 0 ≤ d
  · linarith only [hc',hb,hd i hi',mul_nonneg hθ.1 hp]
  exact blend_lower hθ (by linarith only [he i hi,hp]) ((ht.range hi).2.trans ha)

theorem restore_close {t u : ℕ → ℝ} (ht : Times n t) {A : ℕ → Law} {g : Fin n → ℝ}
    (h : Mesh.Chain n u (pad g) A) {θ d : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ∀ i ≤ n, t i - d ≤ u i) (hd : ∀ i < n, d ≤ θ*(1-t i)) :
    ∃ y ∈ body n t, ∀ i, |g i - y i| ≤ θ := by
  refine ⟨_,restore ht h hθ he hd,fun i => ?_⟩
  have hg := mem_body (show g ∈ body n u from ⟨u,A,h,fun _ _ => le_rfl⟩) i
  rw [show g i - (1-θ)*g i = θ*g i by ring,abs_of_nonneg (mul_nonneg hθ.1 hg.1)]
  exact mul_le_of_le_one_right hθ.1 hg.2

end RegularCapacity.FlowLP
end
