import RegularCapacity.Response.Shape

/-!
# Shared Brownian increments preserve pathwise slope bounds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Response

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}

open Bridge

abbrev Head (s : NNReal) := Iic s → ℝ

def restrictPath (s : NNReal) (x : Paths) : Head s := fun i => x i

def splice (s : NNReal) (u : Head s × Paths) (i : NNReal) : ℝ :=
  if h : i ≤ s then u.1 ⟨i,h⟩ else u.1 ⟨s,mem_Iic.mpr le_rfl⟩ + u.2 (i-s)

theorem splice_meas (s : NNReal) : Measurable (splice s) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ≤ s
  · simp only [splice,h]
    exact (measurable_pi_apply _).comp measurable_fst
  simp only [splice,h]
  exact ((measurable_pi_apply _).comp measurable_fst).add
    ((measurable_pi_apply _).comp measurable_snd)

theorem splice_diff (s : NNReal) (x y z : Paths) (i : NNReal) :
    splice s (restrictPath s y,z) i - splice s (restrictPath s x,z) i =
    y (min i s) - x (min i s) := by
  by_cases h : i ≤ s
  · simp [splice,h,restrictPath]
  simp [splice,h,restrictPath,min_eq_right (le_of_not_ge h)]

theorem Ordered.splice {x y : Paths} (h : Ordered x y) (s : NNReal) (z : Paths) :
    Ordered (Response.splice s (restrictPath s x,z)) (Response.splice s (restrictPath s y,z)) := by
  constructor
  · rw [splice_diff]
    exact h.nonneg _
  intro i j hij
  dsimp only
  rw [splice_diff,splice_diff]
  exact h.2 (min_le_min_right s hij)

def averaged (s : NNReal) (ν : Measure Paths) (p : Paths → ℝ) :=
  marginal ν (p ∘ splice s) ∘ restrictPath s

theorem Shape.averaged {p : Paths → ℝ} (hp : Shape p) (ν : Measure Paths)
    [IsProbabilityMeasure ν] (s : NNReal) : Shape (Response.averaged s ν p) := by
  obtain ⟨C,hC,hb⟩ := hp.bounded
  have hm := hp.measurable.comp (splice_meas s)
  have hx (x : Paths) : Integrable (fun z => p (splice s (restrictPath s x,z))) ν :=
    Flow.integ (C := C) (hm.comp (measurable_const.prodMk measurable_id)) (fun _ => hb _)
  refine ⟨(meas_marginal ν hm).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.1),
    ⟨C,hC,fun _ => Flow.bounded_integral (fun _ => hb _)⟩,?_⟩
  intro x y h
  simp only [Response.averaged,Function.comp_apply,marginal,← integral_sub (hx x) (hx y)]
  constructor
  · exact integral_nonneg fun z => (hp.slope _ _ (h.splice s z)).1
  have hb' := integral_mono ((hx x).sub (hx y)) (integrable_const (y 1 - x 1)) (fun z =>
    (hp.slope _ _ (h.splice s z)).2.trans (by rw [splice_diff]; exact h.2 (min_le_left 1 s)))
  simpa using hb'

omit [IsProbabilityMeasure μ] in
theorem reconstruct (s : NNReal) (ω : Ω) :
    splice s (hist H s ω,future H s ω) = sample H ω := by
  funext i
  by_cases h : i ≤ s
  · simp [splice,h,hist,sample]
  simp [splice,h,hist,future,sample,add_tsub_cancel_of_le (le_of_not_ge h)]

theorem simple_predict (hD : D ∈ simple H) (t : NNReal) :
    (filtration H).predict t D ∈ simple H := by
  obtain ⟨p,hp,h⟩ := hD
  have hm := hp.measurable.comp (splice_meas t)
  have hi : IndepFun (hist H t) (future H t) μ := by
    have h' := (future_indep H t).symm
    rw [info_eq] at h'
    exact h'
  have he : ⇑D =ᵐ[μ] (fun ω => (p ∘ splice t) (hist H t ω,future H t ω)) := by
    simpa only [Function.comp_def,reconstruct] using h
  have ht := ((Lp.memLp D).integrable (by norm_num : (1:ENNReal) ≤ 2)).congr he
  have : IsProbabilityMeasure (μ.map (future H t)) :=
    ⟨by rw [Measure.map_apply (future_meas H t) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨_,hp.averaged (μ.map (future H t)) t,((natural H).prediction t D).trans ?_⟩
  change μ[D | info H t] =ᵐ[μ] _
  rw [info_eq]
  exact (condExp_congr_ae he).trans (product_conditional
    (hist_is_measurable H t) (future_meas H t) hi hm ht)

omit [IsProbabilityMeasure μ] in
theorem lift_simple {f : Lp ℝ 2 μ → Lp ℝ 2 μ} (hc : Continuous f)
    (hs : ∀ d ∈ simple H, f d ∈ simple H) (hD : D ∈ admissible H) : f D ∈ admissible H :=
  closure_minimal (t := f ⁻¹' admissible H) (fun d hd => subset_closure (hs d hd))
    (isClosed_closure.preimage hc) hD

theorem predict (hD : D ∈ admissible H) (t : NNReal) :
    (filtration H).predict t D ∈ admissible H :=
  lift_simple H ((filtration H).space t).starProjection.continuous
    (fun _ hd => simple_predict H hd t) hD

end RegularCapacity.Response
end
