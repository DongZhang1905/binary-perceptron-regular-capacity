import RegularCapacity.Seed.Mix
import RegularCapacity.Sampling.Moments

/-!
# Interleaving the two Gaussian inputs in successive Brownian half cells
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action Sampling
open scoped InnerProductSpace
open Smoothing (normal)
open Pulse (Trial)
open Noise (Space head)
variable {δ a : ℝ} {k i j : ℕ} {P : Path}
  {c : Vec k} {X : ℕ → Input k → ℝ} {Y : Action.L2} {f : Input k → ℝ}

def index : Fin k ⊕ Fin k → Fin (2*k)
  | .inl j => ⟨2*j.val,by omega⟩
  | .inr j => ⟨2*j.val+1,by omega⟩

theorem injective (k : ℕ) : Function.Injective (@index k) := by
  intro x y h
  have he := congrArg Fin.val h
  cases x <;> cases y <;> simp only [index] at he
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  exact congrArg Sum.inr (Fin.ext (by omega))

def wire (δ : ℝ) (k : ℕ) (ω : Paths) : Input k :=
  (fun i => step (δ/2) (2*i.val) ω,fun i => step (δ/2) (2*i.val+1) ω)

theorem distribution (hd : 0 < δ) (k : ℕ) :
    MeasurePreserving (wire δ k) law (iid k) := by
  let b (i : Fin k ⊕ Fin k) : Paths → ℝ := step (δ/2) (index i).val
  have hi : iIndepFun b law := by
    have hh := (block_indep (half_pos hd).le 0 (2*k)).precomp (injective k)
    simpa only [Nat.zero_add] using hh
  have hm (i : Fin k ⊕ Fin k) : MeasurePreserving (b i) law normal :=
    step_law (half_pos hd) _
  have hp : MeasurePreserving (fun ω i => b i ω) law
      (Measure.pi fun _ : Fin k ⊕ Fin k => normal) := by
    have hh := hi.map_fun_eq_pi_map fun i => (hm i).measurable.aemeasurable
    simp only [(hm _).map_eq] at hh
    exact ⟨Measurable.of_eval fun i => (hm i).measurable,hh⟩
  exact (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin k => ℝ)
    (fun _ => normal)).comp hp

theorem tape_meas (δ : ℝ) (k i : ℕ) :
    Measurable[discrete (δ/2) (2*i)] (tape k i ∘ wire δ k) := by
  let : MeasurableSpace Paths := discrete (δ/2) (2*i)
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro l
  · by_cases hl : l.val < i
    · simpa only [Function.comp_def,tape,wire,hl,ite_true] using
        (sees_step (show 2*l.val < 2*i by omega) (δ/2))
    simp only [wire,hl,ite_false]
    exact measurable_const
  by_cases hl : l.val < i
  · simpa only [Function.comp_def,tape,wire,hl,ite_true] using
      (sees_step (show 2*l.val+1 < 2*i by omega) (δ/2))
  simp only [wire,hl,ite_false]
  exact measurable_const

theorem before (hf : Before i f) (δ : ℝ) :
    Measurable[discrete (δ/2) (2*i)] (f ∘ wire δ k) := by
  have hh := hf.1.comp (tape_meas δ k i)
  rwa [← Function.comp_assoc,hf.2] at hh

end RegularCapacity.Weave
end

/-!
# Recovering the complete sampled history from the input tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action Sampling
open scoped InnerProductSpace
open Smoothing (normal)
open Pulse (Trial)
open Noise (Space head)
variable {δ a : ℝ} {k i j : ℕ} {P : Path}
  {c : Vec k} {X : ℕ → Input k → ℝ} {Y : Action.L2} {f : Input k → ℝ}

def extract (hi : i ≤ k) (z : Input k) (j : ℕ) : ℝ :=
  if h : j < 2*i then
    let l : Fin k := ⟨j/2,by omega⟩
    if j%2 = 0 then z.1 l else z.2 l
  else 0

theorem meas_extract (hi : i ≤ k) : Measurable (extract hi) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j < 2*i
  · let l : Fin k := ⟨j/2,by omega⟩
    by_cases he : j%2 = 0
    · simp only [extract,h,dite_true,he,ite_true]
      exact (measurable_pi_apply l).comp measurable_fst
    simp only [extract,h,dite_true,he,ite_false]
    exact (measurable_pi_apply l).comp measurable_snd
  simp only [extract,h,dite_false]
  exact measurable_const

theorem extract_tape (hi : i ≤ k) : extract hi ∘ tape k i = extract hi := by
  ext z j
  by_cases h : j < 2*i
  · have he : j/2 < i := by omega
    simp only [Function.comp_apply,extract,h,dite_true,tape,he,ite_true]
  simp [extract,h]

theorem extract_wire (δ : ℝ) (hi : i ≤ k) :
    extract hi ∘ wire δ k = samples (δ/2) (2*i) := by
  ext ω j
  by_cases h : j < 2*i
  · by_cases he : j%2 = 0
    · simp [extract,wire,samples,h,he,show 2*(j/2) = j by omega]
    simp [extract,wire,samples,h,he,show 2*(j/2)+1 = j by omega]
  simp [extract,samples,h]

theorem from_history (hi : i ≤ k) (hy : Y ∈ seen (δ/2) (2*i)) :
    ∃ f : Input k → ℝ, Before i f ∧ ⇑Y =ᵐ[law] f ∘ wire δ k := by
  obtain ⟨g,hg,he⟩ := Bridge.factor (X := samples (δ/2) (2*i))
    (mem_lpMeas_iff_aestronglyMeasurable.mp hy)
  refine ⟨g ∘ extract hi,⟨hg.comp (meas_extract hi),?_⟩,?_⟩
  · rw [Function.comp_assoc,extract_tape]
  rw [Function.comp_assoc,extract_wire]
  exact he

theorem mem (hd : 0 < δ) (hf : Measurable f) (he : ⇑Y =ᵐ[law] f ∘ wire δ k) :
    MemLp f 2 (iid k) := by
  have hp := distribution hd k
  rw [← hp.map_eq]
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hp.measurable.aemeasurable).2
    ((Lp.memLp Y).ae_eq he)

theorem pairing {g : Input k → ℝ} {Z : Action.L2} (hd : 0 < δ) (hf : Measurable f)
    (hg : Measurable g) (he : ⇑Y =ᵐ[law] f ∘ wire δ k) (he' : ⇑Z =ᵐ[law] g ∘ wire δ k) :
    ⟪Y,Z⟫_ℝ = ∫ z, f z * g z ∂iid k := by
  rw [Response.pairing he he']
  exact Polarization.pull (distribution hd k) (g := fun z => f z * g z)
    (hf.mul hg).aestronglyMeasurable

end RegularCapacity.Weave
end
