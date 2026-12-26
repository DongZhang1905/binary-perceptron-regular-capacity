import RegularCapacity.Sampling.Increments

/-!
# Pulling Hilbert-space quantities back to finite Gaussian inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}
open Smoothing (normal)
variable {n m : ℕ}
variable {f g : Input k → ℝ} {U : Fin k → Input k → ℝ} {c : Vec k}

theorem mem_of_rep (hd : 0 < δ) (hf : Measurable f) (he : ⇑X =ᵐ[law] f ∘ inputs δ k) :
    MemLp f 2 (iid k) := by
  have hp := inputs_law hd k
  rw [iid,← hp.map_eq]
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hp.measurable.aemeasurable).2
    ((Lp.memLp X).ae_eq he)

theorem inner_of_rep (hd : 0 < δ) (hf : Measurable f) (hg : Measurable g)
    (he : ⇑X =ᵐ[law] f ∘ inputs δ k) (he' : ⇑Y =ᵐ[law] g ∘ inputs δ k) :
    (∫ s, f s*g s ∂iid k) = ⟪X,Y⟫_ℝ := by
  rw [iid,← Polarization.pull (inputs_law hd k)
    (g := fun s => f s*g s) (hf.mul hg).aestronglyMeasurable,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,he'] with ω hx hy
  rw [Real.inner_apply,hx,hy]; rfl

def offset (δ : ℝ) (s : Input k) := ∑ i, √δ*s.1 i

def shortfall (a b δ : ℝ) (c : Vec k) (U : Fin k → Input k → ℝ) (s : Input k) :=
  max (√a*(b-offset δ s)-∑ i, c i*U i s) 0

theorem shortfall_meas (hu : ∀ i, Measurable (U i)) (a b δ : ℝ) (c : Vec k) :
    Measurable (shortfall a b δ c U) := by
  unfold shortfall offset
  fun_prop

theorem observed_endpoint (h : Uniform δ k) :
    ⇑Z =ᵐ[law] offset δ ∘ inputs δ k := by
  refine h.endpoint.trans (Eventually.of_forall fun ω => ?_)
  simp only [offset,inputs,block,zero_add,Function.comp_apply]
  exact (Fin.sum_univ_eq_sum_range (fun i => √δ*step δ i ω) k).symm

theorem realized_sum {V : Fin k → Action.L2}
    (he : ∀ i, ⇑(V i) =ᵐ[law] U i ∘ inputs δ k) (c : Vec k) :
    ⇑(∑ i, c i • V i) =ᵐ[law] fun ω => ∑ i, c i*U i (inputs δ k ω) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • V i),
    ae_all_iff.mpr he,ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (V i))] with ω hs h e
  rw [hs,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [e i,Pi.smul_apply,smul_eq_mul,h i]; rfl

structure System (k : ℕ) (U : Fin k → Input k → ℝ) : Prop where
  measurable : ∀ i, Measurable (U i)
  square : ∀ i, MemLp (U i) 2 (iid k)
  gram : ∀ i j, (∫ s, U i s*U j s ∂iid k) = if i = j then 1 else 0

theorem system_of_rep {V : Fin k → Action.L2} (hd : 0 < δ) (hm : ∀ i, Measurable (U i))
    (he : ∀ i, ⇑(V i) =ᵐ[law] U i ∘ inputs δ k)
    (hv : Orthonormal ℝ V) : System k U :=
  ⟨hm,fun i => mem_of_rep hd (hm i) (he i),fun i j =>
    (inner_of_rep hd (hm i) (hm j) (he i) (he j)).trans (orthonormal_iff_ite.mp hv i j)⟩

end RegularCapacity.Sampling
end

/-!
# Adapted scalar row directions under the actual product normal law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}
open Smoothing (normal)
variable {n m : ℕ}
variable {f g : Input k → ℝ} {U : Fin k → Input k → ℝ} {c : Vec k}

structure Rows (a b δ : ℝ) (c : Vec k) (U : Fin k → Input k → ℝ) : Prop extends
    System k U where
  reads : ∀ i, Reads i.val (U i)
  int : MemLp (shortfall a b δ c U) 2 (iid k)
  error : (∫ s, (shortfall a b δ c U s)^2 ∂iid k) ≤ δ

theorem shortfall_le {V : Fin k → Action.L2} (h : Uniform δ k)
    (he : ∀ i, ⇑(V i) =ᵐ[law] U i ∘ inputs δ k) (c : Vec k)
    (hf : ∀ᵐ ω ∂law, √a*b ≤ √a*Z ω+X ω) :
    ∀ᵐ ω ∂law, |shortfall a b δ c U (inputs δ k ω)| ≤ |(X-∑ i, c i • V i) ω| := by
  filter_upwards [observed_endpoint h,realized_sum he c,hf,
    Lp.coeFn_sub X (∑ i, c i • V i)] with ω hω hs hb hd
  rw [Function.comp_apply] at hω
  rw [shortfall,abs_of_nonneg (le_max_right _ _),hd,Pi.sub_apply,hs,← hω]
  apply max_le _ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  linarith only [hb]

theorem rows_of_rep {V : Fin k → Action.L2} (h : Uniform δ k)
    (hm : ∀ i, Reads i.val (U i)) (he : ∀ i, ⇑(V i) =ᵐ[law] U i ∘ inputs δ k)
    (hv : Orthonormal ℝ V) (hf : ∀ᵐ ω ∂law, √a*b ≤ √a*Z ω+X ω)
    (hb : ‖X-∑ i, c i • V i‖^2 ≤ δ) :
    Rows a b δ c U := by
  have hc := system_of_rep h.1 (fun i => (hm i).1) he hv
  have hs := shortfall_le h he c hf
  have hp := inputs_law h.1 k
  have hi := shortfall_meas hc.measurable a b δ c
  have ht := (Lp.memLp (X-∑ i, c i • V i)).of_le
    (hi.comp hp.measurable).aestronglyMeasurable
    (hs.mono fun _ ha => by simpa only [Real.norm_eq_abs,Function.comp_apply] using ha)
  refine ⟨hc,hm,?_,?_⟩
  · rw [iid,← hp.map_eq]
    exact (memLp_map_measure_iff hi.aestronglyMeasurable hp.measurable.aemeasurable).2 ht
  rw [iid,← Polarization.pull hp (g := fun s => shortfall a b δ c U s ^ 2)
    (hi.pow_const 2).aestronglyMeasurable]
  rw [Projection.norm_sq] at hb
  exact (integral_mono_ae ht.integrable_sq (Lp.memLp _).integrable_sq
    (hs.mono fun _ ha => sq_le_sq.mpr ha)).trans hb

theorem row_system (h : Uniform δ k) (ha : 0 ≤ a)
    (hw : Within prior a (capacityAt P.h 0) (capacityAt P.h) D)
    (hf : ∀ᵐ ω ∂law, b ≤ Z ω + D ω) :
    ∃ (c : Vec k) (U : Fin k → Input k → ℝ), Rows a b δ c U ∧
      ∀ i, c i ∈ Icc 0 (√(cell P δ i.val)) := by
  let p := energy (seen δ) (√a • D)
  let w := cell P δ
  let d := sampled (seen δ) (√a • D)
  let E := extra h.1 k
  let V := direction p w d E
  let c (i : Fin k) := coeff p w i.val
  have hm (i : Fin k) : V i.val ∈ accessible δ k i.val :=
    direction_past _ _ _ (fun j hj => discrete_access i.isLt.le hj
      ((seen δ j).starProjection_apply_mem _))
      (fun _ hj => extra_access h.1 (hj.trans_lt i.isLt))
  choose U hu he using fun i => realize (hm i)
  obtain ⟨ho,_,hh⟩ := (h.grid ha hw).initialize (z := E)
    (fun i _ => noise_orthogonal h.1 (Nat.le_add_right k i)) (extras h.1 k)
  refine ⟨c,U,rows_of_rep (V := fun i => V i.val) h hu he ho (scaled_floor h hf a) ?_,
    fun i => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (min_le_left _ _)⟩⟩
  rw [show ∑ i : Fin k, c i • V i.val = ∑ i ∈ Finset.range k, coeff p w i • V i from
    Fin.sum_univ_eq_sum_range (fun i => coeff p w i • V i) k]
  exact hh

end RegularCapacity.Sampling
end
