import RegularCapacity.Empirical.Full
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Piecewise affine functions of finitely many scalar inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling Empirical
open scoped Real
variable {k i : ℕ} {f g : Input k → ℝ} {ε : ℝ}

inductive Piece : (Input k → ℝ) → Prop
  | const (c : ℝ) : Piece (fun _ => c)
  | first (j : Fin k) : Piece (fun s => s.1 j)
  | second (j : Fin k) : Piece (fun s => s.2 j)
  | add {f g : Input k → ℝ} : Piece f → Piece g → Piece (fun s => f s + g s)
  | scale (c : ℝ) {f : Input k → ℝ} : Piece f → Piece (fun s => c * f s)
  | max {f g : Input k → ℝ} : Piece f → Piece g → Piece (fun s => Max.max (f s) (g s))
  | min {f g : Input k → ℝ} : Piece f → Piece g → Piece (fun s => Min.min (f s) (g s))

theorem Piece.continuous (h : Piece f) : Continuous f := by
  induction h <;> fun_prop

theorem separates {x y : Input k} (h : x ≠ y) : ∃ f, Piece f ∧ f x ≠ f y := by
  by_contra! he
  exact h (Prod.ext (funext fun j => he _ (.first j)) (funext fun j => he _ (.second j)))

theorem interpolate (x y : Input k) (v : Input k → ℝ) :
    ∃ f, Piece f ∧ f x = v x ∧ f y = v y := by
  by_cases he : x = y
  · subst y;exact ⟨_,Piece.const (v x),rfl,rfl⟩
  obtain ⟨g,hg,hne⟩ := separates he
  let c := (v y-v x)/(g y-g x)
  refine ⟨_,(Piece.const (v x)).add ((hg.add (.const (-g x))).scale c),?_,?_⟩
  · simp
  rw [← sub_eq_add_neg,show c*(g y-g x) = v y-v x from
    div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm),add_sub_cancel]

end RegularCapacity.Readout
end

/-!
# Approximation on a compact set by a lattice of affine functions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling Empirical
open scoped Real
variable {k i : ℕ} {f g : Input k → ℝ} {ε : ℝ}

def pieces (K : Set (Input k)) : Set C(K,ℝ) :=
  {h | ∃ f : Input k → ℝ, Piece f ∧ ∀ x : K, f x = h x}

def restriction (K : Set (Input k)) (f : Input k → ℝ) (hf : Continuous f) : C(K,ℝ) :=
  ⟨fun x => f x,hf.comp continuous_subtype_val⟩

theorem dense (K : Set (Input k)) [CompactSpace K] : closure (pieces K) = ⊤ := by
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨0,_,Piece.const 0,fun _ => rfl⟩
  · rintro u ⟨f,hf,he⟩ v ⟨g,hg,he'⟩
    exact ⟨_,hf.min hg,fun x => congrArg₂ min (he x) (he' x)⟩
  · rintro u ⟨f,hf,he⟩ v ⟨g,hg,he'⟩
    exact ⟨_,hf.max hg,fun x => congrArg₂ max (he x) (he' x)⟩
  intro u x y
  classical
  let v (s : Input k) := if s = x.val then u x else u y
  obtain ⟨f,hf,hx,hy⟩ := interpolate x y v
  refine ⟨restriction K f hf.continuous,⟨f,hf,fun _ => rfl⟩,?_,?_⟩
  · exact hx.trans (ite_eq_left rfl)
  change f y = u y
  by_cases he : y = x
  · subst y;exact hx.trans (ite_eq_left rfl)
  exact hy.trans (ite_eq_right (mt Subtype.ext he))

theorem compact (K : Set (Input k)) (hK : IsCompact K) (hf : Continuous f) (hε : 0 < ε) :
    ∃ g, Piece g ∧ ∀ x ∈ K, |f x - g x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let u := restriction K f hf
  have hu : u ∈ closure (pieces K) := by rw [dense];exact mem_univ _
  obtain ⟨v,⟨g,hg,he⟩,hd⟩ := Metric.mem_closure_iff.mp hu ε hε
  refine ⟨g,hg,fun x hx => ?_⟩
  have ht := (ContinuousMap.dist_apply_le_dist (f := u) (g := v) ⟨x,hx⟩).trans_lt hd
  rw [Real.dist_eq,← he ⟨x,hx⟩] at ht
  exact ht

end RegularCapacity.Readout
end

/-!
# Bounded piecewise affine approximation in square mean
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling Empirical
open scoped Real
variable {k i : ℕ} {f g : Input k → ℝ} {ε : ℝ}
variable {μ : Measure (Input k)} [IsProbabilityMeasure μ]

theorem bounded_sequence (h : BoundedContinuousFunction (Input k) ℝ) :
    ∃ g : ℕ → Input k → ℝ, (∀ n, Piece (g n)) ∧
      (∀ n s, |g n s| ≤ ‖h‖) ∧ ∀ s, Tendsto (fun n => g n s) atTop (𝓝 (h s)) := by
  choose F hF he using fun n : ℕ =>
    compact (Metric.closedBall 0 (n:ℝ)) (isCompact_closedBall _ _) h.continuous
      (show (0:ℝ) < 1/(n+1:ℝ) by positivity)
  let g (n : ℕ) (s : Input k) := min ‖h‖ (max (-‖h‖) (F n s))
  refine ⟨g,fun n => (Piece.const _).min ((Piece.const _).max (hF n)),?_,?_⟩
  · intro n s
    exact abs_le.mpr ⟨le_min (neg_le_self (norm_nonneg _)) (le_max_left _ _),min_le_left _ _⟩
  intro s
  have hl : Tendsto (fun n => F n s) atTop (𝓝 (h s)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist s 0)),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn ht
    rw [dist_comm,Real.dist_eq]
    exact (he n s hn).trans ht
  have hb : |h s| ≤ ‖h‖ := h.norm_coe_le_norm s
  have ht := (tendsto_const_nhds (x := ‖h‖)).min
    ((tendsto_const_nhds (x := -‖h‖)).max hl)
  rw [max_eq_right (abs_le.mp hb).1,min_eq_right (abs_le.mp hb).2] at ht
  exact ht

theorem bounded_approximation (hf : MemLp f 2 μ) (hε : 0 < ε) :
    ∃ g, Piece g ∧ (∃ C, ∀ s, |g s| ≤ C) ∧
       (∫ s, (f s-g s)^2 ∂μ) < ε := by
  have h2 : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  obtain ⟨h,he,_⟩ := h2.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num) (half_pos hε)
  have hh : (∫ s, (f s-h s)^2 ∂μ) < ε := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using he.trans_lt (half_lt_self hε)
  obtain ⟨g,hg,hb,hl⟩ := bounded_sequence h
  have ht : Tendsto (fun n => ∫ s, (f s-g n s)^2 ∂μ)
      atTop (𝓝 (∫ s, (f s-h s)^2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => 2*f s^2 + 2*‖h‖^2)
      (fun n => ?_) ((hf.integrable_sq.const_mul _).add (integrable_const _)) ?_ ?_
    · exact ((hf.aestronglyMeasurable.aemeasurable.sub
        (hg n).continuous.measurable.aemeasurable).pow_const 2).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hs := sq_le_sq.mpr ((hb n s).trans (le_abs_self ‖h‖))
      nlinarith only [hs,sq_nonneg (f s+g n s)]
    exact Eventually.of_forall fun s => (tendsto_const_nhds.sub (hl s)).pow 2
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hh)).exists
  exact ⟨g n,hg n,⟨‖h‖,hb n⟩,hn⟩

end RegularCapacity.Readout
end

/-!
# Preservation of the permissible input history in square-mean approximation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling Empirical
open scoped Real
variable {k i : ℕ} {f g : Input k → ℝ} {ε : ℝ}

theorem mask_eq (hf : Reads i f) : f ∘ truncate k i = f := by
  funext s
  exact hf.2 _ _ rfl (fun j hj => ite_eq_left hj)

theorem adapted (hf : Reads i f) (hs : MemLp f 2 (iid k)) (hε : 0 < ε) :
    ∃ g, Piece g ∧ MemLp (g ∘ truncate k i) 2 (iid k) ∧
      (∫ s, (f s-(g ∘ truncate k i) s)^2 ∂iid k) < ε := by
  let ν := (iid k).map (truncate k i)
  have hm := truncate_meas k i
  have hp : MeasurePreserving (truncate k i) (iid k) ν := ⟨hm,rfl⟩
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Measure.map_apply hm]⟩
  have ht : MemLp f 2 ν :=
    (memLp_map_measure_iff hf.1.aestronglyMeasurable hm.aemeasurable).mpr
      (by rw [mask_eq hf];exact hs)
  obtain ⟨g,hg,⟨C,hC⟩,he⟩ := bounded_approximation ht hε
  have hc := hg.continuous.measurable
  refine ⟨g,hg,MemLp.of_bound (hc.comp hm).aestronglyMeasurable C
    (Eventually.of_forall fun s => hC _),?_⟩
  have eq := Polarization.pull hp (g := fun s => (f s-g s)^2)
    ((hf.1.sub hc).pow_const 2).aestronglyMeasurable
  rw [← eq] at he
  simpa only [← Function.comp_apply (f := f),mask_eq hf] using! he

end RegularCapacity.Readout
end
