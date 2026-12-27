import RegularCapacity.GridObservation.Gaussian

/-!
# Conditioning an observed row on the full Brownian past
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridObservation

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical Brownian ProbabilityTheory
open Smoothing (normal)
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c : ℝ}
  {D X Y : Action.L2}

def lift (ht : Times n t) (hs : Strict n t) (hc : 0 < c) :=
  observation (joint ht hs hc)

theorem lift_ae (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (V : Rows n) :
    ⇑(lift ht hs hc V) =ᵐ[law] V ∘ read n c t :=
  Lp.coeFn_compMeasurePreserving V _

theorem lift_up (ht : Times n t) (hs : Strict n t) (hc : 0 < c)
    {V : Rows n} (hu : Up V) : Up (lift ht hs hc V) := by
  filter_upwards [lift_ae ht hs hc V,(joint ht hs hc).quasiMeasurePreserving.ae hu] with ω he h
  rw [he];exact h

theorem reduced (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (hi : i ≤ n) (V : Rows n) :
    (W c t i).starProjection (lift ht hs hc V) ∈ T n c t i := by
  have hm : AEStronglyMeasurable[Bridge.sees
      (fun ω => (part n c t i ω,future observations (clock c t i) ω))]
      (⇑(lift ht hs hc V)) law :=
    ((Lp.stronglyMeasurable V).comp_measurable
      (future_reads ht hc i)).aestronglyMeasurable.congr (lift_ae ht hs hc V).symm
  have hf := (future_indep observations (clock c t i)).symm
  have hz := part_known ht hc hi
  rw [info_eq] at hf hz
  have hh := Bridge.reduction (Bridge.hist_is_measurable observations (clock c t i))
    (future_meas observations (clock c t i)) hf (Measurable.of_comap_le hz)
    ((Lp.memLp (lift ht hs hc V)).integrable (by norm_num)) hm
  rw [← info_eq] at hh
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr (hh.congr
    ((RegularCapacity.Positive.natural observations).prediction _ _).symm)

theorem commute (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (hi : i ≤ n) (V : Rows n) :
    (W c t i).starProjection (lift ht hs hc V) =
      lift ht hs hc ((S n i).starProjection V) := by
  have he := Canonical.predict (F := pulled n c t i) (G := source n i)
    (r := 0) (joint ht hs hc) (obs_eq_comap n c t i) V
  suffices h : (W c t i).starProjection (lift ht hs hc V) =
      (T n c t i).starProjection (lift ht hs hc V) from h.trans he
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (reduced ht hs hc hi V)
  intro Y hy
  exact Submodule.starProjection_inner_eq_zero _ Y (past_le ht hc hi hy)

theorem endpoint_known (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (V : Rows n) :
    lift ht hs hc V ∈ Action.prior.space c := by
  have he : take n n = id := by ext v i; simp [take,i.isLt]
  have hm : Measurable[observed n c t n] (read n c t) := by
    simpa only [part,he,Function.id_comp] using Bridge.sees_meas (part n c t n)
  have h : lift ht hs hc V ∈ W c t n :=
    past_le ht hc le_rfl (mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_,(Lp.stronglyMeasurable V).comp_measurable hm,lift_ae ht hs hc V⟩)
  rwa [W,clock_eq ht hc le_rfl,ht.finish,mul_one] at h

end RegularCapacity.GridObservation
end

/-!
# The weighted Gaussian endpoint at the original and compressed horizons
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridObservation

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical Brownian ProbabilityTheory
open Smoothing (normal)
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c : ℝ}
  {D X Y : Action.L2}

def weighted (n : ℕ) (t : ℕ → ℝ) (v : Vec n) :=
  ∑ j : Fin n, √(lengths t j.val) * v j

theorem weighted_meas (n : ℕ) (t : ℕ → ℝ) : Measurable (weighted n t) := by
  unfold weighted; fun_prop

theorem recombine (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (ω : Paths) :
    √c * weighted n t (read n c t ω) =
      obs observations c.toNNReal ω - obs observations 0 ω := by
  rw [weighted,Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, (obs observations (clock c t (i.val+1)) ω -
          obs observations (clock c t i) ω) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc,read,← factor,mul_div_cancel₀ _ (factor_pos hs hc i.isLt).ne']
      rfl
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
          obs observations (clock c t (i+1)) ω - obs observations (clock c t i) ω),
        Finset.sum_range_sub (fun i => obs observations (clock c t i) ω)]
      simp only [clock,ht.finish,ht.start,mul_one,mul_zero,Real.toNNReal_zero]

theorem observed_sum (ht : Times n t) (hs : Strict n t) (hc : 0 < c) :
    (fun ω => √c * weighted n t (read n c t ω)) =ᵐ[law] obs observations c.toNNReal := by
  filter_upwards [(motion observations).eval_zero_ae_eq_zero] with ω h
  rw [recombine ht hs hc,h,sub_zero]

theorem observed_Z (ht : Times n t) (hs : Strict n t) :
    ⇑Z =ᵐ[law] weighted n t ∘ read n 1 t := by
  filter_upwards [RegularCapacity.Positive.endpoint_ae observations,obs_eq observations 1,
    observed_sum ht hs one_pos] with ω he he' h
  rw [Real.sqrt_one,one_mul,Real.toNNReal_one] at h
  rw [Z,he,he',Function.comp_apply]
  exact h.symm

theorem weighted_L2 (ht : Times n t) (hs : Strict n t) :
    MemLp (weighted n t) 2 (product n) := by
  have hp := joint ht hs one_pos
  rw [← hp.map_eq]
  exact (memLp_map_measure_iff (weighted_meas n t).aestronglyMeasurable
    hp.measurable.aemeasurable).2 ((Lp.memLp Z).ae_eq (observed_Z ht hs))

def endpoint (ht : Times n t) (hs : Strict n t) : Rows n :=
  (weighted_L2 ht hs).toLp _

theorem lift_Z (ht : Times n t) (hs : Strict n t) :
    lift ht hs one_pos (endpoint ht hs) = Z := by
  refine Lp.ext ((lift_ae ht hs one_pos _).trans ?_)
  exact ((joint ht hs one_pos).quasiMeasurePreserving.ae_eq_comp
    (weighted_L2 ht hs).coeFn_toLp).trans (observed_Z ht hs).symm

theorem lift_scaled (ht : Times n t) (hs : Strict n t) (hc : 0 < c) :
    ⇑(√c • lift ht hs hc (endpoint ht hs)) =ᵐ[law] obs observations c.toNNReal := by
  have he := (lift_ae ht hs hc (endpoint ht hs)).trans
    ((joint ht hs hc).quasiMeasurePreserving.ae_eq_comp (weighted_L2 ht hs).coeFn_toLp)
  filter_upwards [he,Lp.coeFn_smul (√c) (lift ht hs hc (endpoint ht hs)),
    observed_sum ht hs hc] with ω hw hm ha
  rw [hm,Pi.smul_apply,smul_eq_mul,hw]
  exact ha

end RegularCapacity.GridObservation
end
