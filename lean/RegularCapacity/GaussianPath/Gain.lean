import RegularCapacity.GaussianPath.Subinterval
import RegularCapacity.Tensor.Array

/-!
# The conditional Gaussian kernel in normalized matrix coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Canonical (observations)
open Tensor (gaussian)
variable {f : e.Mat → ℝ} {r : ℝ}

def shock (r : ℝ) (z : Index e → ℝ) : e.Mat := r • Motion.pack e.n z

theorem shock_cont (r : ℝ) : Continuous (shock e r) :=
  (continuous_const_smul r).comp (Motion.pack_cont e.n)

theorem diff_map (hs : 0 ≤ s) (ht : s ≤ t) :
    (law e).map (diff e s t) = (gaussian (Index e)).map (shock e √(t-s)) := by
  have ha : Gaussian.Entries (law e) (Y e 1) e.n :=
    Motion.endpoint_entries observations e.n_pos
  have he := Motion.design_law e.n_pos ha
  have h := diff_law e hs ht
  have hm : Measurable (fun A : e.Mat => √(t-s) • A) :=
    (continuous_const_smul √(t-s)).measurable
  rw [h.map_eq]
  change (law e).map ((fun A : e.Mat => √(t-s) • A) ∘ Y e 1) = _
  rw [← Measure.map_map hm (obs_meas e 1),he.map_eq,Measure.map_map hm
    (Motion.pack_cont _).measurable]
  rfl

def step (A : e.Mat) (r : ℝ) (z : Index e → ℝ) := A + shock e r z
def mix (f : e.Mat → ℝ) (r : ℝ) (A : e.Mat) :=
  ∫ z, f (step e A r z) ∂gaussian (Index e)

theorem step_cont (A : e.Mat) (r : ℝ) : Continuous (step e A r) :=
  (continuous_const (y := A)).add (shock_cont e r)

theorem advance (hs : 0 ≤ s) (ht : s ≤ t) (hf : Measurable f)
    (hi : Integrable (f ∘ Y e t) (law e)) :
    (law e)[f ∘ Y e t | info e s] =ᵐ[law e] fun w => mix e f √(t-s) (Y e s w) := by
  let := countable_topology e
  let u (p : History e s × e.Mat) := f (read e s p.1 + p.2)
  have hu : Measurable u := by
    have hm : Measurable (fun p : History e s × e.Mat => (read e s p.1,p.2)) :=
      ((read_meas e s).comp measurable_fst).prodMk measurable_snd
    have h : Continuous (fun q : e.Mat × e.Mat => q.1 + q.2) :=
      continuous_fst.add continuous_snd
    exact hf.comp (h.measurable.comp hm)
  have he : f ∘ Y e t = fun w => u (past e s w,diff e s t w) := by
    ext w
    simp only [u,Function.comp_apply,read_past,diff,add_sub_cancel]
  rw [he]
  refine (Bridge.product_conditional (past_meas e s) (diff_meas e s t)
    (independent e ht) hu (he ▸ hi)).trans <| Eventually.of_forall fun w => ?_
  have hm : Measurable (fun z => u (past e s w,z)) :=
    hu.comp (measurable_const.prodMk measurable_id)
  change Bridge.marginal ((law e).map (diff e s t)) u (past e s w) = _
  rw [Bridge.marginal,diff_map e hs ht,
    integral_map (shock_cont e _).measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

end RegularCapacity.GaussianPath
end

/-!
# Coordinate derivatives along a fresh increment
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Canonical (observations)
open Tensor (gaussian)
variable {f : e.Mat → ℝ} {r : ℝ}

def row (t : ℝ) (j : Fin e.cols) (A : e.Mat) := value e t A j
def grad (t : ℝ) (j : Fin e.cols) (i : Index e) (A : e.Mat) :=
  HeatSpace.V e.n e.F √(1-t) (√e.n • A) j i

theorem row_meas (t : ℝ) (j : Fin e.cols) : Measurable (row e t j) := by
  let := countable_topology e
  have hm : Measurable (fun A : e.Mat => (t,A)) := measurable_const.prodMk measurable_id
  unfold row
  simpa only [Function.comp_def] using (cont_value e j).measurable.comp hm

theorem row_bound (t : ℝ) (j : Fin e.cols) (A : e.Mat) : ‖row e t j A‖ ≤ 1 := by
  unfold row value
  exact (norm_integral_le_of_norm_le_const (C := 1) (by
    exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cube _ _)).trans (by simp)

theorem grad_meas (t : ℝ) (j : Fin e.cols) (i : Index e) : Measurable (grad e t j i) := by
    have hm : Measurable (fun A : e.Mat => (t,√e.n • A)) :=
      measurable_const.prodMk (continuous_const_smul √e.n).measurable
    unfold grad
    simpa only [Function.comp_def] using (entry_at e j i).comp hm

theorem at_matrix (ht : t < 1) (A : e.Mat) :
    JacobianAt (Obstruction.average (law e) (fun w => (√(1-t)*√e.n) • Y e 1 w) e.n e.F)
      (√e.n • A) (HeatSpace.V e.n e.F √(1-t) (√e.n • A)) :=
  HeatSpace.jacobian (Motion.endpoint_entries observations e.n_pos) e.lip
    (Real.sqrt_pos.2 (sub_pos.2 ht)) _

theorem grad_bound (ht : t < 1) (j : Fin e.cols) (i : Index e) (A : e.Mat) :
    ‖grad e t j i A‖ ≤ e.L := by
  have h := jacobian_bound e.n_pos e.nonneg ((continuous_const_smul _).measurable.comp
    (obs_meas e 1)) e.lip (at_matrix e ht A)
  have hi := h.entry i j
  rw [Real.sqrt_sq e.nonneg] at hi
  rw [Real.norm_eq_abs]
  exact hi

theorem scale_step (A : e.Mat) (z : Index e → ℝ) (i : Index e) (r x : ℝ) :
    √e.n • step e A r (z + x • Pi.single i 1) =
      √e.n • step e A r z + (x*r) • unflatten (Pi.single i 1) := by
  ext a b
  let k := (Pi.single i 1 : Index e → ℝ) (a,b)
  change √e.n * (A a b + r * ((√e.n)⁻¹ * (z (a,b) + x*k))) =
    √e.n * (A a b + r * ((√e.n)⁻¹ * z (a,b))) + x*r*k
  have h := (Real.sqrt_pos.2 e.n_pos).ne'
  field_simp
  ring

theorem spatial (ht : t < 1) (j : Fin e.cols) (A : e.Mat) (r : ℝ)
    (z : Index e → ℝ) (i : Index e) :
    HasDerivAt (fun x : ℝ => row e t j (step e A r (z + x • Pi.single i 1)))
      (grad e t j i (step e A r z) * r) 0 := by
  have h := at_matrix e ht (step e A r z) (Pi.single i 1) j
  rw [mulVec_single_one] at h
  have hz : 0 * r = 0 := zero_mul _
  rw [← hz] at h
  have hu := h.comp (0:ℝ) (h := fun x => x*r) ((hasDerivAt_id' (0:ℝ)).mul_const r)
  simp only [Function.comp_def,one_mul] at hu
  simp only [row,value_eq,scale_step]
  exact hu

end RegularCapacity.GaussianPath
end

/-!
# Conditional variance controlled by the slope at the right endpoint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Canonical (observations)
open Tensor (gaussian)
variable {f : e.Mat → ℝ} {r : ℝ}

def sq (f : e.Mat → ℝ) (A : e.Mat) := f A ^ 2

theorem increment_energy (ht : t < 1) (j : Fin e.cols) (A : e.Mat) (r : ℝ) :
    mix e (sq e (row e t j)) r A - mix e (row e t j) r A ^ 2 ≤
      r^2 * ∑ i, mix e (sq e (grad e t j i)) r A := by
  have hm := (row_meas e t j).comp (step_cont e A r).measurable
  have hv : MemLp (row e t j ∘ step e A r) 2 (gaussian (Index e)) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => row_bound e _ _ _)
  have hp := Tensor.poincare (d := fun i z => grad e t j i (step e A r z) * r)
    hm (fun _ => row_bound e _ _ _) (fun i =>
      ((grad_meas e t j i).comp (step_cont e A r).measurable).mul measurable_const)
    (L := e.L * ‖r‖) (fun i z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (grad_bound e ht j i _) (norm_nonneg r))
    (spatial e ht j A r)
  rw [variance_eq_sub hv] at hp
  refine hp.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simp only [mix,sq,mul_pow,integral_mul_const]
    exact (mul_comm _ _).le

end RegularCapacity.GaussianPath
end

/-!
# An upper bound for the mean square gain of the output martingale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Canonical (observations)
open Tensor (gaussian)
variable {f : e.Mat → ℝ} {r : ℝ}

theorem mix_sq (hs : 0 ≤ s) (ht : s ≤ t) (hf : Measurable f) {C : ℝ} (hb : ∀ A, ‖f A‖ ≤ C) :
    Integrable (fun w => mix e (sq e f) √(t-s) (Y e s w)) (law e) ∧
    (∫ w, mix e (sq e f) √(t-s) (Y e s w) ∂law e) = ∫ w, f (Y e t w) ^ 2 ∂law e := by
  have hv : MemLp (f ∘ Y e t) 2 (law e) := MemLp.of_bound
    (hf.comp (obs_meas e t)).aestronglyMeasurable C (.of_forall fun _ => hb _)
  have h := advance e (f := sq e f) hs ht (hf.pow_const _) hv.integrable_sq
  exact ⟨integrable_condExp.congr h, (integral_congr_ae h.symm).trans
    (integral_condExp (info_le e s))⟩

def X (j : Fin e.cols) (s : ℝ) (w : Sample e) := output e s w j
def U (j : Fin e.cols) (s : ℝ) (i : Index e) (w : Sample e) := V e w s j i

theorem X_l2 (j : Fin e.cols) (s : ℝ) : MemLp (X e j s) 2 (law e) :=
  MemLp.of_bound ((adapted e s j).mono (info_le e s) le_rfl).aestronglyMeasurable
    1 (.of_forall fun w => bounded e s w j)

theorem U_l2 (j : Fin e.cols) (hs : s < 1) (i : Index e) :
    MemLp (U e j s i) 2 (law e) :=
  MemLp.of_bound ((grad_meas e s j i).comp (obs_meas e s)).aestronglyMeasurable
    e.L (.of_forall fun w => slope_bound e hs w j i)

def height (j : Fin e.cols) (s : ℝ) := ∫ w, X e j s w ^ 2 ∂law e
def powerSum (j : Fin e.cols) (s : ℝ) := ∑ i, ∫ w, U e j s i w ^ 2 ∂law e

theorem gain (j : Fin e.cols) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t < 1) :
    height e j t - height e j s ≤ (t-s)*powerSum e j t := by
  have h := mix_sq e hs ht (row_meas e t j) (row_bound e t j)
  have hi (i) := mix_sq e hs ht (grad_meas e t j i) (grad_bound e hr j i)
  let g (i : Index e) (w : Sample e) := mix e (sq e (grad e t j i)) √(t-s) (Y e s w)
  have hg (i) (_ : i ∈ Finset.univ) : Integrable (g i) (law e) := (hi i).1
  have he : (fun w => mix e (row e t j) √(t-s) (Y e s w)) =ᵐ[law e] X e j s :=
    (advance e hs ht (row_meas e t j) ((X_l2 e j t).integrable one_le_two)).symm.trans
      (tower e ⟨hs,ht.trans hr.le⟩ ⟨hs.trans ht,hr.le⟩ ht j)
  have hu := integral_mono_ae (h.1.sub (X_l2 e j s).integrable_sq)
    ((integrable_finsetSum _ hg).const_mul (t-s)) (by
      filter_upwards [he] with w hw
      simp only [Pi.sub_apply]
      rw [← hw]
      have hv := increment_energy e hr j (Y e s w) √(t-s)
      rw [Real.sq_sqrt (sub_nonneg.mpr ht)] at hv
      exact hv)
  rw [integral_sub' h.1 (X_l2 e j s).integrable_sq, h.2,integral_const_mul,
    integral_finsetSum _ hg] at hu
  refine hu.trans (le_of_eq (congrArg (fun c => (t-s)*c) ?_))
  exact Finset.sum_congr rfl fun i _ => (hi i).2

end RegularCapacity.GaussianPath
end
