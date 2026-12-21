import RegularCapacity.Spectral.RowIntegral
import RegularCapacity.GaussianPath.Kernel
import RegularCapacity.Step.Contract

/-!
# Matrix coordinates, row drift and row diffusion
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

def rowValue (s : ℝ) (w : Sample e) := ((Y e s w) *ᵥ output e s w) i
def rowDrift (s t : ℝ) (w : Sample e) :=
  integratedDrift (volume.restrict (Ioo s t)) e.n (V e w) i
def rowMartingale (s t : ℝ) := rowValue e i t - rowValue e i s - rowDrift e i s t
def rowKernel (s : ℝ) (q : Index e) (w : Sample e) :=
  (Y e s w * V e w s + noiseMatrix (ι := Fin e.rows) e.n (output e s w)) i q

theorem row_value (s : ℝ) :
    rowValue e i s = contract (fun j => prodValue e j (i,j) s) := by
  ext w
  rw [contract_apply]
  simp only [rowValue,mulVec,dotProduct,Fintype.card_fin,prodValue,Pi.mul_apply,raw,rawCoord,
    X,Finset.mul_sum]
  have hn := (Real.sqrt_pos.2 e.n_pos).ne'
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (√e.n)⁻¹ * (√e.n * _ * _)
  rw [mul_assoc,inv_mul_cancel_left₀ hn]

theorem row_drift (s : ℝ) (hr : t ≤ 1) :
    rowDrift e i s t = contract (fun j => elapsed e j (i,j) s t) := by
  ext w
  have hi (j) (_ : j ∈ Finset.univ) :
      Integrable (fun u => V e w u j (i,j)) (volume.restrict (Ioo s t)) :=
    (U_time e j (i,j) hr s w).integrable one_le_two
  rw [contract_apply,rowDrift,integratedDrift,integral_const_mul,integral_finsetSum _ hi,
    Fintype.card_fin]
  rfl

theorem row_martingale (s : ℝ) (hr : t ≤ 1) :
    rowMartingale e i s t = contract (fun j => compensated e j (i,j) s t) := by
  rw [rowMartingale,row_value,row_value,row_drift e i s hr,contract_sub,contract_sub]
  rfl

theorem row_kernel (s : ℝ) (q : Index e) :
    rowKernel e i s q = contract (fun j => prodKernel e j (i,j) s q) := by
  ext w
  rw [contract_apply]
  rcases q with ⟨a,b⟩
  simp only [rowKernel,Matrix.add_apply,Matrix.mul_apply,noiseMatrix,of_apply,prodKernel,raw,
    rawCoord,Pi.add_apply,Pi.mul_apply,Fintype.card_fin,Finset.sum_add_distrib,mul_add,Prod.mk.injEq]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (√e.n)⁻¹ * (√e.n * _ * _)
    rw [mul_assoc,inv_mul_cancel_left₀ (Real.sqrt_pos.2 e.n_pos).ne']
    rfl
  · by_cases h : i = a
    · subst a
      simp [ite_apply,X,Experiment.n,div_eq_mul_inv,mul_comm]
    · simp [h,Ne.symm h]

end RegularCapacity.GaussianPath
end

/-!
# Deterministic partitions for the row martingale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

theorem prodNoise_l2 (j : Fin e.cols) (p : Index e) (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    MemLp (prodNoise e j p s t) 2 (law e) := by
  have hv := prod_l2 e j p hs ht hu
  rw [prod_identity] at hv
  have he := (((prodValue_l2 e j p t).sub (prodValue_l2 e j p s)).sub hv).sub
    (drift_l2 e j p hu t)
  simpa only [sub_sub_cancel,add_sub_cancel_right] using he

def rowSum (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, pulse (rowKernel e i (τ k)) (dW e (τ k) (τ (k+1)))

theorem row_sum_eq (τ : ℕ → ℝ) (n : ℕ) :
    rowSum e i τ n = contract (fun j => noiseSum e j (i,j) τ n) := by
  have hv (u v : ℝ) : pulse (rowKernel e i u) (dW e u v) =
      contract (fun j => prodNoise e j (i,j) u v) := by
    have he := funext (row_kernel e i u)
    rw [he,contract_pulse (fun j => prodKernel e j (i,j) u)]
    simp only [kernel_pulse]
  unfold rowSum noiseSum
  simp only [hv]
  exact contract_sum _ (fun k j => prodNoise e j (i,j) (τ k) (τ (k+1)))

theorem noiseSum_l2 (j : Fin e.cols) (p : Index e) (h : Mesh τ n r) :
    MemLp (noiseSum e j p τ n) 2 (law e) :=
  memLp_finsetSum' _ (fun k hk => prodNoise_l2 e j p (h.nonnegative k)
    (h.order k) (h.intervals k (Finset.mem_range.mp hk)).1)

theorem rowSum_l2 (h : Mesh τ n r) : MemLp (rowSum e i τ n) 2 (law e) := by
  rw [row_sum_eq]
  exact contract_l2 fun j => noiseSum_l2 e j (i,j) h

theorem row_l2 (s : ℝ) (hr : t ≤ 1) : MemLp (rowMartingale e i s t) 2 (law e) := by
  rw [row_martingale e i s hr]
  exact contract_l2 fun j => compensation_l2 e j (i,j) s hr

def rowEstimate (r : ℝ) := e.n * (2 * (r * (prodConstant e + e.L^2) + r^2 * e.L^2))

theorem row_sum_bound (h : Mesh τ n (r^2)) (hr : 0 < r) :
    second (law e) (rowMartingale e i (τ 0) (τ n) - rowSum e i τ n) ≤ rowEstimate e r := by
  rw [row_martingale e i _ h.last,row_sum_eq,contract_sub]
  refine (contract_second fun j => (compensation_l2 e j (i,j) (τ 0) h.last).sub
    (noiseSum_l2 e j (i,j) h)).trans ?_
  refine (Finset.sum_le_sum (fun j _ => compensated_sum e j (i,j) h hr)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end RegularCapacity.GaussianPath
end

/-!
# Predictability and convergence of the matrix coefficients
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

variable (q : Index e)

theorem rowKernel_known (hs : 0 ≤ s) (hu : s < 1) :
    StronglyMeasurable[info e s] (rowKernel e i s q) := by
  rw [row_kernel,contract]
  exact (Finset.stronglyMeasurable_sum _ (fun j _ => kernel_known e j (i,j) q hs hu)).const_smul _

theorem rowKernel_l2 (hu : s < 1) : MemLp (rowKernel e i s q) 2 (law e) := by
  rw [row_kernel]
  exact contract_l2 fun j => kernel_l2 e j (i,j) q hu

theorem rowKernel_joint : Measurable (fun z : ℝ × Sample e => rowKernel e i z.1 q z.2) := by
  simp only [row_kernel,contract_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ => kernel_joint e j (i,j) q)

def rowGap (s t : ℝ) := second (law e) (rowKernel e i t q - rowKernel e i s q)

theorem row_gap (hu : s < 1) (hv : t < 1) :
    rowGap e i q s t ≤ ∑ j, kernelGap e j (i,j) q s t := by
  rw [rowGap,row_kernel,row_kernel,contract_sub]
  exact contract_second fun j => (kernel_l2 e j (i,j) q hv).sub (kernel_l2 e j (i,j) q hu)

theorem row_gap_meas (s : ℝ) : Measurable (rowGap e i q s) := by
  have hm : Measurable (fun z : ℝ × Sample e => (s,z.2)) := measurable_const.prodMk measurable_snd
  have hv := rowKernel_joint e i q
  have hh := Bridge.meas_marginal (law e) ((hv.sub (hv.comp hm)).pow_const (2 : ℕ))
  unfold Bridge.marginal at hh
  change Measurable (fun t => rowGap e i q s t)
  simpa only [rowGap,second,Function.comp_def,Pi.sub_apply] using hh

theorem row_interval (hs : 0 ≤ s) (hu : s < 1) (hr : t ≤ 1) :
    IntegrableOn (rowGap e i q s) (Ioo s t) ∧
    (∫ u in Ioo s t, rowGap e i q s u) ≤ ∑ j, ∫ u in Ioo s t, kernelGap e j (i,j) q s u := by
  have hi (j) (_ : j ∈ Finset.univ) := kernel_gap_int e j (i,j) q hs hr
  have hb : rowGap e i q s ≤ᵐ[volume.restrict (Ioo s t)]
      (fun u => ∑ j, kernelGap e j (i,j) q s u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hv
    exact row_gap e i q hu (hv.2.trans_le hr)
  have hf : IntegrableOn (rowGap e i q s) (Ioo s t) := by
    refine (integrable_finsetSum _ hi).mono' (row_gap_meas e i q s).aestronglyMeasurable ?_
    filter_upwards [hb] with u hv
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rowGap e i q s u from second_nonneg _)]
  rw [← integral_finsetSum _ hi]
  exact ⟨hf,integral_mono_ae hf (integrable_finsetSum _ hi) hb⟩

def rowError (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, ∫ u in Ioo (τ k) (τ (k+1)), rowGap e i q (τ k) u

theorem row_error_bound (h : Mesh τ n (r^2)) (hr : 0 < r) (hl : r ≤ 1) :
    rowError e i q τ n ≤ e.n * (r * (kernelConstant e + 2*e.L^2)) := by
  have hi (k : ℕ) (hk : k ∈ Finset.range n) := (row_interval e i q (h.nonnegative k)
    (h.intervals k (Finset.mem_range.mp hk)).1 (h.end_le (Finset.mem_range.mp hk))).2
  refine (Finset.sum_le_sum hi).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j _ => kernel_sum e j (i,j) q h hr hl)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

end RegularCapacity.GaussianPath
end

/-!
# The row product rule in the L² definition of the stochastic integral
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

/-- The integrand is fixed by the matrix formula in `rowKernel`.
Both limits concern a single experiment, before sending its dimension to infinity. -/
def RowFormula (s t : ℝ) (u : ℕ → ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  (∀ k, u k 0 = s) ∧ (∀ k, u k (N k) = t) ∧
  Tendsto (fun k => ∑ q, rowError e i q (u k) (N k)) atTop (𝓝 0) ∧
  Tendsto (fun k => second (law e) (rowMartingale e i s t - rowSum e i (u k) (N k))) atTop (𝓝 0)

theorem row_formula {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (hm : ∀ k, Mesh (u k) (N k) ((d k)^2)) (ha : ∀ k, u k 0 = s)
    (hb : ∀ k, u k (N k) = t) (hp : ∀ k, 0 < d k) (hl : ∀ k, d k ≤ 1)
    (hd : Tendsto d atTop (𝓝 0)) : RowFormula e i s t u N := by
  refine ⟨ha,hb,?_,?_⟩
  · have hv := (hd.mul_const (kernelConstant e + 2*e.L^2)).const_mul e.n
    rw [zero_mul,mul_zero] at hv
    have hi (q : Index e) (_ : q ∈ Finset.univ) :
        Tendsto (fun k => rowError e i q (u k) (N k)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => second_nonneg _)
        (fun k => row_error_bound e i q (hm k) (hp k) (hl k)) hv
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hi
  · have hv := (((hd.mul_const (prodConstant e + e.L^2)).add
      ((hd.pow 2).mul_const (e.L^2))).const_mul 2).const_mul e.n
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,mul_zero] at hv
    apply squeeze_zero (fun _ => second_nonneg _) _ hv
    intro k
    simpa only [ha,hb,rowEstimate] using row_sum_bound e i (hm k) (hp k)

def subgrid (s t : ℝ) (n k : ℕ) := s + grid (t-s) n k

theorem subgrid_mesh (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) (n : ℕ) :
    Mesh (subgrid s t n) (n+1) ((√(accuracy n))^2) := by
  have h := grid_mesh (show t-s ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.2 ht,(sub_le_self _ hs).trans hr⟩) n
  rw [Real.sq_sqrt (accuracy_pos n).le]
  refine ⟨by simpa [subgrid,grid] using hs,fun k j hk => add_le_add le_rfl (h.mono hk),
    by simpa [subgrid,grid_end] using hr,(accuracy_pos _).le,?_⟩
  intro k hk
  have hi := (h.intervals k hk).2
  constructor
  · rcases ht.eq_or_lt with he|he
    · subst t
      simpa [subgrid,grid] using hu
    have hv := mul_lt_mul_of_pos_right (show (k:ℝ) < ↑(n+1 : ℕ) by exact_mod_cast hk)
      (show 0 < (t-s)/((n:ℝ)+1) by have := sub_pos.2 he; positivity)
    change grid (t-s) n k < grid (t-s) n (n+1) at hv
    rw [grid_end] at hv
    unfold subgrid
    linarith
  · simpa only [subgrid,add_sub_add_left_eq_sub] using hi

theorem row_formula_uniform (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    RowFormula e i s t (subgrid s t) (fun n => n+1) := by
  have hd : Tendsto (fun n => √(accuracy n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using accuracy_zero.sqrt
  refine row_formula e i (subgrid_mesh hs ht hr hu) (by simp [subgrid,grid])
    (by simp [subgrid,grid_end]) (fun n => Real.sqrt_pos.2 (accuracy_pos n)) ?_ hd
  intro k
  rw [Real.sqrt_le_one,accuracy]
  exact div_le_self zero_le_one (by simp)

end RegularCapacity.GaussianPath
end
