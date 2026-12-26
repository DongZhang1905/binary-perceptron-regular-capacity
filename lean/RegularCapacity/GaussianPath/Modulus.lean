import RegularCapacity.GaussianPath.Secants

/-!
# Uniform approximation of adapted coordinate weights
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Spectral Endpoint
open scoped Real
variable {S : Set ℝ} {f : ℝ → ℝ}

/-- Arbitrarily small additive error and a fixed squared displacement cost. -/
def Modulus (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ S, ∀ y ∈ S, (f x - f y)^2 ≤ ε + C*(x-y)^2

theorem modulus_of_uniform (hu : UniformContinuousOn f S) {B : ℝ}
    (hb : ∀ x ∈ S, ‖f x‖ ≤ B) : Modulus S f := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨(B+B)^2/δ^2,by positivity,fun x hx y hy => ?_⟩
  rcases lt_or_ge (dist x y) δ with h|h
  · have hh := hd x hx y hy h
    have he := pow_le_pow_left₀ dist_nonneg hh.le 2
    rw [Real.dist_eq,sq_abs,Real.sq_sqrt hε.le] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (f x) (f y)).trans
    (add_le_add (hb _ hx) (hb _ hy))) 2
  rw [Real.norm_eq_abs,sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ hδ.le h 2
  rw [Real.dist_eq,sq_abs] at h₂
  refine h₁.trans (le_trans ?_ (le_add_of_nonneg_left hε.le))
  exact (le_of_eq (div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')).symm).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem compact_modulus (hc : Continuous f) (hk : HasCompactSupport f) :
    Modulus univ f := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  exact modulus_of_uniform (hk.uniformContinuous_of_continuous hc).uniformContinuousOn
    (fun x _ => hB x)

theorem column_modulus (hc : Continuous f) : Modulus (Icc (-1:ℝ) 1) f := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  exact modulus_of_uniform (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn) hB

theorem weighted_modulus (hd : RowAdmissible f) : Modulus univ (fun x => weight (f x)) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := compact_modulus hd.1 hd.2.1 ε hε
  refine ⟨C,hC,fun x hx y hy => ?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) (weight_change (hd.2.2 x) (hd.2.2 y)) 2
  rw [sq_abs,sq_abs] at hh
  exact hh.trans (h x hx y hy)

variable {ι : Type*} [Fintype ι] {n : ℝ} {u w : ι → ℝ}

theorem avg_diff_square (n : ℝ) (u w : ι → ℝ) :
    (avg n u - avg n w)^2 ≤ ((Fintype.card ι:ℝ)/n)*
      avg n (fun j => (u j-w j)^2) := by
  rw [← avg_sub]
  let g := fun j => u j-w j
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) g
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  rw [avg,avg,div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

theorem Modulus.estimate {ε C : ℝ} (hn : 0 < n) (hC : 0 ≤ C)
    (he : ∀ x ∈ S, ∀ y ∈ S, (f x - f y)^2 ≤ ε + C*(x-y)^2)
    (hu : ∀ i, u i ∈ S) (hw : ∀ i, w i ∈ S) {r : ℝ}
    (hr : avg n (fun j => (u j-w j)^2) ≤ r) :
    avg n (fun j => (f (u j)-f (w j))^2) ≤ (Fintype.card ι:ℝ)/n*ε + C*r := by
  have hh := avg_mono hn.le (fun i => he _ (hu i) _ (hw i))
  rw [avg_add,avg_const,avg_mul] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hr hC) _)

end RegularCapacity.GaussianPath
end

/-!
# Uniformly continuous observables under mean squared displacement
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Spectral Endpoint
open scoped Real
variable {S : Set ℝ} {f : ℝ → ℝ}

variable {I : Type*} {l : Filter I} {r g : I → ℝ} {a : ℝ}

/-- An upper bound with arbitrarily small limiting slack. -/
theorem small_slack (hg : ∀ i, 0 ≤ g i) (ha : 0 ≤ a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u, Tendsto u l (𝓝 (a*ε)) ∧ ∀ᶠ i in l, g i ≤ u i) :
    Tendsto g l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < a+1 := by positivity
  obtain ⟨u,hu,hg'⟩ := h (ε/(a+1)) (by positivity)
  have ht : a*(ε/(a+1)) < ε := by
    rw [← mul_div_assoc,div_lt_iff₀ hd]
    linarith only [hε]
  filter_upwards [hg',hu.eventually_lt_const ht] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hg i)]
  exact hi.trans_lt hi'

theorem vanishing_square (hg : Tendsto (fun i => (g i)^2) l (𝓝 0)) :
    Tendsto g l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hg.sqrt

variable {ι : I → Type*} [∀ i, Fintype (ι i)]
    {n : I → ℝ} {u w : ∀ i, ι i → ℝ}

theorem Modulus.transfer (hf : Modulus S f)
    (hn : ∀ i, 0 < n i) (ha : 0 ≤ a)
    (hc : Tendsto (fun i => (Fintype.card (ι i):ℝ)/n i) l (𝓝 a))
    (hu : ∀ i j, u i j ∈ S) (hw : ∀ i j, w i j ∈ S)
    (hr : Tendsto r l (𝓝 0))
    (hb : ∀ᶠ i in l, avg (n i) (fun j => (u i j-w i j)^2) ≤ r i) :
    Tendsto (fun i => avg (n i) (fun j => (f (u i j)-f (w i j))^2)) l (𝓝 0) := by
  refine small_slack (fun i => avg_nonneg (hn i).le (fun _ => sq_nonneg _)) ha ?_
  intro ε hε
  obtain ⟨C,hC,he⟩ := hf ε hε
  have ht := (hc.mul_const ε).add (hr.const_mul C)
  rw [mul_zero,add_zero] at ht
  exact ⟨_,ht,hb.mono fun i hi => estimate (hn i) hC he (hu i) (hw i) hi⟩

theorem Modulus.averages (hf : Modulus S f)
    (hn : ∀ i, 0 < n i) (ha : 0 ≤ a)
    (hc : Tendsto (fun i => (Fintype.card (ι i):ℝ)/n i) l (𝓝 a))
    (hu : ∀ i j, u i j ∈ S) (hw : ∀ i j, w i j ∈ S)
    (hr : Tendsto r l (𝓝 0))
    (hb : ∀ᶠ i in l, avg (n i) (fun j => (u i j-w i j)^2) ≤ r i) :
    Tendsto (fun i => avg (n i) (fun j => f (u i j)) -
      avg (n i) (fun j => f (w i j))) l (𝓝 0) := by
  have ht := hc.mul (hf.transfer hn ha hc hu hw hr hb)
  rw [mul_zero] at ht
  exact vanishing_square (squeeze_zero (fun _ => sq_nonneg _)
    (fun i => avg_diff_square _ _ _) ht)

end RegularCapacity.GaussianPath
end

/-!
# Oscillations for choices of different times in different coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}
variable {l : ℝ → ℝ}

theorem output_mem (j : Fin e.cols) (u : ℝ) (w : Sample e) : X e j u w ∈ Icc (-1:ℝ) 1 :=
  abs_le.mp (by simpa only [Real.norm_eq_abs,X] using bounded e u w j)

theorem row_move (hs : 0 ≤ s) (hr : t ≤ 1) {r : Fin e.rows → ℝ}
    (hu : ∀ i, r i ∈ Icc s t) (w : Sample e) :
    avg e.n (fun i => (rowValue e i (r i) w-rowValue e i s w)^2) ≤ combined e s t w := by
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_of_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_le_sum fun i _ => row_move_sq e i hs (hu i) hr w)) e.n_pos.le

theorem col_move_adaptive (hs : 0 ≤ s) (hr : t ≤ 1) (ht : s ≤ t) {r : Fin e.cols → ℝ}
    (hu : ∀ j, r j ∈ Icc s t) (w : Sample e) :
    avg e.n (fun j => (X e j (r j) w-X e j s w)^2) ≤ combined e s t w := by
  refine le_trans ?_ (within_block e hs hr hu (r := fun _ => s)
    (fun _ => left_mem_Icc.mpr ht) w)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) e.n_pos.le

def lTime (w : Sample e) (s t : ℝ) (l : ℝ → ℝ) (i : Fin e.rows) :=
  maxTime s t (fun u => (l (rowValue e i u w)-l (rowValue e i s w))^2)

theorem l_spec (w : Sample e) (ht : s ≤ t) (hl : Continuous l) (i : Fin e.rows) :
    lTime e w s t l i ∈ Icc s t ∧ ∀ u ∈ Icc s t,
      (l (rowValue e i u w)-l (rowValue e i s w))^2 ≤
      (l (rowValue e i (lTime e w s t l i) w)-l (rowValue e i s w))^2 := by
  have h := max_spec ht (((hl.comp (row_cont e i w)).sub
    (continuous_const (y := l (rowValue e i s w)))).pow 2)
  exact ⟨h.1,fun _ hx => h.2 hx⟩

def lVariation (w : Sample e) (s t : ℝ) (l : ℝ → ℝ) :=
  avg e.n (fun i => (l (rowValue e i (lTime e w s t l i) w)-l (rowValue e i s w))^2)

def rowMean (w : Sample e) (s : ℝ) (f : ℝ → ℝ) :=
  avg e.n (fun i => f (rowValue e i s w))

def colMean (w : Sample e) (s : ℝ) (f : ℝ → ℝ) :=
  avg e.n (fun j => f (X e j s w))

end RegularCapacity.GaussianPath
end

/-!
# Limits under the common oscillation event
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
variable {l d z : ℝ → ℝ}
variable (h : Synchronized a E ω K q p t) (hv : Covers v x)
variable (hc : Tendsto (fun r : ℕ × ℕ => cellSwing E ω r.1 (v r.1) r.2) refineLimit (𝓝 0))

def leftAt (E : ℕ → Experiment.{u}) (v : ℕ → ℕ) (r : ℕ × ℕ) :=
  times (E r.2) r.1 (v r.1)

def rightAt (E : ℕ → Experiment.{u}) (v : ℕ → ℕ) (r : ℕ × ℕ) :=
  times (E r.2) r.1 (v r.1+1)

include hv in
theorem Covers.bounds (E : ℕ → Experiment) (r : ℕ × ℕ) :
    0 ≤ leftAt E v r ∧ leftAt E v r ≤ rightAt E v r ∧ rightAt E v r ≤ 1 :=
  (times_partition (E r.2) r.1).bounds (hv.cell r.1)

include h in
theorem Synchronized.card :
    Tendsto (fun r : ℕ × ℕ => (Fintype.card (Fin (E r.2).rows):ℝ)/(E r.2).n)
      refineLimit (𝓝 a) := by
  simp only [Experiment.card_m]
  exact iterated_limit (g := fun _ => a) (.of_forall fun _ => h.regime.aspect) tendsto_const_nhds

include hv hc
include h in
theorem Synchronized.l_small (hl : Continuous l) (hk : HasCompactSupport l) :
    Tendsto (fun r : ℕ × ℕ => lVariation (E r.2) (ω r.2) (leftAt E v r) (rightAt E v r) l)
      refineLimit (𝓝 0) := by
  let u := fun (r : ℕ × ℕ) (i : Fin (E r.2).rows) => rowValue (E r.2) i
    (lTime (E r.2) (ω r.2) (leftAt E v r) (rightAt E v r) l i) (ω r.2)
  let w := fun (r : ℕ × ℕ) (i : Fin (E r.2).rows) => rowValue (E r.2) i (leftAt E v r) (ω r.2)
  apply (compact_modulus hl hk).transfer (u := u) (w := w)
    (fun r => (E r.2).n_pos) h.positive.le h.card
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hc
  refine .of_forall fun r => ?_
  obtain ⟨hs,ht,hr⟩ := hv.bounds E r
  exact row_move _ hs hr (fun i => (l_spec _ _ ht hl i).1) _

include h in
theorem Synchronized.d_small (hd : RowAdmissible d) :
    Tendsto (fun r : ℕ × ℕ => avg (E r.2).n (fun i => weight ((tested E ω v l d z r).d i)) -
        rowMean (E r.2) (ω r.2) (leftAt E v r) (fun y => weight (d y)))
      refineLimit (𝓝 0) := by
  let u := fun (r : ℕ × ℕ) (i : Fin (E r.2).rows) => rowValue (E r.2) i
    (dTime (E r.2) (ω r.2) (leftAt E v r) (rightAt E v r) d i) (ω r.2)
  let w := fun (r : ℕ × ℕ) (i : Fin (E r.2).rows) => rowValue (E r.2) i (leftAt E v r) (ω r.2)
  apply (weighted_modulus hd).averages (u := u) (w := w)
    (fun r => (E r.2).n_pos) h.positive.le h.card
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hc
  refine .of_forall fun r => ?_
  obtain ⟨hs,ht,hr⟩ := hv.bounds E r
  exact row_move _ hs hr (fun i => (d_spec _ _ ht hd.1 i).1) _

theorem z_small (hz : ColumnAdmissible z) :
    Tendsto (fun r : ℕ × ℕ => avg (E r.2).n (tested E ω v l d z r).z -
        colMean (E r.2) (ω r.2) (leftAt E v r) z)
      refineLimit (𝓝 0) := by
  let u := fun (r : ℕ × ℕ) (j : Fin (E r.2).cols) => X (E r.2) j
    (zTime (E r.2) (ω r.2) (leftAt E v r) (rightAt E v r) z j) (ω r.2)
  let w := fun (r : ℕ × ℕ) (j : Fin (E r.2).cols) => X (E r.2) j (leftAt E v r) (ω r.2)
  have ha : Tendsto (fun r : ℕ × ℕ => (Fintype.card (Fin (E r.2).cols):ℝ)/(E r.2).n)
      refineLimit (𝓝 1) := by
    simp only [Experiment.card_n,fun i => div_self (E i).n_pos.ne']
    exact tendsto_const_nhds
  apply (column_modulus hz.1).averages (u := u) (w := w)
    (fun r => (E r.2).n_pos) zero_le_one ha
    (fun _ _ => output_mem _ _ _ _) (fun _ _ => output_mem _ _ _ _) hc
  refine .of_forall fun r => ?_
  obtain ⟨hs,ht,hr⟩ := hv.bounds E r
  exact col_move_adaptive _ hs hr ht (fun j => (z_spec _ _ ht hz.1 j).1) _

end RegularCapacity.GaussianPath
end

/-!
# The cost of freezing a drift test at the start of the block
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}
variable {l : ℝ → ℝ}

def driftCell (w : Sample e) (s t : ℝ) (l : ℝ → ℝ) (i : Fin e.rows) :=
  ∫ u in Ioo s t, l (rowValue e i u w)*velocity e i u w

def driftFlow (w : Sample e) (s t : ℝ) (l : ℝ → ℝ) :=
  avg e.n (driftCell e w s t l)

def fixedFlow (w : Sample e) (s t : ℝ) (l : ℝ → ℝ) :=
  avg e.n (fun i => l (rowValue e i s w)*rowDrift e i s t w)

theorem speed_weight_int (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e)
    (hl : Continuous l) (hk : HasCompactSupport l) (i : Fin e.rows) :
    IntegrableOn (fun u => l (rowValue e i u w)*velocity e i u w) (Ioo s t) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hl
  exact ((velocity_int e i w).mono_set (Ito.relative hs hr)).bdd_mul
    (hl.comp (row_cont e i w)).aestronglyMeasurable (c := C) (.of_forall fun u => hC _)

theorem drift_cell_gap (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (w : Sample e)
    (hl : Continuous l) (hk : HasCompactSupport l) (i : Fin e.rows) (b : ℝ) :
    2*b*(l (rowValue e i s w)*rowDrift e i s t w - driftCell e w s t l i) ≤
    (t-s)*(l (rowValue e i (lTime e w s t l i) w)-l (rowValue e i s w))^2 +
      b^2*driftCharge e i s t w := by
  let m := volume.restrict (Ioo s t)
  let A := l (rowValue e i s w)
  let D := (l (rowValue e i (lTime e w s t l i) w)-A)^2
  let f := fun u => velocity e i u w
  let g := fun u => l (rowValue e i u w)*f u
  have hf : Integrable f m := (velocity_int e i w).mono_set (Ito.relative hs hr)
  have hg : Integrable g m := speed_weight_int e hs hr w hl hk i
  have hf' : Integrable (fun u => f u^2) m := (velocity_two e i s hr w).integrable_sq
  have U : Integrable (fun u => D) m := integrable_const _
  have H : (∫ u, 2*b*(A*f u-g u) ∂m) ≤ ∫ u, D+b^2*f u^2 ∂m := by
    apply integral_mono_ae (((hf.const_mul A).sub hg).const_mul (2*b))
      (U.add (hf'.const_mul (b^2)))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have he : (l (rowValue e i u w)-A)^2 ≤ D :=
      (l_spec e w ht hl i).2 u (Ioo_subset_Icc_self hu)
    dsimp only [g,Pi.sub_apply,Pi.add_apply]
    linarith only [he,sq_nonneg (l (rowValue e i u w)-A+b*f u)]
  rw [integral_const_mul,integral_sub (hf.const_mul A) hg,integral_const_mul,
    integral_add U (hf'.const_mul _),integral_const_mul,integral_const,smul_eq_mul] at H
  have hp : m.real univ = t-s := block_p e ht w l l l
  rw [hp] at H
  exact H

theorem drift_gap_total (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (w : Sample e)
    (hl : Continuous l) (hk : HasCompactSupport l) (b : ℝ) :
    2*b*(fixedFlow e w s t l - driftFlow e w s t l) ≤
    (t-s)*lVariation e w s t l + b^2*(colMass e s t w/e.n) := by
  have hh := avg_mono e.n_pos.le fun i => drift_cell_gap e hs ht hr w hl hk i b
  rw [avg_mul,avg_sub,avg_add,avg_mul,avg_mul] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (drift_charge_total e hs hr w) e.n_pos.le) (sq_nonneg b)) _)

end RegularCapacity.GaussianPath
end

/-!
# The drift error vanishes after division by the mesh width
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}
variable {l : ℝ → ℝ}

theorem scaled_test {u v m r b : ℝ} (hr : 0 < r) (hm : m ≤ 5*r)
    (h : 2*b*u ≤ r*v+b^2*m) : 2*b*(u/r) ≤ v+5*b^2 := by
  rw [← mul_div_assoc,div_le_iff₀ hr]
  linarith only [h,mul_le_mul_of_nonneg_left hm (sq_nonneg b)]

theorem drift_scaled (k j : ℕ) (w : Sample e) (hj : j < count k)
    (hc : clocksGood e k w) (hl : Continuous l) (hk : HasCompactSupport l) (b : ℝ) :
    let s := times e k j
    let t := times e k (j+1)
    2*b*((fixedFlow e w s t l - driftFlow e w s t l)/meshWidth k) ≤
      lVariation e w s t l + 5*b^2 := by
  intro s t
  obtain ⟨hs,ht,hr⟩ := (times_partition e k).bounds hj
  have hv : 0 ≤ lVariation e w s t l :=
    avg_nonneg e.n_pos.le fun _ => sq_nonneg _
  exact scaled_test (width_pos k) (trace_short e hc hj)
    ((drift_gap_total e hs ht hr w hl hk b).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (times_delta e k j).1 hv) _))

theorem quadratic_small {I : Type*} {L : Filter I} {f g : I → ℝ}
    (hg : Tendsto g L (𝓝 0))
    (h : ∀ b : ℝ, ∀ᶠ i in L, 2*b*f i ≤ g i+5*b^2) :
    Tendsto f L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hh : 0 < ε^2/5 := by positivity
  filter_upwards [h (ε/5),h (-ε/5),hg.eventually_lt_const hh] with i hp hn he
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hε.le
    linarith only [hn,he]
  · apply lt_of_mul_lt_mul_left _ hε.le
    linarith only [hp,he]

end RegularCapacity.GaussianPath
end

/-!
# Removal of drift freezing along covering cells
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
variable {l d z : ℝ → ℝ}
variable (h : Synchronized a E ω K q p t) (hv : Covers v x)
variable (hc : Tendsto (fun r : ℕ × ℕ => cellSwing E ω r.1 (v r.1) r.2) refineLimit (𝓝 0))

def cellRate (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (v : ℕ → ℕ)
    (F : ∀ e : Experiment.{u}, Sample e → ℝ → ℝ → ℝ) (r : ℕ × ℕ) :=
  F (E r.2) (ω r.2) (leftAt E v r) (rightAt E v r) / meshWidth r.1

include h hv hc in
theorem Synchronized.drift_small (hl : Continuous l) (hk : HasCompactSupport l) :
    Tendsto (fun r => cellRate E ω v (fun e w s t => fixedFlow e w s t l) r -
      cellRate E ω v (fun e w s t => driftFlow e w s t l) r) refineLimit (𝓝 0) := by
  apply quadratic_small (h.l_small hv hc hl hk)
  intro b
  apply eventually_curry_iff.mpr
  refine .of_forall fun k => ?_
  filter_upwards [h.clocks k] with i hi
  simp only [cellRate,← sub_div]
  exact drift_scaled (E i) k (v k) (ω i) (hv.cell k) hi hl hk b

end RegularCapacity.GaussianPath
end
