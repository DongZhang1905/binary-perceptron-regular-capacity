import RegularCapacity.FlowLP.Path
import RegularCapacity.Mesh.Mixing

/-!
# Evaluating a feasible table sequence on its simulated states
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {D : ℝ → κ} {p q v : ι → ℝ} {w : Table ι κ} {e : ℝ} {F : ι × (ℝ × ℝ) → ι}
variable {n i j : ℕ} {l : Fin n} {X : Input n → ι}
variable {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ} {S : ℕ → Input n → ι}
  {x₀ : ι} {r : ℕ}

variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ] in
theorem Realizes.test (h : Realizes D v x₀ e r P W S) (hi : i ≤ n) (f : ι → ℝ) :
    (∫ s, f (S i s) ∂iid n) = ∑ x, P i x * f x := by
  rw [expectation (h.before i hi).1,h.law i hi]

theorem Realizes.payout (h : Realizes D v x₀ e r P W S) (hd : Measurable D)
    (l : Fin n) (f : ι → κ → ι → ℝ) :
    (∫ s, f (S l.val s) (D (shock l s)) (S (l.val+1) s) ∂iid n) = pay (W l) f := by
  have he := mean (μ := iid n) (h.before l.val l.isLt.le).1
    (hd.comp (shock_law l).measurable) (h.before _ l.isLt).1 f
  rw [h.cell l] at he
  exact he

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ] in
theorem Realizes.err (h : Realizes D v x₀ e r P W S) (hi : i ≤ n) (hr : r ≤ i) :
    ∀ᵐ s ∂iid n, |forecast (v ∘ S n) i s - v (S i s)| ≤ (n - (i : ℝ))*e := by
  exact total_error (Z := fun j => v ∘ S j)
    (fun j hj => int_finite (h.before j hj).1 v) ((h.before n le_rfl).value v) h.drift hi hr

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ] in
theorem Realizes.err_uniform (h : Realizes D v x₀ e r P W S) (he : 0 ≤ e) (hi : i ≤ n)
    (hr : r ≤ i) : ∀ᵐ s ∂iid n, |forecast (v ∘ S n) i s - v (S i s)| ≤ n*e :=
  (h.err hi hr).mono fun _ hs => hs.trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) he)

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
    [DecidableEq ι] [MeasurableSingletonClass ι] in
theorem Realizes.terminal (h : Realizes D v x₀ e r P W S) {p : ι → Prop}
    (hp : ∀ x, 0 < P n x → p x) : ∀ᵐ s ∂iid n, p (S n s) := by
  filter_upwards [ae_positive (μ := iid n) (S n)] with s hs
  rw [h.law n le_rfl] at hs
  exact hp _ hs

end RegularCapacity.FlowLP
end

/-!
# Moving the column correlations and second moments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Connector Mesh
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y G B : Ω → ℝ} {δ ε : ℝ} {ι κ : Type}
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
  {D : ℝ → κ} {a : κ → ℝ} {v : ι → ℝ} {M N : Law}

structure Quant (D : ℝ → κ) (a : κ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  meas : Measurable D
  error : (∫ x, (x - a (D x))^2 ∂normal) ≤ δ^2

theorem first_moment (hd : 0 < δ) (hx : Integrable X μ)
    (hi : Integrable (fun ω => X ω^2) μ) (h : (∫ ω, X ω^2 ∂μ) ≤ δ^2) :
    (∫ ω, |X ω| ∂μ) ≤ δ := by
  have hh : (∫ ω, 2*δ*|X ω| ∂μ) ≤ ∫ ω, X ω^2+δ^2 ∂μ := by
    refine integral_mono (hx.abs.const_mul _) (hi.add (integrable_const _)) fun ω => ?_
    linarith only [sq_nonneg (|X ω| - δ),sq_abs (X ω)]
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,probReal_univ,
    one_smul] at hh
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh,h]

theorem Quant.first (h : Quant D a δ) (hg : MeasurePreserving G μ normal) :
    (∫ ω, |G ω-a (D (G ω))| ∂μ) ≤ δ := by
  have hx : Integrable (fun ω => a (D (G ω))) μ := int_finite (h.meas.comp hg.measurable) a
  have hy : Integrable G μ := (hg.integrable_comp measurable_id.aestronglyMeasurable).2 Smoothing.first
  have hi : MemLp (fun ω => a (D (G ω))) 2 μ := by
    rw [memLp_two_iff_integrable_sq hx.aestronglyMeasurable]
    exact int_finite (h.meas.comp hg.measurable) (fun i => a i^2)
  have hj : MemLp G 2 μ := Smoothing.square.comp_measurePreserving hg
  refine first_moment h.pos (hy.sub hx) (hj.sub hi).integrable_sq ?_
  have hf : Measurable (fun x => (x-a (D x))^2) :=
    (measurable_id.sub ((measurable_of_countable a).comp h.meas)).pow_const _
  exact (Polarization.pull hg hf.aestronglyMeasurable).le.trans h.error

omit [IsProbabilityMeasure μ] in
theorem normal_first (hg : MeasurePreserving G μ normal) :
    (∫ ω, |G ω| ∂μ) ≤ 1 := by
  refine (Polarization.pull hg (g := fun x => |x|)
    measurable_id.abs.aestronglyMeasurable).le.trans ?_
  exact first_moment zero_lt_one Smoothing.first Smoothing.square.integrable_sq
    (by simpa using Smoothing.second.le)

theorem moved (hx : Bounded μ X) (hy : Bounded μ Y)
    (hd : ∀ᵐ ω ∂μ, |X ω-Y ω| ≤ ε) :
    |(∫ ω, X ω^2 ∂μ) - (∫ ω, Y ω^2 ∂μ)| ≤ 2*ε := by
  have hi : Integrable (fun ω => X ω ^ 2) μ := by simpa only [sq] using Midpoint.mul_int hx hx
  have hj : Integrable (fun ω => Y ω ^ 2) μ := by simpa only [sq] using Midpoint.mul_int hy hy
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  have hb : ∀ᵐ ω ∂μ, ‖X ω^2-Y ω^2‖ ≤ 2*ε := by
    filter_upwards [hx.bound,hy.bound,hd] with ω hω hw he
    rw [Real.norm_eq_abs,sq_sub_sq,abs_mul]
    have hs : |X ω+Y ω| ≤ 2 := (abs_add_le _ _).trans
      ((add_le_add hω hw).trans_eq (by norm_num))
    nlinarith only [mul_le_mul hs he (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  simpa using norm_integral_le_of_norm_le_const hb

end RegularCapacity.FlowLP
end

/-!
# Quantization of signed column correlations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Connector Mesh
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y G B : Ω → ℝ} {δ ε : ℝ} {ι κ : Type}
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
  {D : ℝ → κ} {a : κ → ℝ} {v : ι → ℝ} {M N : Law}

theorem correlation (h : Quant D a δ) (hg : MeasurePreserving G μ normal)
    (hx : Bounded μ X) (hy : Bounded μ Y) (he : 0 ≤ ε)
    (hs : ∀ᵐ ω ∂μ, |X ω-Y ω| ≤ ε) :
    |Cov μ G X - (∫ ω, a (D (G ω)) * Y ω ∂μ)| ≤ ε+δ := by
  let Z := fun ω => a (D (G ω))
  have hi : Integrable G μ := (hg.integrable_comp measurable_id.aestronglyMeasurable).2 Smoothing.first
  have hj : Integrable Z μ := int_finite (h.meas.comp hg.measurable) a
  have hk := hi.mul_bdd hx.measurable.aestronglyMeasurable hx.bound
  have hl := hj.mul_bdd hy.measurable.aestronglyMeasurable hy.bound
  have hw : ∀ᵐ ω ∂μ, |G ω*X ω-Z ω*Y ω| ≤ ε*|G ω|+|G ω-Z ω| := by
    filter_upwards [hy.bound,hs] with ω hw hs'
    rw [show G ω*X ω-Z ω*Y ω = (X ω-Y ω)*G ω+(G ω-Z ω)*Y ω by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hs' (abs_nonneg _))
      (mul_le_of_le_one_right (abs_nonneg _) hw)
  have ht := integral_mono_ae (hk.sub hl).abs ((hi.abs.const_mul ε).add (hi.sub hj).abs) hw
  rw [integral_add' (hi.abs.const_mul _) (hi.sub hj).abs,integral_const_mul] at ht
  have hb := mul_le_of_le_one_right he (normal_first hg)
  unfold Cov
  erw [← integral_sub hk hl]
  exact abs_integral_le_integral_abs.trans (ht.trans (add_le_add hb (h.first hg)))

theorem max_move {u w d : ℝ} (h : |u-w| ≤ d) :
    |max u 0 - max w 0| ≤ d := by
  rcases abs_le.mp h with ⟨hl,hu⟩
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [neg_le_sub_iff_le_add]
    apply max_le
    · linarith only [hl,le_max_left u 0]
    · linarith only [hl,hu,le_max_right u 0]
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [hu,le_max_left w 0]) (by linarith only [hl,hu,le_max_right w 0])

end RegularCapacity.FlowLP
end
