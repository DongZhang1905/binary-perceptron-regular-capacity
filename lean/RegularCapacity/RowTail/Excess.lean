import RegularCapacity.Color.Quantized
import RegularCapacity.Vendor.SLT.HansonWright

/-!
# Bounding the excess above a scale-dependent entry threshold
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}

def theta (σ : NNReal) := 1/(2*((σ:ℝ)+1)*Real.exp 1)
def slack := 2*Real.exp 1
def excess (σ : NNReal) (j : ℕ) (x : ℝ) := max (theta σ*x^2 - 4*j) 0

theorem theta_pos (σ : NNReal) : 0 < theta σ := by unfold theta;positivity
theorem slack_pos : 0 < slack := by unfold slack;positivity

theorem excess_cont (σ : NNReal) (j : ℕ) : Continuous (excess σ j) := by
  unfold excess;fun_prop

theorem excess_bound (σ : NNReal) (j : ℕ) (x : ℝ) :
    Real.exp (excess σ j x) ≤ 1 + Real.exp (theta σ*x^2)/(4:ℝ)^j := by
  unfold excess
  rcases le_total (theta σ*x^2 - 4*j) 0 with h|h
  · rw [max_eq_right h,Real.exp_zero];exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_left h,Real.exp_sub]
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (Color.exp_power j)).trans (le_add_of_nonneg_left zero_le_one)

variable [IsProbabilityMeasure μ]

theorem square_mgf (h : HasSubgaussianMGF X σ μ) :
    Integrable (fun ω => Real.exp (theta σ*(X ω)^2)) μ ∧
    (∫ ω, Real.exp (theta σ*(X ω)^2) ∂μ) ≤ slack := by
  have ht := theta_pos σ
  have hh : theta σ*((σ:ℝ)+1)*Real.exp 1 = 1/2 := by unfold theta;field_simp
  have hs : theta σ*((σ:ℝ)+1)*Real.exp 1 < 1 := by linarith
  have hp : 0 < (σ:ℝ)+1 := by positivity
  have hb : (σ:ℝ) ≤ (σ:ℝ)+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨HansonWright.integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le h ht.le hp hb hs,?_⟩
  refine (HansonWright.integral_exp_mul_sq_le_inv_of_hasSubgaussianMGF_of_le h ht.le hp hb hs).trans_eq ?_
  rw [hh,slack];ring

theorem excess_mgf (h : HasSubgaussianMGF X σ μ) (hm : Measurable X) (j : ℕ) :
    1 ≤ (∫ ω, Real.exp (excess σ j (X ω)) ∂μ) ∧
    (∫ ω, Real.exp (excess σ j (X ω)) ∂μ) ≤ Real.exp (slack/(4:ℝ)^j) := by
  obtain ⟨hi,he⟩ := square_mgf h
  have hu := (integrable_const (μ := μ) (1:ℝ)).add (hi.div_const ((4:ℝ)^j))
  have hl : Integrable (fun ω => Real.exp (excess σ j (X ω))) μ := by
    refine hu.mono' ((excess_cont σ j).measurable.comp hm).exp.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact excess_bound _ _ _
  constructor
  · have hh : ∀ ω, 1 ≤ Real.exp (excess σ j (X ω)) :=
      fun ω => Real.one_le_exp_iff.mpr (le_max_right _ _)
    simpa using integral_mono (integrable_const _) hl hh
  have hh := integral_mono hl hu (fun ω => excess_bound σ j (X ω))
  rw [integral_add' (integrable_const _) (hi.div_const _),integral_div] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  linarith only [hh,div_le_div_of_nonneg_right he (show (0:ℝ) ≤ 4^j by positivity),
    Real.add_one_le_exp (slack/(4:ℝ)^j)]

end RegularCapacity.RowTail
end

/-!
# Exponential moment for the sum of independent excesses
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}

def total (σ : NNReal) (j : ℕ) (x : Vec q) := ∑ l, excess σ j (x l)

theorem exp_total {X : Fin q → Ω → ℝ} (hx : iIndepFun X μ)
    (hg : ∀ l, HasSubgaussianMGF (X l) σ μ) (hm : ∀ l, Measurable (X l)) (j : ℕ) :
    Integrable (fun ω => Real.exp (total σ j (fun l => X l ω))) μ ∧
      (∫ ω, Real.exp (total σ j (fun l => X l ω)) ∂μ) ≤ Real.exp (slack * width q j) := by
  have : IsProbabilityMeasure μ := hx.isProbabilityMeasure
  have he : (∫ ω, Real.exp (total σ j (fun l => X l ω)) ∂μ) =
      ∏ l, ∫ ω, Real.exp (excess σ j (X l ω)) ∂μ := by
    simp only [total,Real.exp_sum]
    exact hx.integral_fun_prod_comp (f := fun _ x => Real.exp (excess σ j x))
      (fun l => (hm l).aemeasurable) (fun _ => (excess_cont σ j).measurable.exp.aestronglyMeasurable)
  have ht (l : Fin q) : 0 < ∫ ω, Real.exp (excess σ j (X l ω)) ∂μ :=
    zero_lt_one.trans_le (excess_mgf (hg l) (hm l) j).1
  constructor
  · by_contra hi
    rw [integral_undef hi] at he
    exact (Finset.prod_pos (s := Finset.univ) (fun l _ => ht l)).ne he
  rw [he,show slack*width q j = (q:ℝ)*(slack/4^j) by rw [width];ring,
    Real.exp_nat_mul]
  have hh : Real.exp (slack / 4^j)^q = ∏ _ : Fin q, Real.exp (slack / 4^j) := by simp
  rw [hh]
  exact Finset.prod_le_prod₀ (fun l _ => (ht l).le) (fun l _ => (excess_mgf (hg l) (hm l) j).2)

def threshold (q j : ℕ) :=
  (slack+12)*height j*width q j

end RegularCapacity.RowTail
end

/-!
# A simultaneous tail bound at all nonempty geometric scales
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}

theorem width_positive (q j : ℕ) : 0 ≤ width q j := by unfold width;positivity

theorem scale_cost (h : 1 ≤ width q j) :
    (q:ℝ) ≤ Real.exp (4*height j*width q j) := by
  have hw := width_positive q j
  have ht : (q:ℝ) = 4^j*width q j := by unfold width;field_simp
  calc
    _ = _ := ht
    _ ≤ Real.exp (4*(j:ℝ)) * Real.exp (width q j) :=
      mul_le_mul (exp_power j) (by linarith only [Real.add_one_le_exp (width q j)])
        hw (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp,height]
      linarith only [hw,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)]

theorem cancel_dimension (h : 1 ≤ width q j) :
    Real.exp (slack * width q j) * (q:ℝ)^3 ≤ Real.exp (threshold q j) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg q) (scale_cost h) 3)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,threshold]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (height_one j)
    (mul_nonneg slack_pos.le (width_positive q j))]

theorem total_tail {X : Fin q → Ω → ℝ} (hx : iIndepFun X μ)
    (hg : ∀ l, HasSubgaussianMGF (X l) σ μ) (hm : ∀ l, Measurable (X l))
    (hq : 0 < q) (h : 1 ≤ width q j) :
    risk μ (fun ω => total σ j (fun l => X l ω) ≤ threshold q j) ≤ 1/(q:ℝ)^3 := by
  have : IsProbabilityMeasure μ := hx.isProbabilityMeasure
  obtain ⟨hi,he⟩ := exp_total hx hg hm j
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi (Real.exp (threshold q j))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (threshold q j))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ((ht.trans he).trans ?_)
  · refine measureReal_mono ?_
    intro ω hw
    exact Real.exp_le_exp.mpr (lt_of_not_ge hw).le
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact cancel_dimension h

end RegularCapacity.RowTail
end

/-!
# One event covering every row and every subset size
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}

def Event (σ : NNReal) (A : Extension.Mat p q) :=
  ∀ i j, 1 ≤ width q j → total σ j (A i) ≤ threshold q j

theorem index_lt (h : 1 ≤ width q j) : j < q := by
  have he : (j:ℝ)+1 ≤ q := (height_le j).trans ((one_le_div (by positivity)).mp h)
  exact_mod_cast (show (j:ℝ) < q by linarith)

theorem coordinate_meas (h : SmallBall.Design μ A σ) (i : Fin p) (j : Fin q) :
    Measurable (fun ω => A ω i j) :=
  (continuous_id.matrix_elem i j).measurable.comp h.entries.meas

theorem risk_one (h : SmallBall.Design μ A σ) (hq : 0 < q) (i : Fin p) (j : ℕ) :
    risk μ (fun ω => 1 ≤ width q j → total σ j (A ω i) ≤ threshold q j) ≤ 1/(q:ℝ)^3 := by
  have hi : iIndepFun (fun l ω => A ω i l) μ :=
    h.entries.indep.precomp (g := fun l => (i,l)) (fun _ _ he => congrArg Prod.snd he)
  have := hi.isProbabilityMeasure
  by_cases he : 1 ≤ width q j
  · exact risk_transfer (total_tail hi (h.mgf i) (coordinate_meas h i) hq he) fun _ hh _ => hh
  simp [risk,he]

theorem finite [IsProbabilityMeasure μ] (h : SmallBall.Design μ A σ) (hq : 0 < q)
    (hp : (p:ℝ) ≤ B*q) : risk μ (fun ω => Event σ (A ω)) ≤ B/q := by
  have he := risk_all (P := fun i ω => ∀ j : Fin q, 1 ≤ width q j →
    total σ j (A ω i) ≤ threshold q j)
    (fun i => risk_all (fun j : Fin q => risk_one h hq i j))
  rw [Fintype.card_fin,Fintype.card_fin] at he
  refine risk_transfer (he.trans ?_) (fun ω hh i j hj => hh i ⟨j,index_lt hj⟩ hj)
  field_simp
  simpa only [mul_comm] using hp

end RegularCapacity.RowTail
end
