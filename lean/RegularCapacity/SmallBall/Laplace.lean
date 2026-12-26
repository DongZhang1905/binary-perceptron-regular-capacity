import RegularCapacity.Repair.Quantize
import RegularCapacity.Gaussian.EntriesMGF
import RegularCapacity.Spectral.Independence

/-!
# A lower-tail transform from variance and a subgaussian MGF
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

def test (r : ℝ) := Real.exp (-|r|)

theorem test_bounds (r : ℝ) : 0 < test r ∧ test r ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩

theorem exp_abs (r : ℝ) : Real.exp |r| ≤ Real.exp r + Real.exp (-r) := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h];exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem small_value (r : ℝ) (hr : |r| ≤ R) :
    r^2 ≤ R*(1+R)*(1-test r) := by
  have h : |r| ≤ (1+|r|)*(1-test r) := by
    have hp := Real.add_one_le_exp |r|
    have h₁ : (1+|r|)*test r ≤ 1 := by
      rw [test,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith
    linarith
  have hn := (abs_nonneg _).trans hr
  calc
    _ = |r| *|r| := by rw [← sq,sq_abs]
    _ ≤ R*((1+|r|)*(1-test r)) := mul_le_mul hr h (abs_nonneg _) hn
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hn)
        (sub_nonneg.mpr (test_bounds _).2)

theorem truncate (hr : 0 < R) (r : ℝ) :
    r^2 ≤ R*(1+R)*(1-test r) + (6/R)*(Real.exp r + Real.exp (-r)) := by
  rcases le_total |r| R with h|h
  · exact (small_value r h).trans (le_add_of_nonneg_right (by positivity))
  have hh := Real.pow_div_factorial_le_exp |r| (abs_nonneg r) 3
  norm_num [Nat.factorial] at hh
  have h₀ := mul_nonneg (show 0 ≤ R*(1+R) by positivity) (sub_nonneg.mpr (test_bounds r).2)
  apply le_add_of_nonneg_of_le h₀
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  rw [← sq_abs r] at hs ⊢
  linarith only [hs,hh,exp_abs r]

def cut (σ : NNReal) : ℝ := 96*Real.exp ((σ:ℝ)/2)
def rate (σ : NNReal) : ℝ := 1/(32*(cut σ*(1+cut σ)))

theorem cut_pos (σ : NNReal) : 0 < cut σ := by unfold cut;positivity
theorem rate_pos (σ : NNReal) : 0 < rate σ := by unfold rate cut;positivity

end RegularCapacity.SmallBall
end

/-!
# Uniform transform gap at a fixed test vector
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

theorem test_meas : Measurable test := (measurable_id.abs.neg).exp

theorem test_int (hm : Measurable X) : Integrable (fun ω => test (X ω)) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (test_meas.comp hm).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_pos (test_bounds _).1];exact (test_bounds _).2

omit [IsProbabilityMeasure μ] in
theorem moment (hx : HasSubgaussianMGF X σ μ) :
    Integrable (fun ω => Real.exp (X ω) + Real.exp (-X ω)) μ ∧
    (∫ ω, Real.exp (X ω) + Real.exp (-X ω) ∂μ) ≤ 2*Real.exp ((σ:ℝ)/2) := by
  have hp : Integrable (fun ω => Real.exp (X ω)) μ := by
    simpa only [one_mul] using hx.integrable_exp_mul 1
  have hn : Integrable (fun ω => Real.exp (-X ω)) μ := by
    simpa only [neg_one_mul] using hx.integrable_exp_mul (-1)
  refine ⟨hp.add hn,?_⟩
  rw [integral_add hp hn,two_mul]
  apply add_le_add
  · simpa [mgf] using hx.mgf_le 1
  simpa [mgf] using hx.mgf_le (-1)

theorem drop (hm : Measurable X) (hx : HasSubgaussianMGF X σ μ)
    (hi : Integrable (fun ω => (X ω)^2) μ) (hv : 1/4 ≤ ∫ ω, (X ω)^2 ∂μ) :
    (∫ ω, test (X ω) ∂μ) ≤ Real.exp (-4*rate σ) := by
  have hr := cut_pos σ
  obtain ⟨ha,hb⟩ := moment hx
  have hc := (integrable_const (μ := μ) (1:ℝ)).sub (test_int hm)
  have h := hv.trans (integral_mono hi
    ((hc.const_mul (cut σ*(1+cut σ))).add (ha.const_mul (6/cut σ)))
    (fun ω => truncate hr (X ω)))
  rw [integral_add' (hc.const_mul _) (ha.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub' (integrable_const _) (test_int hm)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have hu := mul_le_mul_of_nonneg_left hb (show 0 ≤ 6/cut σ by positivity)
  rw [show (6/cut σ)*(2*Real.exp ((σ:ℝ)/2)) = 1/8 by unfold cut;field_simp;ring] at hu
  apply le_trans _ (Real.add_one_le_exp _)
  unfold rate
  field_simp
  linarith only [h,hu]

end RegularCapacity.SmallBall
end

/-!
# Second moments and moment generating functions for column tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

/-- Entries of the unscaled design. -/
structure Design (μ : Measure Ω) (A : Ω → Extension.Mat p q) (σ : NNReal) : Prop where
  entries : IndependentEntries μ A
  mgf : ∀ i j, HasSubgaussianMGF (fun ω => A ω i j) σ μ
  mean : ∀ i j, (∫ ω, A ω i j ∂μ) = 0
  unit : ∀ i j, (∫ ω, (A ω i j)^2 ∂μ) = 1

def line (u : Vec p) (x : Vec p) := u ⬝ᵥ x
def proj (u : Vec p) (j : Fin q) (A : Extension.Mat p q) := line u (Aᵀ j)

theorem proj_cont (u : Vec p) (j : Fin q) : Continuous (proj u j) := by
  unfold proj line dotProduct
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_id.matrix_elem i j)

theorem Design.mem (h : Design μ A σ) (i : Fin p) (j : Fin q) :
    MemLp (fun ω => A ω i j) 2 μ := by simpa using (h.mgf i j).memLp 2

theorem Design.cross (h : Design μ A σ) (i l : Fin p) (j : Fin q) :
    (∫ ω, A ω i j*A ω l j ∂μ) = if i = l then 1 else 0 := by
  split
  · subst l;simpa only [sq] using h.unit i j
  next hn =>
    have hx : (i,j) ≠ (l,j) := fun he => hn (congrArg Prod.fst he)
    have ht := (h.entries.indep.indepFun hx).integral_mul_eq_mul_integral
      (h.mem i j).aestronglyMeasurable (h.mem l j).aestronglyMeasurable
    simp only [h.mean,zero_mul] at ht
    exact ht

theorem Design.isotropy (h : Design μ A σ) (u : Vec p) (j : Fin q) :
    (∫ ω, (proj u j (A ω))^2 ∂μ) = energy u := by
  have hi (i l : Fin p) : Integrable (fun ω => (u i*u l)*(A ω i j*A ω l j)) μ :=
    ((h.mem i j).integrable_mul (h.mem l j)).const_mul _
  have ht (ω : Ω) : (proj u j (A ω))^2 =
      ∑ i, ∑ l, (u i*u l)*(A ω i j*A ω l j) := by
    simp only [proj,line,dotProduct,transpose_apply,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [ht]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hi i l]
  unfold energy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => hi i l]
  simp [integral_const_mul,h.cross,mul_ite,sq]

theorem Design.linear (h : Design μ A σ) (hu : energy u ≤ 1) (j : Fin q) :
    HasSubgaussianMGF (fun ω => proj u j (A ω)) σ μ :=
  Gaussian.weighted_sum (h.entries.indep.precomp
    (g := fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)) (fun i => h.mgf i j) hu

end RegularCapacity.SmallBall
end

/-!
# Product bound by deleting one column at a time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

def joint (u : Vec p) (s : Finset (Fin q)) (A : Extension.Mat p q) :=
  ∏ j ∈ s, test (proj u j A)

theorem joint_meas (u : Vec p) (s : Finset (Fin q)) : Measurable (joint u s) :=
  Finset.measurable_fun_prod _ fun j _ => test_meas.comp (proj_cont u j).measurable

theorem joint_insert (u : Vec p) {s : Finset (Fin q)} {j : Fin q} (hj : j ∉ s)
    (A : Extension.Mat p q) : joint u (insert j s) A = joint u s A * test (proj u j A) := by
  rw [joint,Finset.prod_insert hj,mul_comm];rfl

theorem joint_keep (u : Vec p) {s : Finset (Fin q)} {j : Fin q} (hj : j ∉ s)
    (A : Extension.Mat p q) : joint u s (A * keep j) = joint u s A := by
  refine Finset.prod_congr rfl fun l hl => ?_
  have hn : l ≠ j := fun he => hj (he ▸ hl)
  simp [proj,line,dotProduct,Spectral.keep,Matrix.mul_sub,mul_pivot,hn]

theorem Design.split (h : Design μ A σ) (u : Vec p)
    {s : Finset (Fin q)} {j : Fin q} (hj : j ∉ s) :
    (∫ ω, joint u (insert j s) (A ω) ∂μ) = (∫ ω, joint u s (A ω) ∂μ) *
      (∫ ω, test (proj u j (A ω)) ∂μ) := by
  have hf : Measurable (line u) := by
    unfold line dotProduct
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply _)
  have hi := (h.entries.col j).comp (joint_meas u s) (test_meas.comp hf)
  simp only [Function.comp_def,joint_keep u hj] at hi
  simp only [joint_insert u hj]
  exact hi.integral_fun_mul_eq_mul_integral
    ((joint_meas u s).comp h.entries.meas).aestronglyMeasurable
    ((test_meas.comp (proj_cont u j).measurable).comp h.entries.meas).aestronglyMeasurable

theorem Design.product [IsProbabilityMeasure μ] (h : Design μ A σ) (hl : 1/4 ≤ energy u) (hu : energy u ≤ 1)
    (s : Finset (Fin q)) :
    (∫ ω, joint u s (A ω) ∂μ) ≤ Real.exp (-4*rate σ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [joint]
  | @insert j s hj ih =>
    rw [h.split u hj,Finset.card_insert_of_notMem hj,pow_succ]
    have hh := h.linear hu j
    have hm := (proj_cont u j).measurable.comp h.entries.meas
    have hi : MemLp (fun ω => proj u j (A ω)) 2 μ := by simpa using hh.memLp 2
    have hd := SmallBall.drop hm hh hi.integrable_sq (hl.trans_eq (h.isotropy u j).symm)
    exact mul_le_mul ih hd (integral_nonneg fun _ => (test_bounds _).1.le) (by positivity)

end RegularCapacity.SmallBall
end

/-!
# Lower tail of the average absolute column projection
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}

theorem joint_formula (A : Extension.Mat p q) (u : Vec p) :
    joint u Finset.univ A = Real.exp (-l1 (Aᵀ *ᵥ u)) := by
  rw [l1,← Finset.sum_neg_distrib,Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [test,proj,line,mulVec,dotProduct_comm]

theorem Design.fixed [IsProbabilityMeasure μ] (h : Design μ A σ) (hl : 1/4 ≤ energy u) (hu : energy u ≤ 1) :
    risk μ (fun ω => 2*rate σ*q ≤ l1 ((A ω)ᵀ *ᵥ u)) ≤ Real.exp (-(2*rate σ*q)) := by
  let f (ω : Ω) := joint u Finset.univ (A ω)
  have hf : ∀ ω, f ω = Real.exp (-l1 ((A ω)ᵀ *ᵥ u)) := fun ω => joint_formula _ _
  have hi : Integrable f μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono'
      ((joint_meas u Finset.univ).comp h.entries.meas).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rw [hf,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (l1_nonneg _))
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω => by
    change 0 ≤ f ω;rw [hf];exact (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(2*rate σ*q)))
  have ht := mul_meas_ge_le_integral_of_nonneg hn hi (Real.exp (-(2*rate σ*q)))
  have he := ht.trans (h.product hl hu Finset.univ)
  rw [Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul] at he
  rw [← Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (he.trans_eq ?_)
  · refine measureReal_mono ?_
    intro ω hw
    change Real.exp _ ≤ f ω
    rw [hf,Real.exp_le_exp,neg_le_neg_iff]
    exact (lt_of_not_ge hw).le
  congr 1;ring

end RegularCapacity.SmallBall
end
