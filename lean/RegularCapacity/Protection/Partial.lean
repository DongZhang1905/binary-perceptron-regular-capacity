import RegularCapacity.Protection.Excess

/-!
# Uniform residual estimates over every prediction time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D : Lp ℝ 2 μ}

variable (H : IsPreBrownianReal B μ)

def series (x : ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, step H x k

theorem series_succ (x : ℝ) (n : ℕ) :
    series H x (n+1) = series H x n + step H x n := Finset.sum_range_succ _ _

theorem full_norm (hx : 16 ≤ x) (n : ℕ) : ‖series H x n‖ ≤ buffer x := by
  have h (k : ℕ) : ‖series H x k‖ + slack x k ≤ slack x 0 := by
    induction k with
    | zero => simp [series]
    | succ k ih =>
      rw [series_succ]
      linarith only [ih,step_total H hx k,norm_add_le (series H x k) (step H x k)]
  exact (le_add_of_nonneg_right (slack_pos x n).le).trans ((h n).trans (total hx))

theorem extra_mono (x : ℝ) : Antitone (extra x) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [extra_step x k]
  have := d_pos x
  exact le_add_of_nonneg_left (by positivity)

def available (x r : ℝ) := min (extra x 0) (2/9 * ε x * (1-r))

theorem prediction (hf : Positive.Reveals μ F B) (hx : 16 ≤ x) (hr : r ≤ 1) (n : ℕ) :
    ‖(F.past μ).residual r (series H x n)‖ ≤ available x r := by
  let G := F.past μ
  let C := 2/9 * ε x * (1-r)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (eps_pos hx).le) (sub_nonneg.mpr hr)
  have h (k : ℕ) : ‖G.residual r (series H x k)‖ + min (extra x k) C ≤ available x r := by
    induction k with
    | zero =>
      simp [series,Past.residual,Past.predict,available,C]
    | succ k ih =>
      rw [series_succ,Positive.residual_add]
      rcases le_or_gt (atTime x (k+1)) r with he|he
      · have hh : G.residual r (step H x k) = 0 := predicted H hf hx k he
        rw [hh,add_zero]
        exact le_trans (add_le_add le_rfl (min_le_min (extra_mono x (Nat.le_succ k)) le_rfl)) ih
      have hm : extra x k ≤ C := by
        refine (extra_late hx k).trans ?_
        rw [← time_left]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left he.le _) (mul_nonneg (by norm_num)
          (eps_pos hx).le)
      rw [min_eq_left hm] at ih
      have hh : ‖G.residual r (step H x k)‖ + extra x (k+1) ≤ extra x k :=
        step_residual H F hx k r
      exact le_trans (add_le_add (norm_add_le _ _) (min_le_left _ _))
        (by linarith only [ih,hh])
  exact (le_add_of_nonneg_right (le_min (extra_pos x n).le hC)).trans (h n)

theorem cover (x : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, B (time x 0) ω ≤ B (time x n) ω + series H x n ω := by
  induction n with
  | zero =>
    have hz : series H x 0 = 0 := by simp [series]
    rw [hz]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω he
    rw [he];simp
  | succ n ih =>
    rw [series_succ]
    filter_upwards [ih,step_ae H x n,Lp.coeFn_add (series H x n) (step H x n)] with ω h he ha
    rw [ha,Pi.add_apply,he,pay,increment,Pi.sub_apply]
    linarith only [h,le_max_right (level x n) (-(B (time x (n+1)) ω-B (time x n) ω))]

theorem small_deficit (hx : 16 ≤ x) (hZ : ⇑Z =ᵐ[μ] B 1)
    (hD : ∀ᵐ ω ∂μ, 0 ≤ B (1-δ x).toNNReal ω + D ω) (n : ℕ) :
    deficit (Z+(D+series H x n)) ≤ width x n := by
  let f := B 1-B (time x n)
  have hl : HasLaw f (gaussianReal 0 (nndist ((1:NNReal) : ℝ) (time x n : ℝ))) μ :=
    H.hasLaw_sub _ _
  have he := Endpoint.mean_abs_le (hl.hasGaussianLaw.memLp (p := 2) (by norm_num))
  rw [Positive.gauss_square hl,last_distance hx,Real.sqrt_sq (width_pos x n).le] at he
  apply le_trans _ he
  have hf : MemLp f 2 μ := hl.hasGaussianLaw.memLp (by norm_num)
  apply integral_mono_ae (Endpoint.negative_integrable ((Lp.memLp (Z+(D+series H x n))).integrable (by norm_num)))
    (hf.integrable (by norm_num)).abs
  filter_upwards [hZ,hD,cover H x n,Lp.coeFn_add Z (D+series H x n),
    Lp.coeFn_add D (series H x n)] with ω hz hd hc ha ha'
  rw [time,first] at hc
  rw [Endpoint.negative,ha,Pi.add_apply,hz,ha',Pi.add_apply]
  apply max_le (abs_nonneg _)
  apply le_trans _ (neg_le_abs _)
  dsimp only [f,Pi.sub_apply]
  linarith only [hd,hc]

theorem vanishes (x : ℝ) : Tendsto (width x) atTop (𝓝 0) := by
  have h : Tendsto p atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [mul_zero] using! h.const_mul (d x ^ 4)

end RegularCapacity.Protection
end

/-!
# A feasible nonnegative row with the stated geometric-grid loss factor
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D : Lp ℝ 2 μ}

variable (H : IsPreBrownianReal B μ)
variable {a C A : ℝ} {tail : ℝ → ℝ}

/-- No cross term need be dropped. Before the shortened horizon we use
the slack in the load factor. Afterwards the first correction is known. -/
theorem protected_budget (hf : Positive.Reveals μ F B) (hx : 16 ≤ x)
    (ha : 0 < a) (ha' : a ≤ 2)
    (hD : D ∈ (F.past μ).space (1-δ x)) (hc : a/2 ≤ C) (ht : a*‖D‖^2 ≤ C)
    (hA : q x ^ 4 * C ≤ A)
    (he : ∀ r ∈ Icc 0 (1-δ x), q x ^ 4 * (a * ‖(F.past μ).residual r D‖^2) +
      ε x ^ 2 * (1-r)^2/10 ≤ tail r)
    (hl : ∀ r ∈ Icc (1-δ x) 1, ε x ^ 2 * (1-r)^2/10 ≤ tail r) (n : ℕ) :
    Within (F.past μ) (adjusted x a) A tail (D+series H x n) := by
  let G := F.past μ
  have hadj := (adj_pos hx ha).le
  constructor
  · have hb := (norm_add_le D (series H x n)).trans (add_le_add le_rfl (full_norm H hx n))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hadj).trans
      ((adm_total hx ha (norm_nonneg _) hc ht).trans hA)
  intro r hr
  have hres := prediction H hf hx hr.2 n
  rw [Positive.residual_add]
  rcases le_total r (1-δ x) with h|h
  · apply le_trans _ (he r ⟨hr.1,h⟩)
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) hadj) ?_
    exact early hx ha ha' (norm_nonneg _) (norm_nonneg _) (hres.trans (min_le_left _ _))
      le_rfl (by linarith only [h])
  have hh : G.residual r D = 0 := by
    rw [Past.residual,Past.predict,Submodule.starProjection_eq_self_iff.mpr (G.increasing h hD),
      sub_self]
  change adjusted x a * ‖G.residual r D + G.residual r (series H x n)‖^2 ≤ tail r
  rw [hh,zero_add]
  exact (late hx ha ha' (norm_nonneg _) (hres.trans (min_le_right _ _))).trans (hl r ⟨h,hr.2⟩)

include H in
theorem protect (hf : Positive.Reveals μ F B) (hZ : ⇑Z =ᵐ[μ] B 1)
    (hx : 16 ≤ x) (ha : 0 < a) (ha' : a ≤ 2)
    (hz : ∀ᵐ ω ∂μ, 0 ≤ B (1-δ x).toNNReal ω + D ω)
    (hD : D ∈ (F.past μ).space (1-δ x)) (hc : a/2 ≤ C) (ht : a*‖D‖^2 ≤ C)
    (hA : q x ^ 4 * C ≤ A)
    (he : ∀ r ∈ Icc 0 (1-δ x), q x ^ 4 * (a * ‖(F.past μ).residual r D‖^2) +
      ε x ^ 2 * (1-r)^2/10 ≤ tail r)
    (hl : ∀ r ∈ Icc (1-δ x) 1, ε x ^ 2 * (1-r)^2/10 ≤ tail r) :
    Feasible F Z (adjusted x a) A tail := by
  apply feasible_of_approx (adj_pos hx ha)
  intro η hη
  obtain ⟨n,hn⟩ := ((vanishes x).eventually_le_const hη).exists
  exact ⟨_,protected_budget H hf hx ha ha' hD hc ht hA he hl n,
    (small_deficit H hx hZ hz n).trans hn⟩

end RegularCapacity.Protection
end
