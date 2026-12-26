import RegularCapacity.SmallBall.Count
import RegularCapacity.Gaussian.OperatorTail

/-!
# Uniform small-ball estimates on the entire signed sparsity region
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

def Uniform (A : Extension.Mat p q) (κ c : ℝ) : Prop :=
  ∀ u : Vec p, length u = 1 → l1 u ≤ κ*√(q:ℝ) → c*√(q:ℝ) ≤ l1 (Aᵀ *ᵥ u)

theorem Uniform.relax {A : Extension.Mat p q} (h : Uniform A κ c) :
    Repair.SmallBall A κ c := fun u _ => h u

theorem l1_triangle (u v : Vec p) : l1 u ≤ l1 v + l1 (u-v) := by
  rw [l1,l1,l1,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Pi.sub_apply,add_sub_cancel] using abs_add_le (v i) (u i - v i)

theorem perturb {A : Extension.Mat p q} (hK : 0 ≤ K) (hA : Bound A K) (u v : Vec p) :
    l1 (Aᵀ *ᵥ v) ≤ l1 (Aᵀ *ᵥ u) + √K * gap u v * √(q:ℝ) := by
  apply (l1_triangle _ _).trans
  rw [← mulVec_sub,gap_comm u v]
  exact add_le_add le_rfl ((l1_le _).trans (mul_le_mul_of_nonneg_right
    (bounded (hA.transpose hK) hK _) (Real.sqrt_nonneg _)))

theorem NetTest.uniform {A : Extension.Mat p q} (h : NetTest A c t ρ)
    (hK : 0 ≤ K) (hA : Bound A K) (ht : Tuning B c T t) (hρ : 0 < ρ)
    (hq : 0 < q) (hp : (p:ℝ) ≤ B*q) (hd : √B*ρ ≤ 1/2)
    (he : √K*(√B*ρ) ≤ c) : Uniform A (ρ*t) c := by
  intro u hl hu
  obtain ⟨w,hw,h₁,h₂,hg⟩ := shell ht hρ hq hp hd hl hu
  have hi := (h w hw h₁ h₂).trans (perturb hK hA u _)
  have hn := (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans he
  linarith only [hi,mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg (q:ℝ))]

theorem resolution (B K : ℝ) (hc : 0 < c) :
    ∃ ρ > 0, √B*ρ ≤ 1/2 ∧ √K*(√B*ρ) ≤ c := by
  refine ⟨min ((1/2)/(√B+1)) (c/(√K*√B+1)),by positivity,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end RegularCapacity.SmallBall
end

/-!
# Exponential probability for all directions and all aspect ratios below a fixed bound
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

theorem Design.sub (h : Design μ A σ) (hq : 0 < q) :
    Gaussian.SubEntries μ (fun ω => scale (A ω)) q σ := by
  have ht : 0 < √(q:ℝ) := by positivity
  constructor
  · simp only [scale,Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ht.ne']
    exact h.entries.indep
  intro i j
  simp only [scale,Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ ht.ne']
  exact h.mgf i j

def bound (B : ℝ) (σ : NNReal) := Gaussian.level B σ 1

theorem bound_nonneg (B : ℝ) (σ : NNReal) : 0 ≤ bound B σ := sq_nonneg _

def failure (σ : NNReal) (n : ℝ) := Gaussian.tail 1 n + Real.exp (-(rate σ*n))

theorem failure_limit (σ : NNReal) : Tendsto (failure σ) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (rate_pos σ)))
  simpa [Function.comp_def] using! (Gaussian.tail_limit zero_lt_one).add he

theorem Design.operator [IsProbabilityMeasure μ] (h : Design μ A σ)
    (hσ : 0 < σ) (hB : 1 ≤ B) (hq : 0 < q) (hp : (p:ℝ) ≤ B*q) :
    risk μ (fun ω => Bound (scale (A ω)) (bound B σ)) ≤ Gaussian.tail 1 q :=
  (h.sub hq).operator (by positivity) (lt_of_lt_of_le zero_lt_one hB) hσ zero_lt_one
    (by rw [Fintype.card_fin];exact hp)
    (by rw [Fintype.card_fin];exact le_mul_of_one_le_left (by positivity) hB) le_rfl

structure Constants (B : ℝ) (σ : NNReal) (κ : ℝ) : Prop where
  pos : 0 < κ
  params : ∃ T t ρ, Tuning B (rate σ) T t ∧ 0 < ρ ∧ κ = ρ*t ∧
    √B*ρ ≤ 1/2 ∧ √(bound B σ)*(√B*ρ) ≤ rate σ

theorem constants (B : ℝ) (σ : NNReal) : ∃ κ, Constants B σ κ := by
  obtain ⟨T,t,ht⟩ := tuning B (rate_pos σ)
  obtain ⟨ρ,hρ,hd,he⟩ := resolution B (bound B σ) (rate_pos σ)
  exact ⟨_,mul_pos hρ ht.size,T,t,ρ,ht,hρ,rfl,hd,he⟩

theorem Design.uniform [IsProbabilityMeasure μ] (h : Design μ A σ) (hσ : 0 < σ)
    (hB : 1 ≤ B) (hq : 0 < q) (hp : (p:ℝ) ≤ B*q) (hc : Constants B σ κ) :
    risk μ (fun ω => Bound (scale (A ω)) (bound B σ) ∧
      Uniform (scale (A ω)) κ (rate σ)) ≤ failure σ q := by
  obtain ⟨T,t,ρ,ht,hρ,rfl,hd,he⟩ := hc.params
  refine risk_transfer (risk_and (h.operator hσ hB hq hp) (h.net_good hq hp ht ρ)) ?_
  exact fun ω hw => ⟨hw.1,hw.2.uniform (bound_nonneg _ _) hw.1 ht hρ hq hp hd he⟩

end RegularCapacity.SmallBall
end

/-!
# Transfer to the Gaussian experiment and arbitrary subgaussian arrays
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
open Readout
variable {k : ℕ} {a b ε : ℝ}

theorem gaussian {G : Ω → Rect p q} (hg : MeasurePreserving G μ (matrixLaw p q)) :
    Design μ (fun ω => of (G ω)) 1 := by
  have h := entries hg
  have ho : Continuous (fun X : Rect p q => of X) := continuous_id
  refine ⟨⟨ho.measurable.comp hg.measurable,h.indep⟩,fun i j => h.subgaussian (i,j),fun i j => h.mean (i,j),?_⟩
  intro i j
  simpa only [NNReal.coe_one] using! Positive.gauss_square (h.law (i,j))

theorem aspect_bound (a : ℝ) :
    ∀ᶠ d in regime a, 0 < d.2 ∧ (d.1:ℝ) ≤ (|a|+1)*d.2 := by
  filter_upwards [(n_top a).eventually (eventually_gt_atTop 0),
    (aspect a).eventually_le_const (show a < |a|+1 by linarith [le_abs_self a])] with d hd he
  exact ⟨hd,(div_le_iff₀ (by positivity)).mp he⟩

theorem array {E : ℕ × ℕ → Type*} [∀ d, MeasurableSpace (E d)]
    {ν : ∀ d, Measure (E d)} [∀ d, IsProbabilityMeasure (ν d)]
    {G : ∀ d : ℕ × ℕ, E d → Extension.Mat d.1 d.2} (hσ : 0 < σ)
    (hg : ∀ d, Design (ν d) (G d) σ) (hc : Constants (|a|+1) σ κ) :
    ∀ᶠ w in high (regime a) ν, Bound (scale (G w.1 w.2)) (bound (|a|+1) σ) ∧
      Uniform (scale (G w.1 w.2)) κ (rate σ) := by
  apply high_iff.mpr
  have hn : Tendsto (fun d : ℕ × ℕ => (d.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((failure_limit σ).comp hn) (Eventually.of_forall fun _ => risk_nonneg) ?_
  filter_upwards [aspect_bound a] with d hd
  exact (hg d).uniform hσ (le_add_of_nonneg_left (abs_nonneg _)) hd.1 hd.2 hc

theorem raw_event (hc : Constants (|a|+1) 1 κ) (k : ℕ) :
    ∀ᶠ w in typical k a, Bound (scaled w.1.2 w.2.2) (level a) ∧
      Repair.SmallBall (scaled w.1.2 w.2.2) κ (rate 1) := by
  have hg (d : ℕ × ℕ) : Design (experiment k d.1 d.2) (fun z => of z.2) 1 :=
    gaussian (G := Prod.snd) measurePreserving_snd
  filter_upwards [array zero_lt_one hg hc] with w hw
  exact ⟨hw.1,hw.2.relax⟩

end RegularCapacity.SmallBall
end
