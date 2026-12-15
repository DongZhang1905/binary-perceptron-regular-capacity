import RegularCapacity.Columns.ReflectedEquation

/-!
# Mixtures of column laws with a common clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set


variable {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)

def Law.mix (M N : Law) (hθ : θ ∈ Icc (0:ℝ) 1) : Law where
  μ := ENNReal.ofReal (1-θ) • M.μ + ENNReal.ofReal θ • N.μ
  probability := by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.2 hθ.2) hθ.1,
      sub_add_cancel,ENNReal.ofReal_one]
  support := by
    have he := ae_iff.1 M.support
    have hf := ae_iff.1 N.support
    rw [ae_iff,add_apply,smul_apply,smul_apply,he,hf,smul_zero,
      smul_zero,add_zero]

theorem Law.mix_eval (M N : Law) {f : ℝ → ℝ} (hf : Continuous f) :
    (M.mix N hθ).eval f = (1-θ)*M.eval f + θ*N.eval f := by
  unfold eval mix
  dsimp only
  rw [integral_add_measure ((M.integrable hf).smul_measure ENNReal.ofReal_ne_top)
    ((N.integrable hf).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.2 hθ.2),ENNReal.toReal_ofReal hθ.1]
  rfl

def Path.mix (P Q : Path) (hθ : θ ∈ Icc (0:ℝ) 1) : Path where
  state s := (P.state s).mix (Q.state s) hθ
  rate s := (P.rate s).mix (Q.rate s) hθ
  continuous f hf := by
    simp only [Law.mix_eval hθ _ _ hf]
    exact (continuous_const.mul (P.continuous f hf)).add
      (continuous_const.mul (Q.continuous f hf))
  measurable f hf := by
    simp only [Law.mix_eval hθ _ _ hf]
    exact (measurable_const.mul (P.measurable f hf)).add
      (measurable_const.mul (Q.measurable f hf))

variable {P Q : Path} {r u v : ℝ}

theorem Evolves.mix (hp : Evolves P r u v) (hq : Evolves Q r u v) :
    Evolves (P.mix Q hθ) r u v := by
  intro T t ht
  have h₁ := hp T t ht
  have h₂ := hq T t ht
  simp only [Path.mix,Law.mix_eval hθ _ _ T.cont,Law.mix_eval hθ _ _ T.continuous,
    integral_add ((P.rate_integrable T.continuous u t).const_mul (1-θ))
      ((Q.rate_integrable T.continuous u t).const_mul θ),integral_const_mul]
  linarith [congrArg (fun z => θ*z) h₁,congrArg (fun z => θ*z) h₂]

theorem Full.mix (hp : Full P) (hq : Full Q) : Full (P.mix Q hθ) := by
  have hz : ((P.mix Q hθ).state 0).moment = 0 := by
    simp only [Path.mix,Law.moment,Law.mix_eval hθ _ _ (f := fun x => x^2) (continuous_id.pow 2)]
    change (1-θ)*(P.state 0).moment + θ*(Q.state 0).moment = 0
    rw [hp.2,hq.2,mul_zero,mul_zero,add_zero]
  refine ⟨?_,hz⟩
  have h₁ := hp.1
  have h₂ := hq.1
  unfold Control Law.remaining at h₁ h₂ ⊢
  rw [hp.2] at h₁
  rw [hq.2] at h₂
  rw [hz]
  exact Evolves.mix hθ h₁ h₂

end RegularCapacity.Columns
end
