import RegularCapacity.GaussianDual.Uniform

/-!
# A uniform one-sided estimate with the spatial optimizer held fixed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}
namespace Datum
variable (D : Datum)

theorem local_time (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 t, r ≤ t → ∀ x ∈ Icc (-1:ℝ) 1,
      (t-r)/2*(D.weight t x-ε) ≤ D.value r x-D.value t x := by
  have h := uniform (t := t) (F := fun s x => D.curvature s (D.arg t x))
    (fun x => (D.curvature_at ht (D.arg t x)).comp
      (x := (t,x)) (f := fun p : ℝ × ℝ => (p.1,D.arg t p.2))
      (continuous_fst.continuousAt.prodMk_nhds
        ((D.arg_dx ht x).continuousAt.comp (x := (t,x)) (f := Prod.snd) continuous_snd.continuousAt))) he
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [lt_mem_nhds ht,Metric.ball_mem_nhds t hδ] with r hr hr' hrt x hx
  rcases hrt.eq_or_lt with rfl|hlt
  · simp
  let z := D.arg t x
  have hc : ContinuousOn (fun s => D.cost s z) (Icc r t) :=
    fun s hs => (D.temporal (hr.trans_le hs.1) z).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hm⟩ := exists_hasDerivAt_eq_slope _ (fun s => D.curvature s z/2)
    hlt hc (fun s hs => D.temporal (hr.trans hs.1) z)
  have hdist : dist u t < δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.2 hlt)] at hr'
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 hu.2)]
    linarith [hu.1]
  have hw : D.weight t x-ε ≤ D.curvature u z :=
    by unfold weight z; linarith only [(abs_lt.mp (hb hdist x hx)).1]
  have hl := D.optimum hr x z
  rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hm
  change _ ≤ D.value r x - (x*z-D.cost t z)
  linarith only [hl,hm,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hlt.le)]

theorem law_time (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 t, r ≤ t → ∀ M : Columns.Law,
      (t-r)/2*(M.eval (D.weight t)-ε) ≤ M.eval (D.value r)-M.eval (D.value t) := by
  filter_upwards [lt_mem_nhds ht,D.local_time ht he] with r hr hle hrt M
  have h₁ : Continuous (D.value t) := (D.test ht).cont
  have h₂ : Continuous (D.value r) := (D.test hr).cont
  have h := eval_le M (continuous_const.mul ((D.weight_cont ht).sub continuous_const))
    (h₂.sub h₁) (hle hrt)
  simp only [Columns.Law.eval,Pi.mul_apply,Pi.sub_apply,integral_const_mul,
    integral_sub (M.integrable (D.weight_cont ht)) (integrable_const ε),integral_const,
    probReal_univ,one_smul,integral_sub (M.integrable h₂) (M.integrable h₁)] at h
  exact h

end Datum

end RegularCapacity.GaussianDual
end
