import RegularCapacity.Retiming.Substitute

/-!
# Weak column equations with a variable variance speed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
variable {T : ℝ ≃o ℝ}

structure Arc (Q : Columns.Path) (v : ℝ → ℝ) (a b : ℝ) : Prop extends Density v a b where
  evolves : ∀ T : Test, ∀ t ∈ Icc a b, (Q.state t).eval T.f-(Q.state a).eval T.f =
    1/2 * ∫ s in Ioc a t, v s * (Q.rate s).eval T.dd

theorem Arc.moment (h : Arc Q v a b) (hx : x ∈ Icc a b) :
    (Q.state x).moment-(Q.state a).moment = ∫ t in Ioc a x, v t := by
  have he := h.evolves Test.square x hx
  simp only [Test.square,Law.const,integral_mul_const] at he
  unfold Law.moment
  linarith

theorem Arc.total (h : Arc Q v a b) (hab : a ≤ b) (hp : Full P)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hl : Meets P Q a) (hr : Meets Q P b) :
    (∫ t in Ioc a b, v t) = b-a := by
  rw [← h.moment (right_mem_Icc.2 hab)]
  have e₁ : (P.state a).moment = (Q.state a).moment := hl _ (continuous_id.pow 2)
  have e₂ : (Q.state b).moment = (P.state b).moment := hr _ (continuous_id.pow 2)
  rw [← e₁,e₂,hp.moment ha,hp.moment hb]

theorem weighted_integrable (Q : Columns.Path) (hv : Density v a b)
    (hl : a ≤ l) (hr : r ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun s => v s * (Q.rate s).eval f) (Ioc l r) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ((hv.part hl hr).mul_const C).mono'
    (hv.measurable.mul (Q.measurable _ hf)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro t
  have he : ∀ᵐ x ∂(Q.rate t).μ, ‖f x‖ ≤ C :=
    (Q.rate t).support.mono fun x hx => hC x hx
  have hd : ‖(Q.rate t).eval f‖ ≤ C := by
    simpa [Measure.real,Law.eval] using norm_integral_le_of_norm_le_const he
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hv.nonneg t)]
  exact mul_le_mul_of_nonneg_left hd (hv.nonneg t)

theorem subinterval (hp : Full P) (ha : 0 ≤ a) (hb : b ≤ 1) : Evolves P 1 a b := by
  intro T t ht
  have h₁ := (full_iff.1 hp).1 T t ⟨ha.trans ht.1,ht.2.trans hb⟩
  have h₂ := (full_iff.1 hp).1 T a ⟨ha,ht.1.trans (ht.2.trans hb)⟩
  rw [← Ioc_union_Ioc_eq_Ioc ha ht.1,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (P.rate_integrable T.continuous _ _) (P.rate_integrable T.continuous _ _)] at h₁
  linarith only [h₁,h₂]

def reindex (P : Columns.Path) (T : ℝ ≃o ℝ) : Columns.Path where
  state x := P.state (T.symm x)
  rate x := P.rate (T.symm x)
  continuous _ hf := (P.continuous _ hf).comp T.symm.continuous
  measurable _ hf := (P.measurable _ hf).comp T.symm.continuous.measurable

theorem normalize (h : Arc Q v a b) (hc : Change v a b T) : Evolves (reindex Q T) 1 a b := by
  intro f y hy
  obtain ⟨x,rfl⟩ := T.surjective y
  have hx := inverse hc hy
  rw [T.symm_apply_apply] at hx
  have he := change_variables hc le_rfl hx.2 ((Q.measurable _ f.continuous).comp
    T.symm.continuous.measurable)
  have ha : T.symm a = a := T.symm_apply_eq.2 hc.start.symm
  simp only [Function.comp_apply,T.symm_apply_apply,hc.start] at he
  simp only [reindex,ha,T.symm_apply_apply,he]
  exact h.evolves f x hx

end RegularCapacity.Retiming
end
