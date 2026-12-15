import RegularCapacity.GaussianDual.Interval

/-!
# A local comparison along the normalized clock, including plateaus
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}
open Columns Retiming
variable {P : Columns.Path} {D : Datum} {v : ℝ → ℝ} {ε : ℝ}
variable {l u m : ℝ}

def variance (a b : ℝ) (v : ℝ → ℝ) (d x : ℝ) := 1+d-cum a b v x
def potential (P : Columns.Path) (D : Datum) (v : ℝ → ℝ) (a b d x : ℝ) :=
  (P.state x).eval (D.value (variance a b v d x))

theorem variance_pos (hv : UnitSpeed v a b) (hd : 0 < d) (x : ℝ) :
    0 < variance a b v d x := by
  have h : cum a b v x ≤ 1 := by
    rcases le_total x b with hx|hx
    · exact (hv.toDensity.mono hx).trans_eq hv.finish
    exact ((hv.toDensity.end_value hx).trans hv.mass).le
  unfold variance
  linarith

theorem variance_cont (hv : UnitSpeed v a b) (d : ℝ) :
    Continuous (variance a b v d) :=
  continuous_const.sub hv.toDensity.cont

theorem potential_cont (P : Columns.Path) (D : Datum)
    (hv : UnitSpeed v a b) (hd : 0 < d) : Continuous (potential P D v a b d) :=
  continuous_iff_continuousAt.2 fun x => moving_test (F := D.value) P (variance_pos hv hd x)
    (fun _ => D.value_at) (variance_cont hv d).continuousAt rfl

theorem oscillation {f : ℝ → ℝ} (hf : ContinuousAt f l) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 l, ∀ x ∈ Ioc l u, f x ≤ f u+2*ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hf ε he)
  filter_upwards [Metric.ball_mem_nhds l hδ] with u hu x hx
  have hu' := h (Metric.mem_ball.mp hu)
  have hdist : dist x l < δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hx.1.le.trans hx.2))] at hu
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    linarith [hx.2]
  have hx' := h hdist
  rw [Real.dist_eq,abs_lt] at hx' hu'
  linarith

theorem compare_right (D : Datum) (hp : Full P) (hv : UnitSpeed v a b) (hm : Matches P v a b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hd : 0 < d) (hl : l ∈ Ico a b) (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] l,
      (mass P a b-2*ε)*(cum a b v u-cum a b v l) ≤
        potential P D v a b d u-potential P D v a b d l := by
  have ht := variance_pos hv hd l
  have hs := (variance_cont hv d).continuousAt.eventually (D.law_time ht he)
  have hw := oscillation (l := l) (P.continuous _ (D.weight_cont ht)).continuousAt he
  filter_upwards [Ioo_mem_nhdsGT hl.2,hs.filter_mono nhdsWithin_le_nhds,
    hw.filter_mono nhdsWithin_le_nhds] with u hu hs' hw'
  have hr : variance a b v d l-variance a b v d u = cum a b v u-cum a b v l := by
    unfold variance; ring
  have h₁ : variance a b v d u ≤ variance a b v d l :=
    sub_le_sub_left (hv.toDensity.mono hu.1.le) _
  rw [← hr]
  exact interval hp hv.toDensity hm ha hb hl.1 hu.1.le hu.2.le ht he hw' hr (hs' h₁ _)

end RegularCapacity.GaussianDual
end
