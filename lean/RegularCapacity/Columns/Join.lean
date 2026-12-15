import RegularCapacity.Columns.ReflectedEquation

/-!
# Joining a prefix to a column path

Agreement of the state laws on continuous tests is enough. The
rates may jump at the join. Use the rate on its right at that point
so that the suffix affinity agrees pointwise.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

variable {P Q : Path} {u : ℝ}

def Meets (P Q : Path) (u : ℝ) : Prop :=
  ∀ f, Continuous f → (P.state u).eval f = (Q.state u).eval f

def join (h : Meets P Q u) : Path where
  state t := if u ≤ t then Q.state t else P.state t
  rate t := if u ≤ t then Q.rate t else P.rate t
  continuous f hf := by
    simp only [apply_ite (fun M : Law => M.eval f)]
    exact (Q.continuous f hf).if_le (P.continuous f hf) continuous_const continuous_id
      (by intro x hx; change u = x at hx; rw [← hx]; exact (h f hf).symm)
  measurable f hf := by
    simp only [apply_ite (fun M : Law => M.eval f)]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (Q.measurable f hf) (P.measurable f hf)

namespace Meets
variable (h : Meets P Q u)

theorem after {t : ℝ} (ht : u ≤ t) : (join h).h t = Q.h t := by
  simp only [Path.h,join,ite_eq_left ht]

theorem before {t : ℝ} (ht : t ≤ u) {f : ℝ → ℝ} (hf : Continuous f) :
    ((join h).state t).eval f = (P.state t).eval f := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa only [join,ite_eq_left le_rfl] using (h f hf).symm
  · simp only [join,ite_eq_right ht.not_ge]

theorem initial_integral {t l : ℝ} (ht : t ≤ u) (f : ℝ → ℝ) :
    (∫ s in Ioc l t, ((join h).rate s).eval f) =
      ∫ s in Ioc l t, (P.rate s).eval f := by
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simp only [join,ite_eq_right (hs.2.trans_le ht).not_ge]

theorem suffix (t : ℝ) (f : ℝ → ℝ) :
    (∫ s in Ioc u t, ((join h).rate s).eval f) =
      ∫ s in Ioc u t, (Q.rate s).eval f := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [join,ite_eq_left hs.1.le]

theorem evolves {l v r : ℝ} (hu : u ∈ Icc l v)
    (hp : Evolves P r l u) (hq : Evolves Q r u v) :
    Evolves (join h) r l v := by
  intro T t ht
  rw [h.before hu.1 T.cont]
  rcases le_total t u with htu|hut
  · rw [h.before htu T.cont,h.initial_integral htu]
    exact hp T t ⟨ht.1,htu⟩
  rw [← Ioc_union_Ioc_eq_Ioc hu.1 hut,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc ((join h).rate_integrable T.continuous l u)
      ((join h).rate_integrable T.continuous u t),
    h.initial_integral le_rfl,h.suffix]
  have he : (join h).state t = Q.state t := by simp [join,hut]
  rw [he]
  linarith [h T.f T.cont,hp T u ⟨hu.1,le_rfl⟩,hq T t ⟨hut,ht.2⟩]

theorem full (hu : u ∈ Icc (0:ℝ) 1)
    (hp : Evolves P 1 0 u) (hz : (P.state 0).moment = 0)
    (hq : Evolves Q 1 u 1) : Full (join h) := by
  apply full_iff.mpr
  refine ⟨h.evolves hu hp hq,?_⟩
  rw [← Law.zero_iff,Law.moment,h.before hu.1 (by fun_prop)]
  exact hz

end Meets
end RegularCapacity.Columns
end
