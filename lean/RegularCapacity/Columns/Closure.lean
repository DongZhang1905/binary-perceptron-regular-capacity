import RegularCapacity.Columns.Semicontinuity
import RegularCapacity.Columns.Support

/-!
# Stability of the column equation

Pointwise weak convergence of the states is needed at the endpoints.
For rates a product test in time and space suffices, including for
passage to a fixed subinterval.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

variable {P : ℕ → Path} {Q : Path}

structure Converges (P : ℕ → Path) (Q : Path) : Prop where
  state : ∀ t ∈ Icc (0:ℝ) 1, ∀ f, Continuous f →
    Tendsto (fun n => ((P n).state t).eval f) atTop (𝓝 ((Q.state t).eval f))
  rate : ∀ ψ g, Continuous ψ → Continuous g →
    Tendsto (fun n => ∫ t, ψ t*((P n).rate t).eval g ∂time) atTop
      (𝓝 (∫ t, ψ t*(Q.rate t).eval g ∂time))

namespace Converges

theorem weak (H : Converges P Q) : Weak time P Q := by
  refine ⟨?_,H.rate⟩
  intro f hf
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact H.state t ⟨ht.1.le,ht.2⟩ f hf

theorem rate_limit (H : Converges P Q) {t : ℝ} (ht : t ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ s in Ioc 0 t, ((P n).rate s).eval f) atTop
      (𝓝 (∫ s in Ioc 0 t, (Q.rate s).eval f)) := by
  have h := (H.weak.product (continuous_const (y := (1:ℝ))) hf).localize
    (measurableSet_Ioc (a := 0) (b := t))
  have he : time.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [time,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc le_rfl ht)]
  simpa only [productTest,Law.const,one_mul,he] using h

theorem full (H : Converges P Q) (h : ∀ n, Full (P n)) : Full Q := by
  have h₀ := H.state 0 ⟨le_rfl,zero_le_one⟩
  apply full_iff.mpr
  constructor
  · intro T t ht
    have hl := (H.state t ht T.f T.cont).sub (h₀ T.f T.cont)
    have hr := (H.rate_limit ht.2 T.continuous).const_mul ((1:ℝ)/2)
    exact tendsto_nhds_unique hl (hr.congr fun n => ((full_iff.mp (h n)).1 T t ht).symm)
  · rw [← Law.zero_iff]
    exact tendsto_nhds_unique (h₀ _ (continuous_id.pow 2))
      (tendsto_const_nhds.congr fun n => (h n).2.symm)

end Converges
end RegularCapacity.Columns
end
