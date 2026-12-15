import RegularCapacity.Retiming.Unit

/-!
# Running a comparison path on an arbitrary unit clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}

def run (Q : Columns.Path) (hv : UnitSpeed v a b) : Columns.Path where
  state x := Q.state (cum a b v x)
  rate x := Q.rate (cum a b v x)
  continuous _ hf := (Q.continuous _ hf).comp hv.toDensity.cont
  measurable _ hf := (Q.measurable _ hf).comp hv.toDensity.mono.measurable

def product (a b : ℝ) (v w : ℝ → ℝ) (x : ℝ) := v x*w (cum a b v x)

theorem compose_arc (hq : Arc Q w 0 1) (hv : UnitSpeed v a b) :
    Arc (run Q hv) (product a b v w) a b := by
  have hg : Density (product a b v w) a b :=
    ⟨fun _ => mul_nonneg (hv.nonneg _) (hq.nonneg _),
      hv.measurable.mul (hq.measurable.comp hv.toDensity.mono.measurable),
      hv.transform.pullback hq.integrable⟩
  refine ⟨hg,?_⟩
  intro f x hx
  have hf := hq.measurable.mul (Q.measurable _ f.continuous)
  have he := hq.evolves f _ (hv.range hx)
  erw [hv.integrate_to hx hf] at he
  simp only [run,cum_start,product,mul_assoc,Pi.mul_apply] at he ⊢
  exact he

structure Connects (P Q : Columns.Path) (w : ℝ → ℝ) (a b : ℝ) : Prop extends Arc Q w 0 1 where
  left : ∀ f, Continuous f → (P.state a).eval f = (Q.state 0).eval f
  right : ∀ f, Continuous f → (Q.state 1).eval f = (P.state b).eval f

theorem aligned (hc : Connects P Q w a b) (hv : UnitSpeed v a b) :
    Alternative P (run Q hv) (product a b v w) a b := by
  refine ⟨compose_arc hc.toArc hv,?_,?_⟩
  · intro f hf
    simpa only [run,cum_start] using hc.left f hf
  intro f hf
  simpa only [run,hv.finish] using hc.right f hf

theorem product_amp (Q : Columns.Path) (hv : UnitSpeed v a b) (w : ℝ → ℝ) (x : ℝ) :
    amplitude (run Q hv) (product a b v w) x =
      Real.sqrt (v x)*amplitude Q w (cum a b v x) := by
  simp only [amplitude,product,Real.sqrt_mul (hv.nonneg _),mul_assoc]
  rfl

end RegularCapacity.Retiming
end
