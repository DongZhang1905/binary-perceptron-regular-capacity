import RegularCapacity.GaussianDual.Regularization

/-!
# Joint continuity of the maximizer and its derivative in the spatial variable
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

theorem grad_at (ht : 0 < t) (z : ℝ) : ContinuousAt (fun r => D.grad r z) t := by
  have h := Heat.continuous Heat.heat1 (Heat.of_lipschitz D.lip) ht z
  exact (h.comp (f := fun u : ℝ => (u,z)) (continuousAt_id.prodMk_nhds continuousAt_const)).add continuousAt_const

theorem arg_at (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => D.arg p.1 p.2) (t,x) := by
  have hfst : Tendsto Prod.fst (𝓝 (t,x)) (𝓝 t) := continuous_fst.tendsto _
  have hsnd : Tendsto Prod.snd (𝓝 (t,x)) (𝓝 x) := continuous_snd.tendsto _
  have h := hfst.eventually (lt_mem_nhds ht)
  have hc (y : ℝ) : Tendsto (fun p => D.grad p.1 y) (𝓝 (t,x)) (𝓝 (D.grad t y)) :=
    (D.grad_at ht y).tendsto.comp hfst
  change Tendsto (fun p : ℝ × ℝ => D.arg p.1 p.2) (𝓝 (t,x)) (𝓝 (D.arg t x))
  apply tendsto_order.2
  constructor
  · intro y hy
    have he : D.grad t y < x := (D.increasing ht hy).trans_eq (D.solved ht x)
    filter_upwards [h, (hc y).eventually_lt hsnd he] with p hp he'
    exact (D.increasing hp).lt_iff_lt.mp (he'.trans_eq (D.solved hp p.2).symm)
  intro y hy
  have he : x < D.grad t y := (D.solved ht x).symm.trans_lt (D.increasing ht hy)
  filter_upwards [h, hsnd.eventually_lt (hc y) he] with p hp he'
  exact (D.increasing hp).lt_iff_lt.mp ((D.solved hp p.2).trans_lt he')

def weight (t x : ℝ) := D.curvature t (D.arg t x)

theorem arg_dx (ht : 0 < t) (x : ℝ) :
    HasDerivAt (D.arg t) ((D.weight t x)⁻¹) x :=
  HasDerivAt.of_local_left_inverse
    ((D.arg_at ht x).comp (x := x) (f := fun y => (t,y)) (continuousAt_const.prodMk_nhds continuousAt_id))
    (D.derivative₂ ht _) (D.positive ht _).ne' (Eventually.of_forall (D.solved ht))

theorem curvature_at (ht : 0 < t) (z : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => D.curvature p.1 p.2) (t,z) :=
  (Heat.continuous Heat.heat2 (Heat.of_lipschitz D.lip) ht z).add continuousAt_const

theorem weight_at (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => D.weight p.1 p.2) (t,x) :=
  (D.curvature_at ht (D.arg t x)).comp (x := (t,x)) (f := fun p : ℝ × ℝ => (p.1,D.arg p.1 p.2)) (continuous_fst.continuousAt.prodMk_nhds (D.arg_at ht x))

theorem weight_cont (ht : 0 < t) : Continuous (D.weight t) :=
  continuous_iff_continuousAt.2 fun x =>
    (D.weight_at ht x).comp (x := x) (f := fun y => (t,y)) (continuousAt_const.prodMk_nhds continuousAt_id)


end Datum

end RegularCapacity.GaussianDual
end
