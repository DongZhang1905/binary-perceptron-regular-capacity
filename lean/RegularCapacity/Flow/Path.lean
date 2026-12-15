import RegularCapacity.Flow.Rate
import RegularCapacity.Retiming.Length

/-!
# Heat interpolation stopped at any variance strictly below one
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ}
variable {M : Law} {p : ℝ → ℝ}

def stop (s t : ℝ) := min s (max 0 t)

theorem stop_cont (s : ℝ) : Continuous (stop s) := continuous_const.min (continuous_const.max continuous_id)

theorem stopped (hs : s ∈ Ico (0:ℝ) 1) (t : ℝ) : stop s t ∈ Ico (0:ℝ) 1 :=
  ⟨le_min hs.1 (le_max_left _ _), (min_le_left _ _).trans_lt hs.2⟩

theorem stop_eq (ht : t ∈ Icc (0:ℝ) s) : stop s t = t := by
  rw [stop,max_eq_right ht.1,min_eq_right ht.2]

def path (M : Law) (F : Signal) (hs : s ∈ Ico (0:ℝ) 1) : Columns.Path where
  state t := maps (base M) (state_meas F (stop s t))
    (Eventually.of_forall (F.unit (stopped hs t).2))
  rate t := tilted M F (stopped hs t)
  continuous p hp := by
    simp only [maps_eval _ _ hp]
    exact continuous_iff_continuousAt.mpr fun t => (eval_cont M F hp (stopped hs t).2).comp
      (f := stop s) (x := t) (stop_cont s).continuousAt
  measurable p hp := by
    simp only [tilted_formula _ _ _ hp]
    have hm := (speed_meas M F).comp (stop_cont s).measurable
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
      measurable_const (((flux_meas M F hp).comp (stop_cont s).measurable).div hm)

theorem path_eval (M : Law) (F : Signal) (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) s)
    (hp : Continuous p) : ((path M F hs).state t).eval p = eval M F p t := by
  simp only [path,maps_eval _ _ hp,stop_eq ht]
  rfl

theorem path_flux (M : Law) (F : Signal) (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) s)
    (hp : Continuous p) :
    speed M F t * ((path M F hs).rate t).eval p = flux M F p t := by
  have he := tilted_eval M F (stopped hs t) hp
  simpa only [path,stop_eq ht] using he

theorem arc (M : Law) (F : Signal) (hs : s ∈ Ico (0:ℝ) 1) :
    Retiming.Arc (path M F hs) (speed M F) 0 s := by
  refine ⟨⟨speed_nonneg _ _,speed_meas _ _,flux_int _ _ continuous_const hs.2⟩,?_⟩
  intro T t ht
  rw [path_eval _ _ _ ht T.cont,path_eval _ _ _ (left_mem_Icc.mpr hs.1) T.cont,
    evolution _ _ ⟨ht.1,ht.2.trans_lt hs.2⟩ T]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (path_flux M F hs ⟨hr.1.le,hr.2.trans ht.2⟩ T.continuous).symm

end RegularCapacity.Flow
end
