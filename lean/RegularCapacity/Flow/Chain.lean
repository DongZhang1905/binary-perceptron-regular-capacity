import RegularCapacity.Heat.Normal

/-!
# Changing both arguments of a Gaussian convolution
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

theorem secant (hf : Growth f) (t x y : ℝ) :
    ∃ z ∈ Icc (min x y) (max x y), 0 < t →
      conv k f t y - conv k f t x = conv kx f t z * (y-x) := by
  by_cases ht : 0 < t
  · have hd := first hf ht
    have hc := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
    rcases lt_trichotomy x y with h|rfl|h
    · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn (fun z _ => hd z)
      rw [min_eq_left h.le,max_eq_right h.le]
      exact ⟨z,Ioo_subset_Icc_self hz,fun _ => ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
    · exact ⟨x,by simp,by simp⟩
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn (fun z _ => hd z)
    rw [min_eq_right h.le,max_eq_left h.le]
    refine ⟨z,Ioo_subset_Icc_self hz,fun _ => ?_⟩
    linarith only [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]
  exact ⟨x,⟨min_le_left _ _,le_max_left _ _⟩,fun h => (ht h).elim⟩

theorem chain (hf : Growth f) {u v : ℝ → ℝ} {a b : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) (ht : 0 < u t) :
    HasDerivAt (fun s => conv k f (u s) (v s))
      (conv kxx f (u t) (v t)/2*a+conv kx f (u t) (v t)*b) t := by
  choose z hz he using fun s => secant hf (u s) (v t) (v s)
  have h := hv.continuousAt.tendsto
  have hc : Tendsto z (𝓝 t) (𝓝 (v t)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := v t)).min h)
      (by simpa using (tendsto_const_nhds (x := v t)).max h)
      (fun s => (hz s).1) (fun s => (hz s).2)
  have hg := (Heat.continuous heat1 hf ht (v t)).tendsto.comp
    (hu.continuousAt.tendsto.prodMk_nhds hc)
  have ht' := (equation hf ht (v t)).comp t hu
  apply hasDerivAt_iff_tendsto_slope.2
  apply (ht'.tendsto_slope.add ((hg.mono_left nhdsWithin_le_nhds).mul hv.tendsto_slope)).congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hu.continuousAt.eventually (lt_mem_nhds ht))] with s hs
  simp only [slope_def_field,Function.comp_apply]
  rw [show conv k f (u s) (v s) = conv kx f (u s) (z s)*(v s-v t) + conv k f (u s) (v t)
    from sub_eq_iff_eq_add.mp (he s hs)]
  ring

end RegularCapacity.Flow
end
