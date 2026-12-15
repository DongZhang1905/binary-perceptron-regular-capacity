import RegularCapacity.Columns.JointLaw

/-!
# Disintegrating the limiting rate measure

Test the joint limit with clamped products. The state clamp makes
the conditional law supported in the box at every time and leaves
the original rates unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
open ProbabilityTheory

def rectangle (ψ g : BoundedContinuousFunction ℝ ℝ) :
    BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  ψ.compContinuous ⟨Prod.fst,continuous_fst⟩ * g.compContinuous ⟨Prod.snd,continuous_snd⟩

theorem rectangle_integral (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (ψ g : BoundedContinuousFunction ℝ ℝ)
    {f h : ℝ → ℝ} (hh : Continuous h)
    (hψ : ∀ s, ψ s = f (cut 0 1 s)) (hg : ∀ x, g x = h (cut (-1) 1 x)) :
    (∫ p, rectangle ψ g p ∂time ⊗ₘ κ) =
      ∫ s, f s*(kernelLaw κ s).eval h ∂time := by
  rw [Measure.integral_compProd ((rectangle ψ g).integrable _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change (∫ x, ψ s*g x ∂κ s) = f s*(clamp (κ s)).eval h
  rw [integral_const_mul,hψ,cut_eq ⟨hs.1.le,hs.2⟩,clamp_eval _ hh]
  simp_rw [hg]

theorem kernel_eval (P : Path) (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (kernelLaw P.kernel s).eval f = (P.rate s).eval f := by
  rw [kernelLaw,clamp_eval _ hf]
  apply integral_congr_ae
  filter_upwards [(P.rate s).support] with x hx
  exact congrArg f (cut_eq hx)

structure RateLimit (P : ℕ → Path) (K : ℝ → Law) : Prop where
  measurable : ∀ g, Continuous g → Measurable fun t => (K t).eval g
  rate : ∀ ψ g, Continuous ψ → Continuous g →
    Tendsto (fun n => ∫ t, ψ t*((P n).rate t).eval g ∂time) atTop
      (𝓝 (∫ t, ψ t*(K t).eval g ∂time))

theorem rate_subsequence (P : ℕ → Path) :
    ∃ (r : ℕ → ℕ) (K : ℝ → Law), StrictMono r ∧ RateLimit (P ∘ r) K := by
  obtain ⟨r,hr,κ,hκ,ht⟩ := joint_subsequence P
  refine ⟨r,kernelLaw κ,hr,kernel_measurable κ,?_⟩
  intro φ f hφ hf
  obtain ⟨ψ,hψ⟩ := cutoff_test hφ 0 1 zero_le_one
  obtain ⟨g,hg⟩ := cutoff_test hf (-1) 1 (by norm_num)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (rectangle ψ g)
  change Tendsto (fun n => ∫ p, rectangle ψ g p ∂time ⊗ₘ (P (r n)).kernel) atTop
    (𝓝 (∫ p, rectangle ψ g p ∂time ⊗ₘ κ)) at h
  simpa only [rectangle_integral _ ψ g hf hψ hg,kernel_eval _ _ hf,Function.comp_apply] using h

theorem RateLimit.cell {P : ℕ → Path} {K : ℝ → Law} (H : RateLimit P K)
    {t : ℝ} (ht : t ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ s in Ioc 0 t, ((P n).rate s).eval f) atTop
      (𝓝 (∫ s in Ioc 0 t, (K s).eval f)) := by
  obtain ⟨B,hB,h⟩ := eval_bound hf
  have hu : BoundedWeakLimit time (fun n s => ((P n).rate s).eval f) (fun s => (K s).eval f) :=
    ⟨fun ψ hψ _ _ => H.rate ψ f hψ hf,fun n => (P n).measurable f hf,
      H.measurable f hf,B,hB,fun _ _ => h _,fun _ => h _⟩
  have he : time.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [time,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc le_rfl ht)]
  simpa only [he] using hu.localize (measurableSet_Ioc (a := 0) (b := t))
end RegularCapacity.Columns
end
