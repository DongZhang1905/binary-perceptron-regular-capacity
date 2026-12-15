import RegularCapacity.Endpoint.Approximation

/-!
# Continuous nonnegative tests recover the row variance cost

The functions r and s can be the densities of the two row measures
with respect to their sum. No absolute continuity of either measure
with respect to the other is necessary.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

structure Density (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bounds : ∀ x, f x ∈ Set.Icc 0 1

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {r s d : ℝ → ℝ} {C : ℝ}

theorem weight_change {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |weight x - weight y| ≤ |x-y| := by
  have he : weight x - weight y = (x-y)/((1+x)*(1+y)) := by
    unfold weight
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (1+x)*(1+y))]
  exact div_le_self (abs_nonneg _) (by nlinarith)

theorem row_change (hr : Density r) (hs : Density s) (x : ℝ)
    {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |(weight y*r x-y*s x)-(weight z*r x-z*s x)| ≤ 2*|y-z| := by
  rw [show weight y*r x-y*s x-(weight z*r x-z*s x) =
      (weight y-weight z)*r x-(y-z)*s x by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (hr.bounds x).1,abs_of_nonneg (hs.bounds x).1,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hr.bounds x).2).trans
    (weight_change hy hz)) (mul_le_of_le_one_right (abs_nonneg _) (hs.bounds x).2)

theorem row_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hr : Density r) (hs : Density s) (hd : Measurable d) (hb : ∀ x, d x ∈ Set.Icc 0 C) :
    Integrable (fun x => weight (d x)*r x-d x*s x) μ := by
  have hi : Measurable (fun x => weight (d x)) :=
    hd.div (measurable_const.add hd)
  apply Integrable.sub
  · apply range_integrable μ le_rfl (hi.mul hr.measurable) (C := 1)
    intro x
    have hw := weight_bounds (hb x).1
    exact ⟨mul_nonneg hw.1 (hr.bounds x).1,
      (mul_le_of_le_one_right hw.1 (hr.bounds x).2).trans hw.2.le⟩
  · apply range_integrable μ le_rfl (hd.mul hs.measurable) (C := C)
    exact fun x => ⟨mul_nonneg (hb x).1 (hs.bounds x).1,
      (mul_le_of_le_one_right (hb x).1 (hs.bounds x).2).trans (hb x).2⟩

theorem loss_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : Density r) (hs : Density s) :
    Integrable (fun x => loss (r x) (s x)) μ := by
  apply range_integrable μ le_rfl
    ((measurable_const.max (hr.measurable.sqrt.sub hs.measurable.sqrt)).pow_const 2) (C := 1)
  intro x
  change (max 0 (√(r x)-√(s x)))^2 ∈ Set.Icc (0 : ℝ) 1
  have h : max 0 (√(r x)-√(s x)) ≤ 1 :=
    max_le zero_le_one ((sub_le_self _ (Real.sqrt_nonneg _)).trans
      (Real.sqrt_le_one.mpr (hr.bounds x).2))
  exact ⟨sq_nonneg _, by nlinarith [show 0 ≤ max 0 (√(r x)-√(s x)) from le_max_left _ _]⟩

def RowAdmissible (d : ℝ → ℝ) : Prop :=
  Continuous d ∧ HasCompactSupport d ∧ ∀ x, 0 ≤ d x

def rowValue (μ : Measure ℝ) (r s d : ℝ → ℝ) :=
  ∫ x, weight (d x)*r x-d x*s x ∂μ

theorem row_closure [μ.Regular] {F : ℝ → ℝ} {u : ℝ}
    (hr : Density r) (hs : Density s)
    (hF : Continuous F)
    (h : ∀ d, RowAdmissible d → F (rowValue μ r s d) ≤ u)
    (hd : Measurable d) (hb : ∀ x, d x ∈ Set.Icc 0 C) :
    F (rowValue μ r s d) ≤ u := by
  obtain ⟨g,hg,hbg,hk,he⟩ := clipped_sequence (μ := μ) le_rfl hd hb
  have ht : Tendsto (fun n => rowValue μ r s (g n)) atTop (𝓝 (rowValue μ r s d)) :=
    integral_approx (F := fun x y => weight y*r x-y*s x) (K := 2)
      le_rfl hd hb hg hbg he (fun _ => row_integrable μ hr hs)
      (fun x _ _ hy hz => row_change hr hs x hy.1 hz.1)
  apply le_of_tendsto (hF.continuousAt.tendsto.comp ht)
  exact Eventually.of_forall (fun n => h (g n) ⟨hg n,hk rfl n,fun x => (hbg n x).1⟩)

theorem row_optimize [μ.Regular] {F : ℝ → ℝ} {u : ℝ}
    (hr : Density r) (hs : Density s)
    (hF : Continuous F) (hm : Monotone F)
    (h : ∀ d, RowAdmissible d → F (rowValue μ r s d) ≤ u) :
    F (∫ x, loss (r x) (s x) ∂μ) ≤ u := by
  let L := ∫ x, loss (r x) (s x) ∂μ
  have ht : Tendsto (fun n => (1-accuracy n)*L) atTop (𝓝 L) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub accuracy_zero).mul_const L
  apply le_of_tendsto (hF.continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro n
  let θ := 1-accuracy n
  have hθ : θ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)),
      sub_lt_self _ (accuracy_pos n)⟩
  let d := fun x => rowTest θ (r x) (s x)
  have hd : Measurable d := by
    have h₀ := hr.measurable.sqrt
    have h₁ := hs.measurable.sqrt
    have hm' : Measurable (fun x => θ*deficit (r x) (s x)) :=
      measurable_const.mul ((measurable_const.max (h₀.sub h₁)).div h₀)
    exact hm'.div (measurable_const.sub hm')
  have hb : ∀ x, d x ∈ Set.Icc 0 (penalty θ) :=
    fun x => rowTest_bounds (hr.bounds x).1 hθ
  apply le_trans _ (row_closure hr hs hF h hd hb)
  apply hm
  change θ*L ≤ rowValue μ r s d
  rw [rowValue,show θ*L = ∫ x, θ*loss (r x) (s x) ∂μ from (integral_const_mul _ _).symm]
  exact integral_mono ((loss_integrable μ hr hs).const_mul _)
    (row_integrable μ hr hs hd hb) (fun x => rowTest_gain (hr.bounds x).1 (hs.bounds x).1 hθ)

end RegularCapacity.Endpoint
end
