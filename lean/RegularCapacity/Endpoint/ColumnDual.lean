import RegularCapacity.Endpoint.RowDual

/-!
# The affinity as an infimum over positive continuous column tests

Both densities may vanish. We regularize their square roots by addition
before taking the ratio and only then approximate the test continuously.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {m k z : ℝ → ℝ} {c C : ℝ}

def affinity (μ : Measure ℝ) (m k : ℝ → ℝ) : ℝ := ∫ x, √(m x)*√(k x) ∂μ

def columnValue (μ : Measure ℝ) (m k z : ℝ → ℝ) : ℝ :=
  (∫ x, z x*m x ∂μ)*(∫ x, k x/z x ∂μ)

def ColumnAdmissible (z : ℝ → ℝ) : Prop :=
  Continuous z ∧ ∃ c > 0, ∃ C, ∀ x, z x ∈ Set.Icc c C

theorem Density.root (hm : Density m) : Density (fun x => √(m x)) :=
  ⟨hm.measurable.sqrt,fun x => ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (hm.bounds x).2⟩⟩

theorem Density.mul (hm : Density m) (hk : Density k) :
    Density (fun x => m x*k x) :=
  ⟨hm.measurable.mul hk.measurable,fun x => ⟨mul_nonneg (hm.bounds x).1 (hk.bounds x).1,
    (mul_le_of_le_one_right (hm.bounds x).1 (hk.bounds x).2).trans (hm.bounds x).2⟩⟩

theorem Density.integrable (hm : Density m) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable m μ := range_integrable μ le_rfl hm.measurable hm.bounds

theorem Density.weighted (hm : Density m) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hc : 0 ≤ c) (hz : Measurable z) (hb : ∀ x, z x ∈ Set.Icc c C) :
    Integrable (fun x => z x*m x) μ := by
  apply range_integrable μ le_rfl (hz.mul hm.measurable) (C := C)
  intro x
  have h₀ := hc.trans (hb x).1
  exact ⟨mul_nonneg h₀ (hm.bounds x).1, (mul_le_of_le_one_right h₀ (hm.bounds x).2).trans
    (hb x).2⟩

theorem Density.divided (hk : Density k) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hc : 0 < c) (hz : Measurable z) (hb : ∀ x, z x ∈ Set.Icc c C) :
    Integrable (fun x => k x/z x) μ := by
  apply range_integrable μ le_rfl (hk.measurable.div hz) (C := 1/c)
  exact fun x => ⟨div_nonneg (hk.bounds x).1 (hc.le.trans (hb x).1),
    div_le_div₀ zero_le_one (hk.bounds x).2 hc (hb x).1⟩

theorem divided_change {y z a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 < c) (hy : c ≤ y) (hz : c ≤ z) :
    |a/y-a/z| ≤ (1/c^2)*|y-z| := by
  have hy' := hc.trans_le hy
  have hz' := hc.trans_le hz
  have he : a/y-a/z = a/(y*z)*(z-y) := by field_simp
  rw [he,abs_mul,abs_sub_comm z y,abs_of_nonneg (div_nonneg ha.1 (by positivity))]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one ha.2 (by positivity)
    (by rw [sq]; exact mul_le_mul hy hz hc.le hy'.le)) (abs_nonneg _)

theorem column_closure [μ.Regular] {F : ℝ → ℝ} {u : ℝ}
    (hm : Density m) (hk : Density k) (hF : Continuous F)
    (h : ∀ z, ColumnAdmissible z → u ≤ F (columnValue μ m k z))
    (hc : 0 < c) (hz : Measurable z) (hb : ∀ x, z x ∈ Set.Icc c C) :
    u ≤ F (columnValue μ m k z) := by
  obtain ⟨g,hg,hbg,_,he⟩ := clipped_sequence (μ := μ) hc.le hz hb
  have ht := integral_approx (F := fun x y => y*m x) (K := 1)
    hc.le hz hb hg hbg he (fun _ => hm.weighted μ hc.le) (by
      intro x y z _ _
      rw [← sub_mul,abs_mul,abs_of_nonneg (hm.bounds x).1,one_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hm.bounds x).2)
  have ht' := integral_approx (F := fun x y => k x/y) (K := 1/c^2)
    hc.le hz hb hg hbg he (fun _ => hk.divided μ hc)
    (fun x _ _ hy hz => divided_change (hk.bounds x) hc hy.1 hz.1)
  apply ge_of_tendsto (hF.continuousAt.tendsto.comp (ht.mul ht'))
  exact Eventually.of_forall fun n => h (g n) ⟨hg n,c,hc,C,hbg n⟩

def ratio (η : ℝ) (m k : ℝ → ℝ) (x : ℝ) := (√(k x)+η)/(√(m x)+η)

theorem ratio_bounds {η : ℝ} (he : 0 < η) (hm : Density m) (hk : Density k) (x : ℝ) :
    ratio η m k x ∈ Set.Icc (η/(1+η)) ((1+η)/η) := by
  obtain ⟨hm₀,hm₁⟩ := hm.root.bounds x
  obtain ⟨hk₀,hk₁⟩ := hk.root.bounds x
  exact ⟨div_le_div₀ (by positivity) (le_add_of_nonneg_left hk₀) (by positivity)
    (add_le_add hm₁ le_rfl),div_le_div₀ (by positivity) (add_le_add hk₁ le_rfl)
    he (le_add_of_nonneg_left hm₀)⟩

theorem ratio_measurable (η : ℝ) (hm : Density m) (hk : Density k) :
    Measurable (ratio η m k) :=
  (hk.root.measurable.add measurable_const).div (hm.root.measurable.add measurable_const)

theorem ratio_mul {η : ℝ} (he : 0 < η) (hm : Density m) (k : ℝ → ℝ) (x : ℝ) :
    ratio η m k x*m x ≤ √(m x)*√(k x)+η := by
  have hm' := Real.sqrt_le_one.mpr (hm.bounds x).2
  rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h₀ := mul_le_of_le_one_right (Real.sqrt_nonneg (m x)) hm'
  rw [← sq,Real.sq_sqrt (hm.bounds x).1] at h₀
  linarith only [mul_le_mul_of_nonneg_left h₀ he.le,
    congrArg (fun y => y*√(k x)) (Real.sq_sqrt (hm.bounds x).1),
    show 0 ≤ √(m x)*√(k x)*η by positivity,sq_nonneg η]

theorem ratio_value {η : ℝ} (he : 0 < η) (hm : Density m) (hk : Density k)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    columnValue μ m k (ratio η m k) ≤ (affinity μ m k+μ.real Set.univ*η)^2 := by
  let z := ratio η m k
  have h₀ : 0 < η/(1+η) := by positivity
  have hz := ratio_measurable η hm hk
  have hb := ratio_bounds he hm hk
  have hi := (hm.root.mul hk.root).integrable μ
  have h₁ := integral_mono (hm.weighted μ h₀.le hz hb)
    (hi.add (integrable_const η)) (fun x => ratio_mul he hm k x)
  have h₂ := integral_mono (hk.divided μ h₀ hz hb)
    (hi.add (integrable_const η)) (by
      intro x
      change k x/ratio η m k x ≤ √(m x)*√(k x)+η
      rw [show k x/ratio η m k x = ratio η k m x*k x by
        rw [ratio,ratio,div_div_eq_mul_div,div_mul_eq_mul_div,mul_comm],mul_comm (√(m x))]
      exact ratio_mul he hk m x)
  have h₃ : 0 ≤ ∫ x, k x/z x ∂μ := integral_nonneg (fun x => div_nonneg
    (hk.bounds x).1 (h₀.le.trans (hb x).1))
  have h₄ : 0 ≤ ∫ x, z x*m x ∂μ := integral_nonneg (fun x => mul_nonneg
    (h₀.le.trans (hb x).1) (hm.bounds x).1)
  have h := mul_le_mul h₁ h₂ h₃ (h₄.trans h₁)
  simp only [Pi.add_apply] at h
  rw [← sq,integral_add hi (integrable_const η),integral_const,smul_eq_mul] at h
  exact h

theorem column_optimize [μ.Regular] {F : ℝ → ℝ} {u : ℝ}
    (hm : Density m) (hk : Density k) (hF : Continuous F) (hmono : Monotone F)
    (h : ∀ z, ColumnAdmissible z → u ≤ F (columnValue μ m k z)) :
    u ≤ F ((affinity μ m k)^2) := by
  have ht : Tendsto (fun n => (affinity μ m k+μ.real Set.univ*accuracy n)^2)
      atTop (𝓝 ((affinity μ m k)^2)) := by
    simpa using (((accuracy_zero.const_mul (μ.real Set.univ)).const_add (affinity μ m k)).pow 2)
  apply ge_of_tendsto (hF.continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro n
  have he := accuracy_pos n
  exact (column_closure hm hk hF h (by positivity) (ratio_measurable _ hm hk)
    (ratio_bounds he hm hk)).trans (hmono (ratio_value he hm hk μ))

end RegularCapacity.Endpoint
end
