import RegularCapacity.Endpoint.Affinity
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous compactly supported drift tests

For positive clock speed the duality gap is the squared distance
to the unconstrained optimizer in the row law. At zero speed the
zero test suffices for the inequality, using the convention 0/0 = 0.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology
variable {μ : Measure ℝ} {g l : ℝ → ℝ} {P : ℝ}

def driftValue (μ : Measure ℝ) (P : ℝ) (g l : ℝ → ℝ) : ℝ :=
  ∫ x, 2*l x*g x-P*l x^2 ∂μ

theorem drift_gap (hp : 0 < P) (hg : MemLp g 2 μ) (hl : MemLp l 2 μ) :
    driftValue μ P g l = (∫ x, (g x)^2 ∂μ)/P -
      P*(∫ x, (g x/P-l x)^2 ∂μ) := by
  have hh : MemLp (fun x => g x/P) 2 μ := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using hg.const_smul P⁻¹
  have he : Integrable (fun x => (g x/P-l x)^2) μ := (hh.sub hl).integrable_sq
  rw [driftValue,← integral_div,← integral_const_mul,
    ← integral_sub (hg.integrable_sq.div_const _) (he.const_mul _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  field_simp
  ring

theorem approx_two [μ.Regular] (hg : MemLp g 2 μ) {ε : ℝ} (he : 0 < ε) :
    ∃ l, Continuous l ∧ HasCompactSupport l ∧ MemLp l 2 μ ∧
      (∫ x, (g x-l x)^2 ∂μ) ≤ ε := by
  have hh : MemLp g (ENNReal.ofReal (2:ℝ)) μ := by simpa using hg
  obtain ⟨l,hk,ht,hc,hl⟩ :=
    MemLp.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0:ℝ) < 2) hh he
  exact ⟨l,hc,hk,by simpa using hl,by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using ht⟩

theorem drift_optimize [μ.Regular] {F : ℝ → ℝ} {u : ℝ}
    (hp : 0 ≤ P) (hg : MemLp g 2 μ)
    (hF : Continuous F)
    (h : ∀ l, Continuous l → HasCompactSupport l → F (driftValue μ P g l) ≤ u) :
    F ((∫ x, (g x)^2 ∂μ)/P) ≤ u := by
  rcases hp.eq_or_lt with h₀|hp
  · subst P
    simpa [driftValue] using h (fun _ => 0) continuous_const HasCompactSupport.zero
  have hh : MemLp (fun x => g x/P) 2 μ := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using hg.const_smul P⁻¹
  choose l hl hk hi he using fun n => approx_two hh (accuracy_pos n)
  have ht : Tendsto (fun n => ∫ x, (g x/P-l n x)^2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) he accuracy_zero
  have hd : Tendsto (fun n => driftValue μ P g (l n)) atTop (𝓝 ((∫ x, (g x)^2 ∂μ)/P)) := by
    simp only [drift_gap hp hg (hi _)]
    simpa using (tendsto_const_nhds (x := (∫ x, (g x)^2 ∂μ)/P)).sub (ht.const_mul P)
  exact le_of_tendsto (hF.continuousAt.tendsto.comp hd)
    (Eventually.of_forall (fun n => h (l n) (hl n) (hk n)))

end RegularCapacity.Endpoint
end
