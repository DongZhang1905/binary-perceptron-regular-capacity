import RegularCapacity.Extension.Changes

/-!
# Radii of the observable Gaussian inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}
open Smoothing (normal)
variable {a b ε : ℝ}

theorem seed_law (p q : ℕ) (s : Side) (j : Fin k) :
    MeasurePreserving (fun z : Raw k p q => seed z.1 s j)
      (experiment k p q) (gauss (dim p q s)) := by
  cases s
  · exact (measurePreserving_eval (fun _ : Fin k => gauss p) j).comp
      (measurePreserving_fst.comp measurePreserving_fst)
  · exact (measurePreserving_eval (fun _ : Fin k => gauss q) j).comp
      (measurePreserving_snd.comp measurePreserving_fst)

theorem seed_size (ha : 0 < a) (s : Side) (j : Fin k) :
    ∀ᶠ w in typical k a, length (seed w.2.1 s j) ≤ 2*√(dim w.1.1 w.1.2 s:ℝ) := by
  let r (d : ℕ × ℕ) := dim d.1 d.2 s
  have ht : Tendsto r (regime a) atTop := by
    cases s
    · exact m_top ha
    · exact n_top a
  have hi := sample_mean (μ := fun d => experiment k d.1 d.2) (ν := normal)
    (X := fun d z => seed z.1 s j) (g := fun x => x^2)
    ht (fun d => seed_law d.1 d.2 s j) (measurable_id.pow_const 2) Smoothing.square.integrable_sq
  have hm : ∫ x, x^2 ∂normal = 1 := by
    simpa using Positive.gauss_square (v := 1) (μ := normal) (X := id) (MeasurePreserving.id _).hasLaw
  rw [hm] at hi
  have hd : Tendsto (fun w : Space k => (r w.1 : ℝ)) (typical k a) atTop :=
    (tendsto_natCast_atTop_atTop.comp ht).comp high_dim
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    hi.eventually_le_const (show (1:ℝ) < 4 by norm_num)] with w hn hw
  change energy (seed w.2.1 s j)/(r w.1:ℝ) ≤ 4 at hw
  have hs := Real.sqrt_le_sqrt ((div_le_iff₀ hn).mp hw)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by norm_num] at hs
  exact hs

def radius (a : ℝ) := 2*(√a+1)

theorem radius_one (a : ℝ) : 1 ≤ radius a := by
  unfold radius;linarith [Real.sqrt_nonneg a]

theorem shape (a : ℝ) (k : ℕ) :
    ∀ᶠ w in typical k a, √(w.1.1:ℝ) ≤ (√a+1)*√(w.1.2:ℝ) := by
  have ht : Tendsto (fun w : Space k => (w.1.2:ℝ)) (typical k a) atTop :=
    (tendsto_natCast_atTop_atTop.comp (n_top a)).comp high_dim
  have hd : Tendsto (fun w : Space k => √(ratio w.1)) (typical k a) (𝓝 (√a)) :=
    (aspect a).sqrt.comp high_dim
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hd.eventually_le_const (lt_add_one _)] with w hn hw
  rw [ratio,Real.sqrt_div (by positivity)] at hw
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hn)).mp hw

end RegularCapacity.Extension
end

/-!
# Projection agrees with the initializer with high probability
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}
open Smoothing (normal)
variable {a b ε : ℝ}

theorem typical_region (ha : 0 < a) (k : ℕ) :
    ∀ᶠ w in typical k a, Region (level a) (radius a) w.2.1 (scaled w.1.2 w.2.2) := by
  have h₁ := eventually_all.mpr (seed_size (k := k) ha .row)
  have h₂ := eventually_all.mpr (seed_size (k := k) ha .col)
  filter_upwards [shape a k,raw_bound k a,h₁,h₂] with w hw he hrow hcol
  have hb : 2*√(w.1.1:ℝ) ≤ radius a * √(w.1.2:ℝ) := by
    rw [radius,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  refine ⟨le_trans ?_ hb,he,fun s j => ?_⟩
  · linarith [Real.sqrt_nonneg w.1.1]
  cases s
  · exact (hrow j).trans hb
  · refine (hcol j).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    unfold radius;linarith [Real.sqrt_nonneg a]

theorem typical_agreement (ha : 0 < a) (P : Code k s) :
    ∀ᶠ w in typical k a, extend (level a) (radius a) P w.2.1 (scaled w.1.2 w.2.2) = output P w.2 := by
  filter_upwards [typical_region ha k] with w hw
  exact unchanged (level_nonneg _) (zero_le_one.trans (radius_one _)) hw P

end RegularCapacity.Extension
end
