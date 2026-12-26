import RegularCapacity.Extension.Coordinate

/-!
# The Euclidean distance on all raw Gaussian entries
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

def distance (z w : Raw k p q) : ℝ := √(normF (of z.2 - of w.2)^2 +
  normF (of z.1.1 - of w.1.1)^2 + normF (of z.1.2 - of w.1.2)^2)

theorem distance_self (z : Raw k p q) : distance z z = 0 := by
  simp [distance,normF,frobSq,energy]

theorem distance_cont (z : Raw k p q) : Continuous (fun w => distance w z) := by
  have hm : Continuous (fun w : Raw k p q => of w.2) := continuous_snd
  have hp : Continuous (fun w : Raw k p q => of w.1.1) := continuous_fst.fst
  have hq : Continuous (fun w : Raw k p q => of w.1.2) := continuous_fst.snd
  exact ((((continuous_F.comp (hm.sub continuous_const)).pow 2).add
    ((continuous_F.comp (hp.sub continuous_const)).pow 2)).add
    ((continuous_F.comp (hq.sub continuous_const)).pow 2)).sqrt

theorem scaled_gap (X Y : Rect p q) :
    normF (scaled q X - scaled q Y) * √(q:ℝ) ≤ normF (of X - of Y) := by
  by_cases h : 0 < (q:ℝ)
  · rw [scaled,scaled,← smul_sub,normF_smul,abs_of_pos (by positivity : 0 < (√(q:ℝ))⁻¹)]
    exact le_of_eq (by field_simp)
  have hz := le_antisymm (not_lt.mp h) (Nat.cast_nonneg q)
  rw [hz,Real.sqrt_zero,mul_zero]
  exact Real.sqrt_nonneg _

theorem aux_gap (X Y : Rect k q) (j : Fin k) :
    gap (X j) (Y j) ≤ normF (of X - of Y) := by
  apply Real.sqrt_le_sqrt
  rw [← frobSq_transpose,frobSq,transpose_transpose]
  exact Finset.single_le_sum (f := fun t => energy ((of X - of Y) t))
    (fun i _ => energy_nonneg _) (Finset.mem_univ j)

theorem distance_change (z w : Raw k p q) :
    Change z.1 w.1 (scaled q z.2) (scaled q w.2) (distance z w) := by
  refine ⟨Real.sqrt_nonneg _,(scaled_gap _ _).trans ?_,fun s j => ?_⟩
  · exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (normF (of z.1.1 - of w.1.1)),sq_nonneg (normF (of z.1.2 - of w.1.2))])
  cases s
  · exact (aux_gap z.1.1 w.1.1 j).trans (Real.le_sqrt_of_sq_le
      (by linarith [sq_nonneg (normF (of z.2 - of w.2)),sq_nonneg (normF (of z.1.2 - of w.1.2))]))
  exact (aux_gap z.1.2 w.1.2 j).trans (Real.le_sqrt_of_sq_le
    (by linarith [sq_nonneg (normF (of z.2 - of w.2)),sq_nonneg (normF (of z.1.1 - of w.1.1))]))

end RegularCapacity.Extension
end

/-!
# Uniform regularity and exact normalization for fixed programs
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

abbrev Inputs (k : ℕ) := ∀ p q : ℕ, Raw k p q → Vec q

structure Regular (L : ℝ) (F : Inputs k) : Prop where
  nonneg : 0 ≤ L
  exact_size : ∀ p q z, energy (F p q z) = q
  lip : ∀ p q z w, gap (F p q z) (F p q w) ≤ L * distance z w

theorem Regular.continuous {F : Inputs k} (h : Regular L F) (p q : ℕ) :
    Continuous (F p q) := by
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun w => L*distance w z) (𝓝 z) (𝓝 0) := by
    simpa only [Pi.mul_apply,distance_self,mul_zero] using!
      ((continuous_const (y := L)).mul (distance_cont z)).tendsto z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun w => ?_)
  rw [Real.dist_eq]
  exact (coord_bound _ j).trans (h.lip p q w z)

theorem Regular.mean {F : Inputs k} (h : Regular L F) (p q : ℕ) (μ : Measure (Raw k p q))
    [IsProbabilityMeasure μ] : (∫ z, energy (F p q z) ∂μ) = q := by
  simp [h.exact_size]

theorem Regular.frozen {F : Inputs k} (h : Regular L F) (e : Tape k p q) (X Y : Rect p q) :
    gap (F p q (e,X)) (F p q (e,Y)) ≤ L * normF (of X - of Y) := by
  have hd : distance (e,X) (e,Y) = normF (of X - of Y) := by
    have hz {m : ℕ} : normF (0 : Mat k m) = 0 := by simp [normF,frobSq,energy]
    simp only [distance,sub_self,hz,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (Real.sqrt_nonneg _)
  exact hd ▸ h.lip p q (e,X) (e,Y)

def approx (a θ : ℝ) (P : Code k .col) : Inputs k := fun _ q z =>
  sphere θ (extend (level a) (radius a) P z.1 (scaled q z.2))

theorem regular (a : ℝ) {θ : ℝ} (hp : 0 < θ) (hθ : θ ≤ 1) (P : Code k .col) :
    ∃ L, Regular L (approx a θ P) := by
  obtain ⟨J,L,h⟩ := estimate (level_nonneg a) (radius_one a) P
  refine ⟨(1+1/θ)*L,mul_nonneg (by positivity) h.lip_nonneg,fun p q z =>
    sphere_energy hp hθ _,fun p q z w => ?_⟩
  rw [mul_assoc]
  exact (sphere_lip hp hθ _ _).trans (mul_le_mul_of_nonneg_left
    (h.global (level_nonneg _) (zero_le_one.trans (radius_one _)) (distance_change z w)) (by positivity))

end RegularCapacity.Extension
end

/-!
# Choosing the normalization accuracy before the dimension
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

theorem sphere_parameters (he : 0 < ε) :
    ∃ θ > 0, θ ≤ 1 ∧ θ+√(2*θ) ≤ ε/4 := by
  let θ := min 1 (min (ε/8) (ε^2/128))
  refine ⟨θ,by unfold θ;positivity,min_le_left _ _,?_⟩
  have h : θ ≤ ε/8 ∧ θ ≤ ε^2/128 := le_min_iff.mp (min_le_right _ _)
  have hs : √(2*θ) ≤ ε/8 := Real.sqrt_le_iff.mpr ⟨by positivity,by linarith [h.2]⟩
  linarith [h.1]

theorem large_columns (k : ℕ) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ w in typical k a, 0 < w.1.2 ∧ 2 ≤ (ε/4)*√(w.1.2:ℝ) := by
  have ht : Tendsto (fun w : Space k => (w.1.2:ℝ)) (typical k a) atTop :=
    (tendsto_natCast_atTop_atTop.comp (n_top a)).comp high_dim
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop ((2/(ε/4))^2))] with w hn hg
  exact ⟨by exact_mod_cast hn,(div_le_iff₀' (by positivity)).mp (Real.le_sqrt_of_sq_le hg)⟩

theorem sphere_error {θ : ℝ} {x y : Vec q} (hq : 0 < q) (hp : 0 < θ)
    (hθ : θ ≤ 1) (hs : θ+√(2*θ) ≤ ε/4) (hl : 2 ≤ (ε/4)*√(q:ℝ))
    (hy : ∀ j, |y j| = 1) (hd : rms q (y-x) < (ε/2)/(1+1/θ)) :
    gap (sphere θ x) y < ε*√(q:ℝ) := by
  apply (sphere_close hq hp hθ hy x).trans_lt
  have hn : 0 < √(q:ℝ) := by positivity
  have ht := (lt_div_iff₀' (by positivity)).mp hd
  rw [rms,← mul_div_assoc] at ht
  have hh := (div_lt_iff₀ hn).mp ht
  rw [gap]
  linarith only [hh,hl,mul_le_mul_of_nonneg_right hs hn.le]

end RegularCapacity.Extension
end

/-!
# A single program coupling the signs and a regular map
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

/-- The margin is chosen before the tolerance. The program and its regular
approximation are chosen before the dimensions. -/
theorem regular_initializer (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ ε > 0, ∃ k : ℕ, ∃ P : Code k .col, ∃ L : ℝ, ∃ F : Inputs k,
      Regular L F ∧ ∀ᶠ w in typical k a,
        (∀ j, |result P w.2 j| = 1) ∧
        gap (F w.1.1 w.1.2 w.2) (result P w.2) < ε*√(w.1.2:ℝ) ∧
        rms w.1.2 (residual (output P w.2)) < ε ∧
        rms w.1.2 (Empirical.deficit b (scaled w.1.2 w.2.2 *ᵥ result P w.2)) < ε := by
  obtain ⟨b,hb,h₀⟩ := signed_initializer ha h
  refine ⟨b,hb,fun ε he => ?_⟩
  obtain ⟨θ,hp,hθ,hs⟩ := sphere_parameters he
  obtain ⟨k,P,hP⟩ := h₀ (min ε ((ε/2)/(1+1/θ))) (by positivity)
  obtain ⟨L,hL⟩ := regular a hp hθ P
  refine ⟨k,P,L,_,hL,?_⟩
  filter_upwards [hP,typical_agreement ha P,large_columns k a he] with w hw hg hn
  obtain ⟨hr,hd⟩ := lt_min_iff.mp hw.2.1
  refine ⟨hw.1,?_,hr,(lt_min_iff.mp hw.2.2).1⟩
  unfold approx
  erw [hg]
  refine sphere_error hn.1 hp hθ hs hn.2 hw.1 ?_
  erw [result,residual_eq]
  exact hd

end RegularCapacity.Extension
end
