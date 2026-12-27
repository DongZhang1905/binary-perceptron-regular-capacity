import RegularCapacity.NormalGrid.Area
import RegularCapacity.FlowLP.Atoms

/-!
# The leftover atom and the second-moment cost outside the grid
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open Real (exp)
open scoped Real
variable {m : ℕ}
variable {D : ℝ → Symbol m} {x : ℝ} {i : Bin m}

theorem Allocation.law (h : Allocation m D) (hm : 0 < m) (i : Symbol m) :
    FlowLP.mass normal D i = prob m i := by
  cases i with
  | some i => exact h.mass i
  | none =>
    have hl := FlowLP.normalized (μ := normal) h.meas
    have hi : (∑ j : Symbol m, (prob m j:ℝ)) = 1 := by exact_mod_cast total_prob hm
    rw [Fintype.sum_option] at hl hi
    have he (i : Bin m) : FlowLP.mass normal D (some i) = prob m (some i) := h.mass i
    simp only [he] at hl
    linarith only [hl,hi]

theorem Allocation.unique (h : Allocation m D) (hm : 0 < m) (hx : x ∈ region m i) :
    D x = some i ∨ D x = none := by
  cases he : D x with
  | none => exact Or.inr rfl
  | some j =>
    have ha : x ∈ region m j := h.place j he
    by_cases hj : i = j
    · rw [hj]; exact Or.inl rfl
    exact (Set.disjoint_left.mp (disjoint hm hj) hx ha).elim

theorem Allocation.outside (h : Allocation m D) (hm : 0 < m) (hx : x ∉ middleSet m) :
    D x = none := by
  cases he : D x with
  | none => rfl
  | some j =>
    have hs : x ∈ ⋃ j, region m j := mem_iUnion.mpr ⟨j,h.place j he⟩
    rw [cover hm] at hs
    exact (hx hs).elim

def sample (D : ℝ → Symbol m) (x : ℝ) := (value m (D x):ℝ)

def cost (D : ℝ → Symbol m) (x : ℝ) := (x - sample D x)^2

theorem Allocation.integrable (h : Allocation m D) : Integrable (cost D) normal := by
  have hs : MemLp (sample D) 2 normal := by
    rw [memLp_two_iff_integrable_sq]
    · exact FlowLP.int_finite h.meas (fun j => (value m j:ℝ)^2)
    exact ((measurable_of_countable (fun j => (value m j:ℝ))).comp h.meas).aestronglyMeasurable
  exact (Smoothing.square.sub hs).integrable_sq

theorem tail_bound (hm : 0 < m) :
    (∫ x in (middleSet m)ᶜ, x^2 ∂normal) ≤ 96/(rad m:ℝ)^2 := by
  have hr : (0:ℝ) < rad m := by exact_mod_cast rad_pos hm
  have ha : Integrable exp normal := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have hb : Integrable (fun x => exp (-x)) normal := by
    simpa only [neg_one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have hea : (∫ x, exp x ∂normal) = exp (1/2) := by
    simpa [mgf] using mgf_gaussianReal Smoothing.standard 1
  have heb : (∫ x, exp (-x) ∂normal) = exp (1/2) := by
    simpa [mgf] using mgf_gaussianReal Smoothing.standard (-1)
  let f := fun x => 24*(exp x + exp (-x))/(rad m:ℝ)^2
  have hf : Integrable f normal := ((ha.add hb).const_mul _).div_const _
  have hh := setIntegral_mono_on square_int.integrableOn hf.integrableOn (meas_middle m).compl
    (fun _ hx => out_power hr (outside hx))
  refine hh.trans ((setIntegral_le_integral hf (ae_of_all _ fun x => ?_)).trans ?_)
  · unfold f; positivity
  unfold f
  rw [integral_div,integral_const_mul,integral_add ha hb,hea,heb]
  exact div_le_div_of_nonneg_right (by linarith only [exp_half]) (sq_nonneg _)

end RegularCapacity.NormalGrid
end

/-!
# Quadratic loss on clipped bins and the full normal coupling
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open Real (exp)
open scoped Real
variable {m : ℕ}
variable {D : ℝ → Symbol m} {x : ℝ} {i : Bin m}

theorem rep_sq (hm : 0 < m) (j : Bin m) :
    (representative m j:ℝ)^2 * NormalGrid.law m j ≤
      2*((∫ x in region m j, x^2 ∂normal) + (gap m:ℝ)^2 * NormalGrid.law m j) := by
  let a : ℝ := representative m j
  have h : (∫ _ in region m j, a^2 ∂normal) ≤
      ∫ x in region m j, 2*(x^2+(gap m:ℝ)^2) ∂normal := by
    refine setIntegral_mono_on (integrable_const _).integrableOn
      ((square_int.add (integrable_const _)).const_mul 2).integrableOn
      (measurable_region m j) ?_
    intro x hx
    have he := pow_le_pow_left₀ (abs_nonneg _) (distance hm hx).2 2
    rw [sq_abs] at he
    unfold a
    linarith only [he,sq_nonneg (2*x-(representative m j:ℝ))]
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_add square_int.integrableOn (integrable_const _).integrableOn,
    setIntegral_const,smul_eq_mul] at h
  unfold law
  simpa only [a,mul_comm (normal.real (region m j))] using h

def discarded (D : ℝ → Symbol m) (i : Bin m) := region m i \ {x | D x = some i}

theorem Allocation.lost (h : Allocation m D) (hm : 0 < m) (i : Bin m) :
    normal.real (discarded D i) ≤ 6*(buffer m:ℝ)*NormalGrid.law m i := by
  rw [discarded,measureReal_sdiff (h.place i) (show MeasurableSet {x | D x = some i} from h.meas (measurableSet_singleton _)),h.mass i]
  change NormalGrid.law m i - (prob m (some i):ℝ) ≤ _
  linarith only [(share hm i).1]

theorem Allocation.local_cost (h : Allocation m D) (hm : 0 < m) (i : Bin m) :
    (∫ x in region m i, cost D x ∂normal) ≤
      (gap m:ℝ)^2 * NormalGrid.law m i + 2*(6*(buffer m:ℝ)) *
        ((∫ x in region m i, x^2 ∂normal) + (gap m:ℝ)^2 * NormalGrid.law m i) := by
  let E := discarded D i
  let r : ℝ := representative m i
  have hE : MeasurableSet E :=
    (measurable_region m i).diff (h.meas (measurableSet_singleton _))
  let f := E.indicator (fun _ => r^2)
  have hf : Integrable f normal := (integrable_const _).indicator hE
  have hh : (∫ x in region m i, cost D x ∂normal) ≤
      ∫ x in region m i, (gap m:ℝ)^2 + f x ∂normal := by
    apply setIntegral_mono_on h.integrable.integrableOn
      ((integrable_const _).add hf).integrableOn (measurable_region m i)
    intro x hx
    obtain ⟨hl,hu⟩ := distance hm hx
    rcases h.unique hm hx with hj|hj
    · have hz : x ∉ E := fun hx' => hx'.2 hj
      have ha := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at ha
      simpa [cost,sample,hj,value,f,hz] using ha
    have hz : x ∈ E := ⟨hx,by simp [hj]⟩
    have ha := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,sq_abs] at ha
    simpa [cost,sample,hj,value,f,hz,r] using
      (ha.trans (le_add_of_nonneg_left (sq_nonneg (gap m:ℝ))))
  have hfi := setIntegral_le_integral (s := region m i) hf
    (ae_of_all _ fun x => indicator_nonneg (fun _ _ => sq_nonneg r) _)
  rw [integral_add (integrable_const _).integrableOn hf.integrableOn,
    setIntegral_const,smul_eq_mul,mul_comm] at hh
  have htot : (∫ x, f x ∂normal) = normal.real E * r^2 := by
    rw [show f = E.indicator (fun _ => r^2) from rfl,integral_indicator hE,
      setIntegral_const,smul_eq_mul]
  rw [htot] at hfi
  refine hh.trans (add_le_add le_rfl (hfi.trans ?_))
  have h₁ := mul_le_mul_of_nonneg_right (h.lost hm i) (sq_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_left (rep_sq hm i)
    (show 0 ≤ 6*(buffer m:ℝ) by have := buffer_pos hm;positivity)
  unfold E r
  linarith only [h₁,h₂]

theorem Allocation.on_grid (h : Allocation m D) (hm : 0 < m) :
    (∫ x in middleSet m, cost D x ∂normal) ≤
    (gap m:ℝ)^2 + 2*(6*(buffer m:ℝ))*(1+(gap m:ℝ)^2) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => h.local_cost hm j
  rw [← integral_iUnion_fintype (measurable_region m) (disjoint hm)
      (fun _ => h.integrable.integrableOn),cover hm,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,sum_area hm,
    ← integral_iUnion_fintype (measurable_region m) (disjoint hm)
      (fun _ => square_int.integrableOn),cover hm] at he
  have hn : normal.real (middleSet m) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hl := mul_le_of_le_one_right (sq_nonneg (gap m:ℝ)) hn
  have hu := (setIntegral_le_integral (s := middleSet m) square_int
    (ae_of_all _ fun _ => sq_nonneg _)).trans_eq Smoothing.second
  exact he.trans (add_le_add hl (mul_le_mul_of_nonneg_left (add_le_add hu hl)
    (by have := buffer_pos hm;positivity)))

theorem Allocation.l2 (h : Allocation m D) (hm : 0 < m) :
    (∫ x, (x - sample D x)^2 ∂normal) ≤ (1/(m:ℝ))^2 := by
  have htail : (∫ x in (middleSet m)ᶜ, cost D x ∂normal) =
      ∫ x in (middleSet m)ᶜ, x^2 ∂normal := by
    apply setIntegral_congr_fun (meas_middle m).compl
    intro x hx
    simp [cost,sample,h.outside hm hx,value]
  have hh := add_le_add (h.on_grid hm) (htail.le.trans (tail_bound hm))
  rw [integral_add_compl (meas_middle m) h.integrable] at hh
  exact hh.trans (allowance hm)

end RegularCapacity.NormalGrid
end

/-!
# A measurable coupling for the executable rational input law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open Real (exp)
open scoped Real
variable {m : ℕ}

theorem coupling (hm : 0 < m) :
    ∃ D : ℝ → Symbol m, Measurable D ∧
      (∀ i, FlowLP.mass normal D i = (prob m i:ℝ)) ∧
      (∫ x, (x - value m (D x))^2 ∂normal) ≤ (1/(m:ℝ))^2 := by
  obtain ⟨D,h⟩ := allocate hm
  exact ⟨D,h.meas,h.law hm,h.l2 hm⟩

end RegularCapacity.NormalGrid
end
