import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination

/-!
# Positive separating functionals on finitely many tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open Filter Topology Set
variable {ι α β : Type*}

theorem positive {f : (ι → ℝ) →L[ℝ] ℝ} {v : ℝ} (h : ∀ y ∈ Ici 0, v < f y)
    {y : ι → ℝ} (hy : 0 ≤ y) : 0 ≤ f y := by
  by_contra! hneg
  have hv : v < 0 := by simpa using h 0 (mem_Ici.2 le_rfl)
  have hh := h ((v/f y) • y) (smul_nonneg (div_nonneg_of_nonpos hv.le hneg.le) hy)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hneg.ne] at hh
  exact lt_irrefl v hh

theorem coordinates [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have h : (∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ)) := congrArg f h.symm
    _ = _ := by simp [map_sum,map_smul,mul_comm]

theorem weights [Fintype ι] {S : Set (ι → ℝ)} (hs : S.Nonempty)
    (hc : Convex ℝ S) (hk : IsCompact S) (hd : Disjoint S (Ici 0)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ x ∈ S, (∑ i, w i * x i) < 0 := by
  classical
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
    hc hk (convex_Ici 0) isClosed_Ici hd
  have hv' : v < 0 := by simpa using hv 0 (mem_Ici.2 le_rfl)
  let w := fun i => f (Pi.single i 1)
  have hn (i : ι) : 0 ≤ w i := positive hv (Pi.single_nonneg.mpr zero_le_one)
  have hp : 0 < ∑ i, w i := by
    refine Finset.sum_pos' (fun i _ => hn i) ?_
    by_contra! h
    have hz (i : ι) : w i = 0 := le_antisymm (h i (Finset.mem_univ i)) (hn i)
    obtain ⟨x,hx⟩ := hs
    have hx' := (hu x hx).trans (huv.trans hv')
    rw [coordinates] at hx'
    change (∑ i, w i*x i) < 0 at hx'
    simp [hz] at hx'
  refine ⟨fun i => (∑ j, w j)⁻¹*w i, fun i => mul_nonneg (inv_nonneg.mpr hp.le) (hn i),
    by rw [← Finset.mul_sum,inv_mul_cancel₀ hp.ne'],fun x hx => ?_⟩
  simp_rw [mul_assoc,← Finset.mul_sum]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hp)
    ((coordinates f x).symm.trans_lt ((hu x hx).trans (huv.trans hv')))

end RegularCapacity.Static
end
