import RegularCapacity.Sobolev.Window

/-!
# The weak limit has a locally absolutely continuous primitive
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sobolev

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped Real InnerProductSpace
variable {f g : ℝ → ℝ} {a b C : ℝ}

theorem continuous (hf : MemLp f 2 normal) : Continuous (primitive f) :=
  intervalIntegral.continuous_primitive (local_interval hf) 0

theorem absolute (hf : MemLp f 2 normal) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (primitive f) a b := by
  let r := max |a| |b|
  have ha : |a| ≤ r := le_max_left _ _
  have hb : |b| ≤ r := le_max_right _ _
  have hr := (abs_nonneg a).trans ha
  have hi := local_interval hf (-r) r
  have hz : (0:ℝ) ∈ uIcc (-r) r := by
    rw [uIcc_of_le (neg_le_self hr)]
    exact ⟨neg_nonpos.2 hr,hr⟩
  apply (hi.absolutelyContinuousOnInterval_intervalIntegral hz).mono
  rw [uIcc_of_le (neg_le_self hr),uIcc]
  exact Icc_subset_Icc (le_min (abs_le.mp ha).1 (abs_le.mp hb).1)
    (max_le (abs_le.mp ha).2 (abs_le.mp hb).2)

theorem derivative (hf : MemLp f 2 normal) : deriv (primitive f) =ᵐ[volume] f := by
  have h : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Icc (-(n:ℝ)) n →
      HasDerivAt (primitive f) (f x) x := by
    refine ae_all_iff.2 (fun n => ?_)
    have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hd := (local_interval hf (-(n:ℝ)) n).ae_hasDerivAt_integral
    rw [uIcc_of_le (neg_le_self h₀)] at hd
    exact hd.mono fun x hx h' => hx h' 0 ⟨neg_nonpos.2 h₀,h₀⟩
  filter_upwards [h] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact (hx n (abs_le.1 hn.le)).deriv

theorem energy_eq (hf : MemLp f 2 normal) :
    MemLp (deriv (primitive f)) 2 normal ∧ energy (deriv (primitive f)) = energy f := by
  have he : deriv (primitive f) =ᵐ[normal] f :=
    (derivative hf).filter_mono
      (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
  exact ⟨hf.ae_eq he.symm,integral_congr_ae (he.pow_const 2)⟩

theorem fundamental (hf : Differentiable ℝ f) (hc : Continuous (deriv f))
    (ho : Function.Odd f) (x : ℝ) : primitive (deriv f) x = f x := by
  rw [primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => (hf y).hasDerivAt) (hc.intervalIntegrable _ _),ho.map_zero,sub_zero]

end RegularCapacity.Sobolev
end
