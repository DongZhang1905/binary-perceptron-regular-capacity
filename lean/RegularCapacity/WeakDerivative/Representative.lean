import RegularCapacity.WeakDerivative.Constant

/-!
# Recover the actual monotone odd profile and its Gaussian Sobolev energy
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.WeakDerivative

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped ContDiff
variable {f g p F : ℝ → ℝ} {a b l r x y u v c : ℝ}

theorem identity (hf : Monotone f) (ho : Function.Odd f) (hv : MemLp f 2 normal)
    (hg : MemLp g 2 normal) (hw : IsWeak f g) : f = Sobolev.primitive g := by
  have hi := Sobolev.local_interval hv
  have hz := subtract hw hg hi
  have hc := Sobolev.continuous hg
  have h := compare hf hc hz (fun x y => (hi x y).sub (hc.intervalIntegrable _ _))
  funext x
  have he := le_antisymm (h 0 x) (h x 0)
  simpa [ho.map_zero,Sobolev.primitive,sub_eq_zero] using he

theorem regular (hf : Monotone f) (ho : Function.Odd f) (hv : MemLp f 2 normal)
    (hg : MemLp g 2 normal) (hw : IsWeak f g) :
    (∀ x y, AbsolutelyContinuousOnInterval f x y) ∧
      MemLp (deriv f) 2 normal ∧ energy (deriv f) = energy g := by
  rw [identity hf ho hv hg hw]
  exact ⟨Sobolev.absolute hg,Sobolev.energy_eq hg⟩

theorem unique (hf : Monotone f) (ho : Function.Odd f) (hv : MemLp f 2 normal)
    (hg : MemLp g 2 normal) (hw : IsWeak f g) : deriv f =ᵐ[normal] g := by
  rw [identity hf ho hv hg hw]
  exact (Sobolev.derivative hg).filter_mono
    (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le

end RegularCapacity.WeakDerivative
end
