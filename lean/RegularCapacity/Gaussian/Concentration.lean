import RegularCapacity.Gaussian.Transfer
import RegularCapacity.Vendor.SLT.GaussianLipConcen

/-!
# Dimension-free Lipschitz concentration from the SLT Gaussian theorem
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Matrix Spectral
open Smoothing (normal)
open scoped Real
variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n K R ε : ℝ} {d : ℕ}
variable [Fintype ι] [Fintype κ] {A : Ω → Matrix ι κ ℝ}

theorem euclidean_tail : EuclideanTail :=
  fun _ _ _ hd hL hf r hr => GaussianLipConcen.gaussian_lipschitz_concentration hd hL hf r hr

theorem Entries.concentration [IsProbabilityMeasure μ] (ha : Entries μ A n) (hn : 0 < n) :
    Concentration μ A n :=
  transfer euclidean_tail ha hn (Fintype.equivFin _)

end RegularCapacity.Gaussian
end
