import RegularCapacity.Obstruction.Clipping
import RegularCapacity.Spectral.Separation

/-!
# Concentration of the minimum without a union bound over signings
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {D : Ω → Matrix ι κ ℝ} {F : Matrix ι κ ℝ → κ → ℝ}

/-- Scale for fluctuations in the original Gaussian coordinates. -/
def scale (m n L : ℝ) := L/√n + 1/√m

theorem scale_eq (m L : ℝ) (hn : 0 < n) : scale m n L = modulus m n L/√n := by
  rw [scale,modulus,add_div]
  congr 1
  field_simp

def tail (u : ℝ) := 2*Real.exp (-(u^2/2))

def Centered (μ : Measure Ω) (f : Ω → ℝ) (w c : ℝ) :=
  ∀ u : ℝ, 0 < u → risk μ (fun ω => |f ω - c| ≤ u*w) ≤ tail u

theorem cost_center [IsFiniteMeasure μ] (hm : 0 < m) (hn : 0 < n) (hc : (Fintype.card ι : ℝ) = m)
    (hd : (Fintype.card κ : ℝ) = n) (hl : 0 ≤ L)
    (hF : LipschitzOutput n L F) (hD : Concentration μ D n) :
    ∃ c, Centered μ (fun ω => cost m n (D ω) (F (D ω))) (scale m n L) c := by
  let k := modulus m n L
  have hk : 0 < k := modulus_pos hm hn hl
  let f X := cost m n X (F X)/k
  have h : ∀ X Y, |f X - f Y| ≤ √(frobSq (X-Y)) := by
    intro X Y
    rw [show f X-f Y = (cost m n X (F X)-cost m n Y (F Y))/k from
      (sub_div _ _ _).symm,abs_div,abs_of_pos hk]
    apply (div_le_iff₀ hk).2
    rw [mul_comm]
    exact lipschitz_cost hm hn hc hd hF X Y
  obtain ⟨d,hd'⟩ := hD f h
  refine ⟨d*k,fun u hu => ?_⟩
  have he : concentrationTail n (u/√n) = tail u := by
    have he : n*(u/√n)^2 = u^2 := by rw [div_pow,Real.sq_sqrt hn.le]; field_simp
    rw [concentrationTail,he,tail]
  rw [← he]
  apply risk_transfer (hd' (u/√n) (by positivity))
  intro ω hω
  have hle := mul_le_mul_of_nonneg_right hω hk.le
  rw [← abs_of_pos hk,← abs_mul,abs_of_pos hk,sub_mul] at hle
  simp only [f,div_mul_cancel₀ _ hk.ne'] at hle
  rw [scale_eq m L hn,show u*(modulus m n L/√n) = u/√n*k by dsimp [k]; ring]
  exact hle

end RegularCapacity.Obstruction
end
