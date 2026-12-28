import RegularCapacity.Panel.Law
import RegularCapacity.Slide.Average

/-!
# Adding a small fraction of a single auxiliary sign
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}
variable {m : ℕ}
variable {x y ε : ℝ}
open Warp (error)

def fraction (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

def blend (n : ℕ) (x y : ℝ) := fraction n * x + (1-fraction n)*y

theorem blend_eq (n : ℕ) (x y : ℝ) : blend n x y = y + fraction n * (x-y) := by
  unfold blend
  ring

theorem fraction_pos (n : ℕ) : 0 < fraction n := by unfold fraction; positivity

theorem thin (hε : 0 < ε) : ∃ n : ℕ, fraction n ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  refine ⟨n,(div_le_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mpr ?_⟩
  linarith only [(div_lt_iff₀ hε).mp hn,hε]

def copies {α : Type*} (n : ℕ) (X Y : α) : Fin (n+1) → α :=
  Fin.cons (α := fun _ => α) X (fun _ : Fin n => Y)

theorem cons_eval {α : Type*} (n : ℕ) (X Y : α) (f : α → ℝ) :
    avg (fun i : Fin (n+1) => f (copies n X Y i)) =
      blend n (f X) (f Y) := by
  simp only [avg,copies,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,blend,fraction]
  field_simp
  ring

theorem blend_dist (n : ℕ) (h : |x-y| ≤ a) :
    |blend n x y - y| ≤ fraction n * a := by
  rw [blend_eq,add_sub_cancel_left,abs_mul,abs_of_pos (fraction_pos n)]
  exact mul_le_mul_of_nonneg_left h (fraction_pos n).le

theorem blend_clock (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |blend n x y - y| ≤ fraction n := by
  conv_rhs => rw [← mul_one (fraction n)]
  exact blend_dist n (abs_le.mpr ⟨by linarith only [hx.1,hy.2],
    by linarith only [hx.2,hy.1]⟩)

theorem blend_eval (n : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |blend n x y - y| ≤ 2*fraction n := by
  rw [mul_comm]
  exact blend_dist n ((abs_sub _ _).trans (by linarith only [hx,hy]))

theorem blend_cost (n : ℕ) (x : ℝ) (hy : 0 ≤ y) :
    blend n x y ≤ y + fraction n * x := by
  rw [blend_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ hy) (fraction_pos n).le)

end RegularCapacity.Slide
end

/-!
# One simultaneous choice of tolerances for variance, marginal laws and mean speed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}
variable {m : ℕ}
variable {x y ε : ℝ}
open Warp (error)

variable {δ η : ℝ}

structure Tolerance (ε η a δ : ℝ) : Prop where
  accuracy : 0 < ε
  small : η ≤ ε/100
  square : η ≤ ε^2/100
  width : a ∈ Ioc (0:ℝ) (1/3)
  narrow : 16*a ≤ η
  mesh : δ ∈ Ioc (0:ℝ) (a^2/2)

theorem choose_width (u : Space) (hε : 0 < ε) :
    ∃ η a : ℝ, 0 < η ∧ η ≤ ε/100 ∧ η ≤ ε^2/100 ∧
      a ∈ Ioc (0:ℝ) (1/3) ∧ 16*a ≤ η ∧
      ∀ B : Clock, B.deviation ≤ 16*a → ‖B.embed u - u‖^2 ≤ η/6 := by
  let z := min (ε/100) (ε^2/100)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨a,ha,hn,hb⟩ := control u hz
  exact ⟨z,a,hz,min_le_left _ _,min_le_right _ _,ha,hn,hb⟩

namespace Tolerance
variable (h : Tolerance ε η a δ)
include h

theorem delta : δ ≤ a := by
  nlinarith only [h.mesh.2,h.width.1,h.width.2]

theorem error : η + 4*(δ+δ) ≤ ε := by
  linarith only [h.delta,h.small,h.narrow,h.accuracy]

theorem clock : δ + δ ≤ a^2 := by linarith only [h.mesh.2]

theorem laws : √(20*a) + (2*δ + (√(2*δ) + √δ)) ≤ ε := by
  have hu : √(20*a) ≤ ε/4 := Real.sqrt_le_iff.mpr
    ⟨by linarith only [h.accuracy],by linarith only [h.narrow,h.square,sq_nonneg ε]⟩
  have hv : √(2*δ) ≤ ε/4 := Real.sqrt_le_iff.mpr
    ⟨by linarith only [h.accuracy],by linarith only [h.delta,h.narrow,h.square,h.accuracy, sq_nonneg ε]⟩
  have hw : √δ ≤ √(2*δ) := Real.sqrt_le_sqrt (by linarith only [h.mesh.1])
  linarith only [hu,hv,hw,h.delta,h.small,h.narrow,h.accuracy]

omit h in
theorem auxiliary (hδ : 0 < δ) (u v : Space) :
    ∃ n : ℕ, fraction n ≤ δ ∧ fraction n * Warp.error u v ≤ δ := by
  have hn := Warp.error_nonneg u v
  obtain ⟨n,hh⟩ := thin (show 0 < δ/(1+Warp.error u v) by positivity)
  have hl := (le_div_iff₀ (by positivity : 0 < 1 + Warp.error u v)).mp hh
  exact ⟨n,by linarith only [hl,mul_nonneg (fraction_pos n).le hn],
    by linarith only [hl,fraction_pos n]⟩

end Tolerance

end RegularCapacity.Slide
end
