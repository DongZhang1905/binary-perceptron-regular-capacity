import RegularCapacity.Midpoint.Projection
import RegularCapacity.Bridge.Local

/-!
# Local midpoint convexity of the remaining column budget
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Midpoint

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {M N K : Law} {F H : Signal}
variable {x y z : ℝ} {P : Columns.Path}

open Projection

theorem antitone (P : Columns.Path) (hxy : x ≤ y) (hy : y ≤ 1) :
    capacityAt P.h y ≤ capacityAt P.h x := by
  rw [split_at P hxy hy,← mass_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem balance (hp : Full P) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (hl : Stationary P x y) (hr : Stationary P y z) (hs : Stationary P x z)
    (he : spent P x y = spent P y z) : 2*y ≤ x+z := by
  have hxz := hxy.trans hyz
  have hy := hyz.le.trans hz
  obtain ⟨F,hf,ef⟩ := exists_link hp hx hxy hy hl
  obtain ⟨H,hh,eh⟩ := exists_link hp (hx.trans hxy.le) hyz hz hr
  let a : ℝ := √(1/2)
  have ha : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have ha' : a^2 + a^2 = 1 := by rw [ha]; norm_num
  have hm : mass P x y = mass P y z := by unfold mass; rw [he]
  have sum : spent P x z = spent P x y + spent P y z := by
    linarith only [split_at P hxy.le hy,split_at P hyz.le hz,split_at P hxz.le hz]
  have hc : mass P x z ≤ a * score (P.state x) F + a * score (P.state y) H := by
    rw [ef,eh,hm,← add_mul]
    apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
    change mass P x z ^ 2 ≤ ((a+a)*mass P y z)^2
    rw [mul_pow,mass_sq,mass_sq,sum,he]
    rw [show (a+a)^2 = 2 by nlinarith only [ha]]
    linarith
  have h := compare hf hh (symmetry hf hh hs hxz ha' hc)
  rwa [hp.moment ⟨hx.trans hxy.le,hy⟩,hp.moment ⟨hx,hxz.le.trans hz⟩,
    hp.moment ⟨hx.trans hxz.le,hz⟩] at h

theorem interior (P : Columns.Path) (hx : 0 ≤ x) (hxz : x < z) (hz : z ≤ 1)
    (h : capacityAt P.h z < capacityAt P.h x) :
    ∃ y ∈ Ioo x z, 2 * capacityAt P.h y = capacityAt P.h x + capacityAt P.h z := by
  let c := capacityAt P.h
  have hc := (Bridge.capacity_continuous P).mono (Icc_subset_Icc hx hz)
  have hi : (c x + c z)/2 ∈ Icc (c z) (c x) := by unfold c; constructor <;> linarith
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hxz.le hc hi
  unfold c at he
  refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,by linarith⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

theorem midpoint (hp : Full P) (hx : 0 ≤ x) (hxz : x < z) (hz : z ≤ 1)
    (hs : ∀ a b, x ≤ a → a < b → b ≤ z → Stationary P a b) :
    2 * capacityAt P.h ((x+z)/2) ≤ capacityAt P.h x + capacityAt P.h z := by
  have h₁ : (x+z)/2 ≤ z := by linarith
  rcases lt_or_ge (capacityAt P.h z) (capacityAt P.h x) with h|h
  · obtain ⟨y,⟨hxy,hyz⟩,he⟩ := interior P hx hxz hz h
    have hi : spent P x y = spent P y z := by
      linarith only [split_at P hxy.le (hyz.le.trans hz),split_at P hyz.le hz,he]
    have hh := balance hp hx hxy hyz hz (hs x y le_rfl hxy hyz.le)
      (hs y z hxy.le hyz le_rfl) (hs x z le_rfl hxz le_rfl) hi
    have hm := antitone P (show y ≤ (x+z)/2 by linarith) (h₁.trans hz)
    linarith
  have hm := antitone P (show x ≤ (x+z)/2 by linarith) (h₁.trans hz)
  linarith

end RegularCapacity.Midpoint
end
