import RegularCapacity.Canonical.Projection

/-!
# Transfer of admissible corrections, including hidden terminal randomness
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Canonical

open MeasureTheory Filter Topology Set
open Projection Remaining
variable {Ω Ξ : Type*} [m : MeasurableSpace Ω] [n : MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ}
variable {F : Information Ω} {G : Information Ξ} {r : ℝ}

theorem terminal {a : ℝ} {P : Columns.Path} (ha : 0 < a) {Y : Lp ℝ 2 μ}
    (hy : Within (F.past μ) a (capacityAt P.h 0) (capacityAt P.h) Y) :
    Y ∈ (F.past μ).space 1 := by
  have h := hy.2 1 (right_mem_Icc.mpr zero_le_one)
  rw [capacityAt,Ioc_self,setIntegral_empty] at h
  have he : (F.past μ).residual 1 Y = 0 := by
    by_contra hn
    exact (mul_pos ha (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge h
  have h' : Y = (F.past μ).predict 1 Y := sub_eq_zero.mp he
  exact h'.symm ▸ ((F.past μ).space 1).starProjection_apply_mem Y

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem accept (hf : MeasurePreserving f μ ν)
    (hs : ∀ r, F.sigma r = MeasurableSpace.comap f (G.sigma r))
    (X : Lp ℝ 2 ν) {a : ℝ} (ha : 0 < a) {P : Columns.Path} :
    Accept F (observation hf X) a P ↔ Accept G X a P := by
  rw [accept_iff,accept_iff]
  constructor
  · rintro ⟨Y,hy,hb⟩
    obtain ⟨D,_,rfl⟩ := factor hf (hs _) (terminal (P := P) ha hb)
    exact ⟨D,(margin hf X D).mp hy,(budgets hf hs _ _ _ _).mp hb⟩
  rintro ⟨D,hd,hb⟩
  exact ⟨observation hf D,(margin hf X D).mpr hd,(budgets hf hs _ _ _ _).mpr hb⟩

theorem test (hf : MeasurePreserving f μ ν)
    (hs : ∀ r, F.sigma r = MeasurableSpace.comap f (G.sigma r))
    (X : Lp ℝ 2 ν) {a : ℝ} (ha : 0 < a) :
    TestR F (observation hf X) a ↔ TestR G X a := by
  simp only [TestR,accept hf hs X ha]

end RegularCapacity.Canonical
end
