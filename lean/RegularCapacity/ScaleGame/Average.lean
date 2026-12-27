import RegularCapacity.Regret.Energy
import RegularCapacity.RationalScan.Index

/-!
# The mean of the reported scores is a bounded-error approximation of the truncated test
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame Mesh Truncated
open scoped Real InnerProductSpace
variable {n : ℕ} {t : ℕ → ℝ} {b D ε h ζ L : ℝ}
  {S R W V E G A C : Fin n → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (F : Ladder n (Lp ℝ 2 μ)) {X Y Z U : Lp ℝ 2 μ}
open Regret
variable {j : ℕ} {s w e g : ℕ → Fin n → ℝ}

structure Reports (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ)
    (j : ℕ) (b L ε D h : ℝ) (s w e g : ℕ → Fin n → ℝ) : Prop where
  scales_ok : ∀ k < j, s k ∈ scales n ε D
  weights : ∀ k < j, w k ∈ simplex n
  rows : ∀ k < j, Row F Z L ε h (s k) (w k) (e k)
  cols : ∀ k < j, Column t ε (w k) (g k)
  down : Guarantee (scales n ε D) j ε s (fun k => b • slopes (s k) (w k) (e k))
  up : Guarantee (simplex n) j ε w (fun k => -costVector b (s k) (e k) (g k))

def returned (j : ℕ) (b : ℝ) (s w e g : ℕ → Fin n → ℝ) :=
  (∑ k ∈ Finset.range j, w k ⬝ᵥ costVector b (s k) (e k) (g k)) / j

variable {F}

theorem report_lower (ht : Times n t) (hb : b ∈ Icc (0:ℝ) 2) (hL : 0 ≤ L)
    (hp : Setting ε D h) (hj : 0 < j) (hs : Reports F t Z j b L ε D h s w e g) :
    Θ F t Z b L - 5*ε ≤ returned j b s w e g := by
  obtain ⟨V,hv,hv'⟩ := lower_test F ht hb hL hp Z
  let u := fun k => costVector b (s k) (e k) (g k)
  have h (k : ℕ) (hk : k ∈ Finset.range j) :
      Θ F t Z b L ≤ w k ⬝ᵥ u k + (-u k) ⬝ᵥ (w k - V) + 3*ε := by
    have hk' := Finset.mem_range.mp hk
    have he := hv' _ (hs.scales_ok k hk') _ _ _ (hs.rows k hk') (hs.cols k hk')
    rw [neg_dotProduct,dotProduct_sub,dotProduct_comm (u k) (w k),dotProduct_comm (u k) V]
    change _ ≤ V ⬝ᵥ u k + _ at he
    linarith only [he]
  have ht' := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at ht'
  unfold returned
  rw [le_div_iff₀ (by positivity)]
  unfold u at ht'
  linarith only [ht',hs.up V hv]

theorem report_upper (ht : Times n t) (hb : b ∈ Icc (0:ℝ) 2) (hL : 0 ≤ L)
    (hp : Setting ε D h) (hd : Components F Z L D)
    (hj : 0 < j) (hs : Reports F t Z j b L ε D h s w e g) :
    returned j b s w e g ≤ Θ F t Z b L + 7*ε := by
  obtain ⟨R,hr,hr'⟩ := upper_test F ht hb hL hp hd
  have hu := Finset.sum_le_sum (s := Finset.range j) fun k hk =>
    hr' _ (hs.scales_ok k (Finset.mem_range.mp hk)) _ (hs.weights k (Finset.mem_range.mp hk))
      _ _ (hs.rows k (Finset.mem_range.mp hk)) (hs.cols k (Finset.mem_range.mp hk))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at hu
  unfold returned
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu,hs.down R hr]

theorem error (ht : Times n t) (hb : b ∈ Icc (0:ℝ) 2) (hL : 0 ≤ L)
    (hp : Setting ε D h) (hd : Components F Z L D)
    (hj : 0 < j) (hs : Reports F t Z j b L ε D h s w e g) :
    |returned j b s w e g - Θ F t Z b L| ≤ 7*ε := by
  rw [abs_le]
  exact ⟨by linarith only [report_lower ht hb hL hp hj hs,hp.pos],
    by linarith only [report_upper ht hb hL hp hd hj hs]⟩

end RegularCapacity.ScaleGame
end

/-!
# The two projection and rounding inequalities suffice even with zero weights
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame Mesh Truncated
open scoped Real InnerProductSpace
variable {n : ℕ} {t : ℕ → ℝ} {b D ε h ζ L : ℝ}
  {S R W V E G A C : Fin n → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (F : Ladder n (Lp ℝ 2 μ)) {X Y Z U : Lp ℝ 2 μ}

def mix (ε D : ℝ) := ε^2/(2*D^2)

theorem setting (he : ε ∈ Ioc (0:ℝ) 1) (hd : 1 ≤ D) : Setting ε D (mix ε D) := by
  have h0 : 0 < D := by linarith
  have h := he.2.trans hd
  have he' := he.1
  refine ⟨he.1,he.2,hd,⟨by unfold mix; positivity,?_⟩,?_,?_⟩
  · rw [mix,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ he.1.le h 2]
  · rw [mix,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ε*D by positivity),show 0 ≤ ε*D^2 by positivity]
  rw [mix,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

def weights (S W : Fin n → ℝ) := fun i => W i / (2*S i)

theorem perspective (S W E : Fin n → ℝ) :
    W ⬝ᵥ heights S E = W ⬝ᵥ S / 2 + weights S W ⬝ᵥ E := by
  unfold dotProduct
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold heights H weights
  ring

variable {T : Set (Fin n → ℝ)} {δ : ℝ}

structure Controlled (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ)
    (L D δ : ℝ) (T : Set (Fin n → ℝ)) : Prop where
  bounds : ∀ E ∈ T, ∀ i, E i ∈ Icc 0 (D^2)
  forward : ∀ Y ∈ Box μ L, ∃ E ∈ T, ∀ i, √(E i) ≤ F.sizes (Y-Z) i + (4*n+3)*δ
  reverse : ∀ E ∈ T, ∃ Y ∈ Box μ L, ∀ i, F.sizes (Y-Z) i ≤ √(E i) + (4*n+3)*δ

theorem square_bound {x y : ℝ} (hx : x ∈ Icc (0:ℝ) D) (hy : y ∈ Icc (0:ℝ) D)
    (hd : 0 ≤ δ) (he : x ≤ y+δ) : x^2 ≤ y^2 + 2*D*δ := by
  have h := mul_le_mul (show x-y ≤ δ by linarith) (show x+y ≤ 2*D by linarith [hx.2,hy.2])
    (add_nonneg hx.1 hy.1) hd
  linarith only [h]

theorem sqrt_bound (hd : 1 ≤ D) {a : ℝ} (ha : a ∈ Icc 0 (D^2)) : √a ∈ Icc (0:ℝ) D :=
  ⟨Real.sqrt_nonneg _,(Real.sqrt_le_iff).mpr ⟨by linarith,ha.2⟩⟩

end RegularCapacity.ScaleGame
end
