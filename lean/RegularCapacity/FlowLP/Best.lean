import RegularCapacity.FlowLP.Column
import RegularCapacity.ScaleGame.Row
import RegularCapacity.ScaleGame.Transfer

/-!
# The support function from an optimizer of the linear objective
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {D : ℝ → κ} {p q v : ι → ℝ} {w : Table ι κ} {e : ℝ} {F : ι × (ℝ × ℝ) → ι}
variable {n i j : ℕ} {l : Fin n} {X : Input n → ι}
variable {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ} {S : ℕ → Input n → ι}
  {x₀ : ι} {r : ℕ}
open Connector Mesh Columns
variable [DecidableEq ι] [DecidableEq κ]
  {δ θ : ℝ} {a : κ → ℝ} {t : ℕ → ℝ}
open GridGame
variable {ε : ℝ} {R : ℝ → ι} {u : Fin n → ℝ}

def costs (v : ι → ℝ) (a : κ → ℝ) (W : Fin n → Table ι κ) := fun i => payoff v a (W i)

structure Best (D : ℝ → κ) (v : ι → ℝ) (a : κ → ℝ) (x₀ : ι) (δ : ℝ) (t : ℕ → ℝ)
    (u : Fin n → ℝ) (P : ℕ → ι → ℝ) (W : Fin n → Table ι κ) : Prop where
  valid : Column D v x₀ δ t P W
  maximal : ∀ P' W', Column D v x₀ δ t P' W' →
    u ⬝ᵥ costs v a W' ≤ u ⬝ᵥ costs v a W

theorem deficit {g z : Fin n → ℝ} (hu : u ∈ simplex n) (h : ∀ i, g i ≤ z i + ε) :
    u ⬝ᵥ g ≤ u ⬝ᵥ z + ε := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hu.1 i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hu.2,one_mul] at he
  exact he

theorem Best.support (h : Best D v a x₀ δ t u P W) (ht : Times n t)
    (hd : Quant D a δ) (hv : Signed v x₀ R δ) (hu : u ∈ simplex n) :
    GridGame.support t u ≤ u ⬝ᵥ clipped v a W + 2*δ := by
  obtain ⟨g,hg,he,_⟩ := GridGame.realizes ht u
  obtain ⟨P',W',h',hz⟩ := columns_forward hd hv hg
  have ht' : u ⬝ᵥ costs v a W ≤ u ⬝ᵥ clipped v a W :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hu.1 i)
  rw [← he]
  exact (deficit (z := costs v a W') hu hz).trans
    (add_le_add ((h.maximal P' W' h').trans ht') le_rfl)

omit [MeasurableSingletonClass ι] in
theorem Best.result [StandardBorelSpace ι] (h : Best D v a x₀ δ t u P W) (ht : Times n t)
    (hd : Quant D a δ) (hv : Signed v x₀ R δ) (hu : u ∈ simplex n)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hg : ∀ i < n, (4*n+3)*δ ≤ θ*(1-t i))
    (h₁ : (2*n+1)*δ+θ ≤ ε) (h₂ : 2*δ ≤ ε) (he : ε ≤ 1) :
    ScaleGame.Column t ε u (clipped v a W) ∧ ∀ i, |clipped v a W i| ≤ 2 := by
  obtain ⟨g,hg',hc⟩ := h.valid.reverse ht hd (fun x => abs_le.mpr (hv.range x)) hθ hg
  have hh (i : Fin n) : clipped v a W i ≤ g i + ε := by
    linarith only [(abs_le.mp (hc i)).2,h₁]
  refine ⟨⟨⟨g,hg',hh⟩,(h.support ht hd hv hu).trans (by gcongr)⟩,fun i => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ clipped v a W i from le_max_right _ _)]
  linarith only [(mem_body hg' i).2,he,hh i]

end RegularCapacity.FlowLP
end

/-!
# One integer precision for both transition programs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open RationalGrid ScaleGame
open scoped Real
variable {m n i : ℕ}

def granularity (m n : ℕ) := 16 * (4*n+3)*(16*m+3)^3 * (16*m^9)^4

def accuracy (m n : ℕ) : ℝ := 1 / (granularity m n : ℝ)

theorem granularity_pos (hm : 16 ≤ m) (n : ℕ) : 0 < granularity m n := by
  have : 0 < m := by omega
  unfold granularity
  positivity

theorem accuracy_pos (hm : 16 ≤ m) (n : ℕ) : 0 < accuracy m n := by
  have := granularity_pos hm n
  unfold accuracy
  positivity

theorem accuracy_eq (hm : 16 ≤ m) (n : ℕ) :
    accuracy m n = tolerance m ^ 4 / (16*(4*n+3)*(16*(m:ℝ)+3)^3) := by
  have := RationalGrid.pos hm
  rw [accuracy,granularity,tolerance]
  push_cast
  field_simp

theorem accuracy_bound (hm : 16 ≤ m) (n : ℕ) :
    (4*n+3)*accuracy m n ≤ tolerance m / 2 * (1/2/(m:ℝ)^5) := by
  have hp := RationalGrid.pos hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hD : 1 ≤ (16*(m:ℝ)+3)^3 := one_le_pow₀ (by linarith only [hm'])
  have he : tolerance m ≤ 1/(m:ℝ)^5 := by
    have hx := pow_le_pow_right₀ hm' (show 5 ≤ 9 by decide)
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans
      (one_div_le_one_div_of_le (by positivity) hx)
  have h₃ := (pow_le_of_le_one (precision hm).1.le (precision hm).2
    (by decide : (3:ℕ) ≠ 0)).trans he
  have ht := (precision hm).1
  rw [accuracy_eq hm]
  calc
    _ = tolerance m / 2 * (tolerance m ^ 3 / (8*(16*(m:ℝ)+3)^3)) := by
       field_simp
       ring
    _ ≤ tolerance m / 2 * (1/(m:ℝ)^5 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div₀ (by positivity) h₃ (by norm_num) (by linarith only [hD])
    _ = _ := by ring

theorem margin (hm : 16 ≤ m) (hi : i < cut hm+1) :
    (4*(cut hm+1:ℕ)+3)*accuracy m (cut hm+1) ≤ tolerance m / 2 * (1-nodes m (cut hm) i) := by
  have hu := ((times hm).range (show i+1 ≤ cut hm+1 from hi)).2
  refine (accuracy_bound hm _).trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (precision hm).1.le (by norm_num)))
  linarith only [minimum hm hi,hu]

theorem slack (hm : 16 ≤ m) (n : ℕ) :
    (2*n+1)*accuracy m n + tolerance m / 2 ≤ tolerance m ∧
    2*accuracy m n ≤ tolerance m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hr : 1/2/(m:ℝ)^5 ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith only [one_le_pow₀ hm' (n := 5)])
  have hp := (precision hm).1
  have h := (accuracy_bound hm n).trans (mul_le_of_le_one_right
    (div_nonneg hp.le (by norm_num)) hr)
  have ha := accuracy_pos hm n
  constructor <;> linarith only [hp,h,ha,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le]

end RegularCapacity.FlowLP
end
