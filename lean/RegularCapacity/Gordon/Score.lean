import RegularCapacity.Gordon.Cutoff

/-!
# Smooth finite min-max tests and their strict event limit
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open Filter Topology Set
variable {I J : Type*} [Fintype I] [Fintype J]

def row (n : ℕ) (x : J → ℝ) := 1 - ∏ j, cut n (x j)
def score (n : ℕ) (X : I → J → ℝ) := ∏ i, row n (X i)

omit [Fintype I] in
theorem prod_range {f : I → ℝ} (s : Finset I) (h : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    ∏ i ∈ s, f i ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (h i).1),
    Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

theorem row_range (n : ℕ) (x : J → ℝ) : row n x ∈ Icc (0:ℝ) 1 := by
  have h := prod_range Finset.univ (fun j => cut_range n (x j))
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem row_mono (n : ℕ) {x y : J → ℝ} (h : ∀ j, x j ≤ y j) :
    row n x ≤ row n y :=
  sub_le_sub_left (Finset.prod_le_prod₀ (fun j _ => (cut_range n (y j)).1)
    fun j _ => cut_anti n (h j)) 1

theorem score_range (n : ℕ) (X : I → J → ℝ) : score n X ∈ Icc (0:ℝ) 1 :=
  prod_range _ (fun i => row_range n (X i))

theorem row_cont (n : ℕ) : Continuous (row (J := J) n) :=
  continuous_const.sub (continuous_finsetProd _ fun j _ =>
    (cut_cont n).comp (continuous_apply j))

theorem score_cont (n : ℕ) : Continuous (score (I := I) (J := J) n) :=
  continuous_finsetProd _ fun i _ => (row_cont n).comp (continuous_apply i)

open Classical in
theorem row_limit (x : J → ℝ) :
    Tendsto (fun n => row n x) atTop (𝓝 (if ∀ j, x j < 0 then 0 else 1)) := by
  have h := tendsto_finsetProd Finset.univ (fun j _ => cut_limit (x j))
  have he := h.const_sub (1:ℝ)
  split_ifs with ht
  · rw [Finset.prod_eq_one (fun j _ => ite_eq_left (ht j)),sub_self] at he
    exact he
  push Not at ht
  obtain ⟨j,hj⟩ := ht
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (not_lt.mpr hj)),sub_zero] at he
  exact he

open Classical in
theorem score_limit (X : I → J → ℝ) :
    Tendsto (fun n => score n X) atTop (𝓝 (if ∃ i, ∀ j, X i j < 0 then 0 else 1)) := by
  have h := tendsto_finsetProd Finset.univ (fun i _ => row_limit (X i))
  split_ifs with ht
  · obtain ⟨i,hi⟩ := ht
    rw [Finset.prod_eq_zero (f := fun k => if ∀ j, X k j < 0 then (0:ℝ) else 1) (Finset.mem_univ i) (ite_eq_left hi)] at h
    exact h
  rw [Finset.prod_eq_one (fun i _ => ite_eq_right (fun hi => ht ⟨i,hi⟩))] at h
  exact h

end RegularCapacity.Gordon
end
