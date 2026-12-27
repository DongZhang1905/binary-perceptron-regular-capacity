import RegularCapacity.ScaleGame.Transfer

/-!
# Characterizing the simplex offset by a finite active set
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regret

open MeasureTheory Filter Topology Set
open GridGame
open scoped Real
variable {n j k : ℕ} {α β γ K R D ε δ : ℝ}
  {x y z v w g p q : Fin n → ℝ} {C : Set (Fin n → ℝ)}
  {X G : ℕ → Fin n → ℝ}

def mass (x : Fin n → ℝ) (a : ℝ) := ∑ i, max (x i-a) 0
def active (x : Fin n → ℝ) := Finset.univ.filter (fun i => mass x (x i) < 1)
def offset (x : Fin n → ℝ) := ((∑ i ∈ active x, x i)-1)/(active x).card
def water (x : Fin n → ℝ) := fun i => max (x i - offset x) 0

theorem slope {a b : ℝ} (x : Fin n → ℝ) (h : a ≤ b) : mass x b ≤ mass x a :=
  Finset.sum_le_sum fun _ _ => max_le_max (sub_le_sub_left h _) le_rfl

theorem level (hn : 0 < n) (x : Fin n → ℝ) : ∃ a, mass x a = 1 := by
  let i : Fin n := ⟨0,hn⟩
  let a := x i - 1
  let b := Finset.univ.sup' ⟨i,Finset.mem_univ _⟩ x
  have hb (j : Fin n) : x j ≤ b := Finset.le_sup' x (Finset.mem_univ _)
  have ha : 1 ≤ mass x a :=
    (show 1 ≤ max (x i-a) 0 by unfold a; simp).trans
      (Finset.single_le_sum (f := fun j => max (x j-a) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_univ i))
  have he : mass x b = 0 := Finset.sum_eq_zero (fun j _ => max_eq_right (sub_nonpos.mpr (hb j)))
  have hc : Continuous (mass x) := by unfold mass;fun_prop
  obtain ⟨v,_,hv⟩ := intermediate_value_Icc' (show a ≤ b by unfold a;linarith [hb i])
    hc.continuousOn (show (1:ℝ) ∈ Icc (mass x b) (mass x a) from ⟨by rw [he];norm_num,ha⟩)
  exact ⟨v,hv⟩

theorem positive_cell {a : ℝ} (ha : mass x a = 1) : ∃ i, a < x i := by
  by_contra! h
  have h0 : mass x a = 0 := Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (h i))
  linarith

theorem less {a b : ℝ} (ha : mass x a = 1) : mass x b < 1 ↔ a < b := by
  constructor
  · exact fun h => lt_of_not_ge fun h' => (ha ▸ (slope x h')).not_gt h
  intro h
  obtain ⟨i,hi⟩ := positive_cell ha
  rw [← ha]
  refine Finset.sum_lt_sum (fun j _ => max_le_max (sub_le_sub_left h.le (x j)) le_rfl) ?_
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [max_eq_left (sub_nonneg.mpr hi.le)]
  exact max_lt (sub_lt_sub_left h _) (sub_pos.mpr hi)

theorem correct_level (hn : 0 < n) (x : Fin n → ℝ) :
    (active x).Nonempty ∧ mass x (offset x) = 1 := by
  obtain ⟨a,ha⟩ := level hn x
  have hu (i : Fin n) : i ∈ active x ↔ a < x i := by
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,less ha]
  obtain ⟨i,hi⟩ := positive_cell ha
  have hne : (active x).Nonempty := ⟨i,(hu i).mpr hi⟩
  have he : 1 = ∑ j ∈ active x, (x j-a) := calc
    _ = ∑ j ∈ active x, max (x j-a) 0 := by
      rw [← ha]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj =>
        max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (hu j).mpr hj))))).symm
    _ = _ := Finset.sum_congr rfl fun j hj =>
      max_eq_left (sub_nonneg.mpr ((hu j).mp hj).le)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at he
  have hpos : 0 < ((active x).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hoff : offset x = a := (div_eq_iff hpos.ne').mpr (by linarith only [he])
  exact ⟨hne,by rw [hoff,ha]⟩

end RegularCapacity.Regret
end

/-!
# Both projection inequalities for the actual updates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regret

open MeasureTheory Filter Topology Set
open GridGame
open scoped Real
variable {n j k : ℕ} {α β γ K R D ε δ : ℝ}
  {x y z v w g p q : Fin n → ℝ} {C : Set (Fin n → ℝ)}
  {X G : ℕ → Fin n → ℝ}

theorem adjusted {a x z : ℝ} (hz : 0 ≤ z) :
    (x-max (x-a) 0)*(z-max (x-a) 0) ≤ a*(z-max (x-a) 0) := by
  rcases le_total a x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]
  rw [max_eq_right (sub_nonpos.mpr h),sub_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right h hz

theorem water_projects (hn : 0 < n) (x : Fin n → ℝ) : Projects (simplex n) x (water x) := by
  have he : ∑ i, water x i = 1 := (correct_level hn x).2
  refine ⟨⟨fun _ => le_max_right _ _,he⟩,fun z hz => ?_⟩
  calc
    _ ≤ ∑ i, offset x*(z i-water x i) := by
      unfold dotProduct
      exact Finset.sum_le_sum fun i _ => adjusted (hz.1 i)
    _ = 0 := by rw [← Finset.mul_sum,Finset.sum_sub_distrib,hz.2,he,sub_self,mul_zero]

def clip (ε D : ℝ) (x : Fin n → ℝ) := fun i => min D (max ε (x i))

theorem clipped {x z : ℝ} (hz : z ∈ Icc ε D) :
    (x-min D (max ε x))*(z-min D (max ε x)) ≤ 0 := by
  rcases le_total x ε with h|h
  · rw [max_eq_left h,min_eq_right (hz.1.trans hz.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hz.1)
  rw [max_eq_right h]
  rcases le_total D x with h'|h'
  · rw [min_eq_left h']
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') (sub_nonpos.mpr hz.2)
  rw [min_eq_right h',sub_self,zero_mul]

theorem clip_projects (he : ε ≤ D) (x : Fin n → ℝ) :
    Projects (ScaleGame.scales n ε D) x (clip ε D x) := by
  refine ⟨fun i => ⟨le_min he (le_max_left _ _),min_le_left _ _⟩,fun z hz => ?_⟩
  unfold dotProduct
  exact Finset.sum_nonpos fun i _ => clipped (hz i)

theorem simplex_bound (hx : x ∈ simplex n) (i : Fin n) : x i ∈ Icc (0:ℝ) 1 :=
  ⟨hx.1 i,(Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans_eq hx.2⟩

def Side (C : Set (Fin n → ℝ)) (D : ℝ) : Prop := ∀ x ∈ C, ∀ y ∈ C, ∀ i, |x i-y i| ≤ D

theorem scales_side (he : 0 ≤ ε) : Side (ScaleGame.scales n ε D) D := by
  intro x hx y hy i
  rw [abs_le]
  exact ⟨by linarith [(hx i).1,(hy i).2],by linarith [(hx i).2,(hy i).1]⟩

theorem simplex_side (hD : 1 ≤ D) : Side (simplex n) D := by
  intro x hx y hy i
  rw [abs_le]
  obtain ⟨hx0,hx1⟩ := simplex_bound hx i
  obtain ⟨hy0,hy1⟩ := simplex_bound hy i
  constructor <;> linarith

theorem diameter (h : Side C D) (hx : x ∈ C) (hz : z ∈ C) (hd : 1 ≤ D) :
    sqDist x z ≤ (2+n*D)^2 := by
  refine (distance (h x hx z hz)).trans ?_
  have he : (n:ℝ) ≤ n^2 := by
    exact_mod_cast (show n ≤ n^2 from Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hp : 0 ≤ n*D := mul_nonneg (by positivity) (by linarith)
  linarith only [hp,mul_le_mul_of_nonneg_right he (sq_nonneg D)]

end RegularCapacity.Regret
end
