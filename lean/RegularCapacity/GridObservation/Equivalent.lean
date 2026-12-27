import RegularCapacity.GridObservation.Commute

/-!
# Transfer of primal rows and normalized tests between observation spaces
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridObservation

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical Brownian ProbabilityTheory
open Smoothing (normal)
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c : ℝ}
  {D X Y : Action.L2}

theorem projected (ht : Times n t) (hs : Strict n t) (hc : 0 < c) (hi : 0 < i)
    (hin : i < n) (V : Rows n) :
    Action.prior.predict (c * t i) (lift ht hs hc V) =
      lift ht hs hc ((row ht.positive).view i V) := by
  have he := commute ht hs hc hin.le V
  change Action.prior.predict (clock c t i) (lift ht hs hc V) = _ at he
  rw [clock_eq ht hc hin.le] at he
  rw [row,middle _ _ hi hin]
  exact he

theorem intertwine (ht : Times n t) (hs : Strict n t) (hi : i ≤ n) (V : Rows n) :
    (grid ht).view i (lift ht hs one_pos V) = lift ht hs one_pos ((row ht.positive).view i V) := by
  rcases (Nat.zero_le i).eq_or_lt with rfl|hp
  · rw [Ladder.first,Ladder.first,map_zero]
  rcases hi.eq_or_lt with rfl|hi
  · rw [Ladder.last,Ladder.last]
  have he := projected ht hs one_pos hp hi V
  rw [one_mul] at he
  rw [grid,at_node ht hp hi]
  exact he

theorem sizes_eq (ht : Times n t) (hs : Strict n t) (V : Rows n) :
    (grid ht).sizes (lift ht hs one_pos V) = (row ht.positive).sizes V := by
  ext i
  simp only [Ladder.sizes,Ladder.piece,Ladder.difference,intertwine ht hs i.isLt,
    intertwine ht hs i.isLt.le,← map_sub,LinearIsometry.norm_map]

theorem witness (ht : Times n t) (hs : Strict n t)
    {V : Rows n} (h : V ∈ Tests (endpoint ht hs)) :
    lift ht hs one_pos V ∈ Tests Z := by
  refine ⟨lift_up ht hs one_pos h.1,?_⟩
  rw [← lift_Z ht hs,LinearIsometry.inner_map_map,h.2]

theorem equivalent (ht : Times n t) (hs : Strict n t) (hb : 0 ≤ b) :
    Feasible (grid ht) t Z b ↔ Feasible (row ht.positive) t (endpoint ht hs) b := by
  constructor
  · intro h
    apply (dual _ ht hb).mpr
    intro ξ hξ
    have hh := charge _ ht h (witness ht hs hξ)
    rwa [sizes_eq ht hs] at hh
  rintro ⟨V,hv,hu⟩
  refine ⟨lift ht hs one_pos V,?_,?_⟩
  · change (grid ht).sizes _ ∈ body n t
    rw [sizes_eq ht hs]
    exact hv
  have hh := lift_up ht hs one_pos hu
  rwa [map_add,map_smul,lift_Z ht hs] at hh

theorem gaussian_iff (ht : Times n t) (hs : Strict n t) (ha : 0 ≤ a) :
    Load (row ht.positive) t (endpoint ht hs) a ↔ a ≤ A ht := by
  rw [decision ht ha,load_iff _ ht ha,load_iff _ ht ha,equivalent ht hs (Real.sqrt_nonneg _)]

theorem gaussian_capacity (ht : Times n t) (hs : Strict n t) :
    capacity (row ht.positive) t (endpoint ht hs) = A ht := by
  have hh : ¬Up (endpoint ht hs) := by
    intro h
    exact signed (by simpa only [lift_Z ht hs] using lift_up ht hs one_pos h)
  obtain ⟨hp,H⟩ := exists_load (row ht.positive) ht hh
  exact le_antisymm ((gaussian_iff ht hs hp).mp H)
    ((capacity_iff _ ht hh (grid_pos ht).le).mpr ((gaussian_iff ht hs (grid_pos ht).le).mpr le_rfl))

end RegularCapacity.GridObservation
end

/-!
# Transport the row to a shorter interval preserving the exact conditional costs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridObservation

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical Brownian ProbabilityTheory
open Smoothing (normal)
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c : ℝ}
  {D X Y : Action.L2}

theorem earlier (ht : Times n t) (hs : Strict n t) (hc : 0 < c)
    (hi : 0 < i) (hin : i < n) (V : Rows n) :
    ‖Action.prior.residual (c * t i) (√c • lift ht hs hc V)‖^2 =
      c * (row ht.positive).risk V i := by
  rw [Past.residual,Past.predict,map_smul]
  have he := projected ht hs hc hi hin V
  rw [Past.predict] at he
  rw [he,← smul_sub,← map_sub,norm_smul,LinearIsometry.norm_map,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hc.le]
  rfl

def Reduced (n : ℕ) (t : ℕ → ℝ) (a c : ℝ) (P : Columns.Path) (D : Action.L2) :=
  Columns.Full P ∧ (∀ᵐ ω ∂law, 0 ≤ obs observations c.toNNReal ω + D ω) ∧
  D ∈ Action.prior.space c ∧
  a * ‖D‖^2 ≤ c * capacityAt P.h 0 ∧
  ∀ i, 0 < i → i < n →
    a * ‖Action.prior.residual (c * t i) D‖^2 ≤ c * capacityAt P.h (t i)

theorem compress (ht : Times n t) (hs : Strict n t) (hc : 0 < c) :
    ∃ P D, Reduced n t (A ht) c P D ∧ A ht / 2 ≤ capacityAt P.h 0 := by
  have h := (gaussian_iff ht hs (grid_pos ht).le).mpr le_rfl
  obtain ⟨V,hV,P,hP,hb⟩ := (on_path _ ht).mp h
  have h₀ := hb 0 (Nat.zero_le _)
  rw [Ladder.full_risk,ht.start] at h₀
  have hu := lift_up ht hs one_pos hV
  rw [map_add,lift_Z ht hs] at hu
  have hh := half standard_observation hu
  rw [add_sub_cancel_left,LinearIsometry.norm_map] at hh
  refine ⟨P,√c • lift ht hs hc V,⟨hP,?_,(Action.prior.space c).smul_mem _
    (endpoint_known ht hs hc V),?_,?_⟩,?_⟩
  · have hu' := (lift_up ht hs hc hV).smul (Real.sqrt_nonneg c)
    rw [map_add,smul_add] at hu'
    filter_upwards [hu',lift_scaled ht hs hc,Lp.coeFn_add (√c • lift ht hs hc (endpoint ht hs))
      (√c • lift ht hs hc V)] with ω hω he ha
    rw [ha,Pi.add_apply,he] at hω;exact hω
  · rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),LinearIsometry.norm_map,
      mul_pow,Real.sq_sqrt hc.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₀ hc.le
  · intro i hi hin
    rw [earlier ht hs hc hi hin,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb i hin.le) hc.le
  linarith only [(mul_le_mul_of_nonneg_left hh (grid_pos ht).le).trans h₀]

end RegularCapacity.GridObservation
end
