import RegularCapacity.Truncated.Weights
import RegularCapacity.GridObservation.Equivalent

/-!
# Projection to the sampled increments preserves the box and contracts every cost
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection Canonical GridObservation
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b c L ρ : ℝ}
  {D X Y : Action.L2}

def project (ht : Times n t) (hs : Strict n t) :=
  ContinuousLinearMap.adjoint (lift ht hs one_pos).toContinuousLinearMap

theorem recover (ht : Times n t) (hs : Strict n t) (V : Rows n) :
    project ht hs (lift ht hs one_pos V) = V :=
  DFunLike.congr_fun (lift ht hs one_pos).adjoint_comp_self V

theorem projected_up (ht : Times n t) (hs : Strict n t) (hY : Up Y) :
    Up (project ht hs Y) := by
  apply dual_up
  intro V hv
  rw [project,ContinuousLinearMap.adjoint_inner_left]
  exact Up.pair hY (lift_up ht hs one_pos hv)

theorem lifted_const (ht : Times n t) (hs : Strict n t) (L : ℝ) :
    lift ht hs one_pos (Lp.const 2 (product n) L) = Lp.const 2 law L := by
  apply Lp.ext
  exact (lift_ae ht hs one_pos _).trans
    (((joint ht hs one_pos).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const 2 (product n) L)).trans (Lp.coeFn_const 2 law L).symm)

theorem projected_box (ht : Times n t) (hs : Strict n t) (hY : Y ∈ Box law L) :
    project ht hs Y ∈ Box (product n) L := by
  refine ⟨projected_up ht hs hY.1,?_⟩
  have h := projected_up ht hs hY.2
  rwa [map_sub,← lifted_const ht hs L,recover] at h

theorem projected_size (ht : Times n t) (hs : Strict n t) (Y : Action.L2) (i : Fin n) :
    (row ht.positive).sizes (project ht hs Y) i ≤ (grid ht).sizes Y i := by
  let F := row ht.positive
  let V := F.piece i (project ht hs Y)
  have hp : lift ht hs one_pos (F.piece i V) =
      (grid ht).piece i (lift ht hs one_pos V) := by
    simp only [F,Ladder.piece,Ladder.difference,intertwine ht hs i.isLt,
      intertwine ht hs i.isLt.le,map_sub]
  have h : ‖V‖^2 ≤ (grid ht).sizes Y i * ‖V‖ := calc
    _ = ⟪F.piece i (project ht hs Y),V⟫_ℝ := (real_inner_self_eq_norm_sq V).symm
    _ = ⟪Y,lift ht hs one_pos (F.piece i V)⟫_ℝ := by
      rw [F.swap,project,ContinuousLinearMap.adjoint_inner_left]
      rfl
    _ = ⟪(grid ht).piece i Y,lift ht hs one_pos V⟫_ℝ := by rw [hp,Ladder.swap]
    _ ≤ _ := by simpa only [LinearIsometry.norm_map,Ladder.sizes] using
      real_inner_le_norm ((grid ht).piece i Y) (lift ht hs one_pos V)
  change ‖V‖ ≤ _
  rcases (norm_nonneg V).eq_or_lt with hv|hv
  · rw [← hv];exact norm_nonneg _
  exact le_of_mul_le_mul_right (by rwa [← sq]) hv

theorem reduce (ht : Times n t) (hs : Strict n t) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (h : Θ (grid ht) t Z b L ≤ ρ) :
    Θ (row ht.positive) t (endpoint ht hs) b L ≤ ρ := by
  obtain ⟨g,hg,Y,hY,hy⟩ := (common _ ht hb hL).mp h
  refine (common _ ht hb hL).mpr ⟨g,hg,_,projected_box ht hs hY,fun i => ?_⟩
  have h' := projected_size ht hs (Y-Z) i
  rw [map_sub,show project ht hs Z = endpoint ht hs by rw [← lift_Z ht hs,recover]] at h'
  exact (mul_le_mul_of_nonneg_left h' hb).trans (hy i)

theorem lift_test (ht : Times n t) (hs : Strict n t) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    Θ (row ht.positive) t (endpoint ht hs) b L = Θ (grid ht) t Z b L := by
  refine le_antisymm (reduce ht hs hb hL le_rfl) ?_
  obtain ⟨g,hg,V,hV,h⟩ := (common (row ht.positive) ht hb hL (Z := endpoint ht hs)).mp le_rfl
  have hv := lift_up ht hs one_pos hV.2
  rw [map_sub,lifted_const] at hv
  refine (common _ ht hb hL).mpr ⟨g,hg,_,⟨lift_up ht hs one_pos hV.1,hv⟩,fun i => ?_⟩
  have he := sizes_eq ht hs (V-endpoint ht hs)
  rw [map_sub,lift_Z] at he
  rw [he]
  exact h _

end RegularCapacity.Truncated
end

/-!
# Lipschitz control of each component without a factor for the number of cells
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Truncated

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection
open scoped Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n : ℕ} (F : Ladder n H)

theorem small (X : H) (i : Fin n) : F.sizes X i ≤ ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [F.parseval X]
  exact Finset.single_le_sum (f := fun j => F.sizes X j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem change (X Y : H) (i : Fin n) : |F.sizes X i - F.sizes Y i| ≤ ‖X-Y‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub]
  exact small F _ _

theorem triangle (X Y : H) (i : Fin n) : F.sizes X i ≤ F.sizes Y i + ‖Y-X‖ := by
  rw [norm_sub_rev Y]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (change F X Y i))

end RegularCapacity.Truncated
end
