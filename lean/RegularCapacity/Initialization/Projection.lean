import RegularCapacity.Initialization.Row
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# From a variance budget to a grid construction

G i represents the information in sampled increments through time i, W i
the full past. The compatibility hypothesis says that projecting a past
observable onto the full sampled path produces a sampled-past observable.
This isolates the independence input from the deterministic projection argument.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Initialization

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : ℕ → ℝ} {n : ℕ} {δ : ℝ} {X : E} {z : ℕ → E}

theorem projected_inner {S T : Submodule ℝ E} [S.HasOrthogonalProjection]
    [T.HasOrthogonalProjection] (hst : S ≤ T) (x : E) :
    ⟪T.starProjection x,S.starProjection x⟫_ℝ = ‖S.starProjection x‖^2 := by
  have hs := S.starProjection_apply_mem x
  have ha := Submodule.starProjection_inner_eq_zero x _ hs
  have hb := Submodule.starProjection_inner_eq_zero x _ (hst hs)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at ha
  rw [inner_sub_left] at hb
  exact (sub_eq_zero.mp hb).symm.trans (sub_eq_zero.mp ha)

theorem sampled_past {S T W : Submodule ℝ E} [S.HasOrthogonalProjection]
    [T.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hst : S ≤ T) (hsw : S ≤ W)
    (hc : ∀ y ∈ W, T.starProjection y ∈ S) (x : E) :
    T.starProjection (W.starProjection x) = S.starProjection x := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hc _ (W.starProjection_apply_mem x))
  intro y hy
  have ha := Submodule.starProjection_inner_eq_zero x y (hsw hy)
  have hb := Submodule.starProjection_inner_eq_zero (W.starProjection x) y (hst hy)
  rw [inner_sub_left] at ha hb ⊢
  exact sub_eq_zero.mpr ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb))

variable (G W : ℕ → Submodule ℝ E)
  [∀ i, (G i).HasOrthogonalProjection] [∀ i, (W i).HasOrthogonalProjection]

def sampled (X : E) (i : ℕ) := (G i).starProjection X
def energy (X : E) (i : ℕ) := ‖sampled G X i‖^2

structure Grid (X : E) (w : ℕ → ℝ) (n : ℕ) (δ : ℝ) : Prop where
  mesh : 0 ≤ δ
  weights : ∀ i < n, w i ∈ Set.Icc (0 : ℝ) δ
  increasing : ∀ i j, i ≤ j → j ≤ n → G i ≤ G j
  past : ∀ i < n, G i ≤ W i
  compatible : ∀ i < n, ∀ y ∈ W i, (G n).starProjection y ∈ G i
  terminal : ‖X‖^2 ≤ total w n
  tails : ∀ i < n, ‖X - (W i).starProjection X‖^2 ≤ total w n - total w i

variable {G W}

theorem Grid.increment (h : Grid G W X w n δ) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    ‖sampled G X j - sampled G X i‖^2 = energy G X j - energy G X i := by
  unfold energy sampled
  rw [norm_sub_sq_real,projected_inner (h.increasing i j hi hj)]
  ring

theorem Grid.projected_budget (h : Grid G W X w n δ) : Budget (energy G X) w n δ := by
  refine ⟨h.mesh,sq_nonneg _,?_,h.weights,?_,?_⟩
  · intro i hi
    rw [← sub_nonneg, ← h.increment (Nat.le_succ i) hi]
    exact sq_nonneg _
  · exact le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((G n).norm_starProjection_apply_le X)) h.terminal
  · intro i hi
    have he := sampled_past (h.increasing i n hi.le le_rfl) (h.past i hi)
      (h.compatible i hi) X
    rw [← h.increment hi.le le_rfl]
    have hnorm := (G n).norm_starProjection_apply_le (X - (W i).starProjection X)
    rw [map_sub,he] at hnorm
    exact le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm) (h.tails i hi)


/-- The target and the sampled subspaces determine the discrete moments.
The supplied noise is an orthonormal family perpendicular to the sampled path. -/
theorem Grid.initialize (h : Grid G W X w n δ)
    (hz : ∀ i < n, z i ∈ (G n)ᗮ) (ho : Orthonormal ℝ (fun i : Fin n => z i.val)) :
    let b := coeff (energy G X) w
    let U := direction (energy G X) w (sampled G X) z
    Orthonormal ℝ (fun i : Fin n => U i.val) ∧
    (∀ i < n, ⟪sampled G X n,U i⟫_ℝ = b i) ∧
    ‖sampled G X n - ∑ i ∈ Finset.range n, b i • U i‖^2 ≤ δ := by
  have hd : RowData (sampled G X) z (energy G X) n := by
    refine ⟨fun i j hi hj => projected_inner (h.increasing i j hi hj) X,?_,?_⟩
    · intro j hj i hi
      exact (Submodule.mem_orthogonal _ _).mp (hz i hi) _
        (h.increasing j n hj le_rfl ((G j).starProjection_apply_mem X))
    · intro i hi j hj
      simpa only [Fin.ext_iff] using
        (orthonormal_iff_ite.mp ho (⟨i,hi⟩ : Fin n) (⟨j,hj⟩ : Fin n))
  obtain ⟨hu,hc,he,hl⟩ := row_initialization h.projected_budget hd
  exact ⟨hu,hc,he.le.trans hl⟩

end RegularCapacity.Initialization
end
