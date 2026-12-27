import RegularCapacity.ScaleGame.Row

/-!
# A projected step and a uniform bound for coordinate rounding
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

def sqDist (x y : Fin n → ℝ) := (x-y) ⬝ᵥ (x-y)
def square (v : Fin n → ℝ) := v ⬝ᵥ v

theorem dist_nonneg (x y : Fin n → ℝ) : 0 ≤ sqDist x y := by
  unfold sqDist dotProduct
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem energy (hx : ∀ i, |x i| ≤ K) : square x ≤ n*K^2 := by
  calc
    square x ≤ ∑ _ : Fin n, K^2 := by
      unfold square dotProduct
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq]
      exact sq_le_sq.mpr ((hx i).trans (le_abs_self _))
    _ = _ := by simp

theorem distance (hx : ∀ i, |x i-y i| ≤ D) : sqDist x y ≤ n*D^2 := energy hx

def Projects (C : Set (Fin n → ℝ)) (v y : Fin n → ℝ) :=
  y ∈ C ∧ ∀ z ∈ C, (v-y) ⬝ᵥ (z-y) ≤ 0

theorem expand (p q : Fin n → ℝ) :
    (p-q) ⬝ᵥ (p-q) = p ⬝ᵥ p - 2*(q ⬝ᵥ p) + q ⬝ᵥ q := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm p q]
  ring

theorem contraction (hp : Projects C v y) (hz : z ∈ C) : sqDist y z ≤ sqDist v z := by
  have he : v-z = (v-y) - (z-y) := by abel
  have hr : sqDist y z = sqDist z y := by
    rw [sqDist,sqDist,← neg_sub z y,neg_dotProduct,dotProduct_neg,neg_neg]
  rw [hr]
  unfold sqDist
  rw [he,expand (v-y) (z-y),dotProduct_comm (z-y) (v-y)]
  have h := dist_nonneg v y
  unfold sqDist at h
  linarith only [h,hp.2 z hz]

theorem step (hp : Projects C (x-γ • q) y) (hz : z ∈ C) :
    2*γ*(q ⬝ᵥ (x-z)) ≤ sqDist x z - sqDist y z + γ^2*square q := by
  have hd := contraction hp hz
  have he : x-γ • q-z = x-z-γ • q := by abel
  unfold sqDist at hd ⊢
  rw [he,expand (x-z) (γ • q),smul_dotProduct,smul_dotProduct,dotProduct_smul] at hd
  simp only [smul_eq_mul] at hd
  unfold square
  linarith only [hd]

theorem rounding (hδ : ∀ i, |p i-q i| ≤ δ) (hv : ∀ i, |v i| ≤ D) :
    p ⬝ᵥ v ≤ q ⬝ᵥ v + n*(δ*D) := by
  rw [← sub_le_iff_le_add',← sub_dotProduct]
  calc
    _ ≤ ∑ _ : Fin n, δ*D := Finset.sum_le_sum fun i _ => by
      rw [Pi.sub_apply]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hδ i) (hv i) (abs_nonneg _) ((abs_nonneg _).trans (hδ i))
    _ = _ := by simp

end RegularCapacity.Regret
end

/-!
# A telescoping bound including the rounding error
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

def Update (C : Set (Fin n → ℝ)) (γ K ε : ℝ) (x p y : Fin n → ℝ) : Prop :=
  ∃ q, Projects C (x-γ • q) y ∧ square q ≤ K^2 ∧
    ∀ z ∈ C, p ⬝ᵥ (x-z) ≤ q ⬝ᵥ (x-z) + ε

structure Schedule (j : ℕ) (γ K R ε : ℝ) : Prop where
  iterations : 0 < j
  positive : 0 < γ
  variance : γ*K^2 ≤ ε
  duration : R^2 ≤ j*γ*ε

theorem single (hγ : 0 < γ) (hk : γ*K^2 ≤ ε)
    (hu : Update C γ K ε x p y) (hz : z ∈ C) :
    2*γ*(p ⬝ᵥ (x-z)) ≤ sqDist x z - sqDist y z + 3*γ*ε := by
  obtain ⟨q,hp,hq,he⟩ := hu
  linarith only [step hp hz,mul_le_mul_of_nonneg_left (he z hz) hγ.le,
    mul_le_mul_of_nonneg_left hq (sq_nonneg γ),mul_le_mul_of_nonneg_left hk hγ.le]

def Guarantee (C : Set (Fin n → ℝ)) (j : ℕ) (ε : ℝ)
    (X G : ℕ → Fin n → ℝ) :=
  ∀ z ∈ C, ∑ k ∈ Finset.range j, G k ⬝ᵥ (X k-z) ≤ j*(2*ε)

theorem total (hs : Schedule j γ K R ε) (hx : ∀ z ∈ C, sqDist (X 0) z ≤ R^2)
    (hu : ∀ k < j, Update C γ K ε (X k) (G k) (X (k+1))) :
    Guarantee C j ε X G := by
  intro z hz
  have he := Finset.sum_le_sum (s := Finset.range j) fun k hk =>
    single hs.positive hs.variance (hu k (Finset.mem_range.mp hk)) hz
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_range_sub'
    (fun k => sqDist (X k) z),Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*γ by linarith [hs.positive])
  linarith only [he,hs.duration,hx z hz,dist_nonneg (X j) z]

theorem schedule (he : 0 < ε) (hk : 0 < K) (hr : 0 < R)
    (hj : R^2*K^2/ε^2 ≤ (j:ℝ)) : Schedule j (ε/K^2) K R ε := by
  have hu := (div_le_iff₀ (by positivity)).mp hj
  refine ⟨by exact_mod_cast (show (0:ℝ) < j from lt_of_lt_of_le (by positivity) hj),by positivity,
    (div_mul_cancel₀ _ (by positivity)).le,?_⟩
  field_simp
  linarith only [hu]

end RegularCapacity.Regret
end
