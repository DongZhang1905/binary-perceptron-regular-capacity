import RegularCapacity.Spectral.Square
import RegularCapacity.Spectral.Limit

/-!
# From uniform resolvents to the joint inequality

The spectral input concerns only A and the two diagonals. No evolution,
fixed vector, or noise directions occur in it. In particular, choices of
these data after observing A are allowed. A trace budget on the positive
correction suffices in place of a bound on its rank.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [DecidableEq ι] [DecidableEq κ]

/-- Equivalent to an upper bound on the operator norm of the Gram matrix. -/
def GramBound (v : κ → E) (ρ : ℝ) :=
  ∀ y : κ → ℝ, ‖∑ j, y j • v j‖^2 ≤ ρ * energy y

omit [DecidableEq ι] [DecidableEq κ] in
theorem GramBound.raise {v : κ → E} {ρ : ℝ} (h : GramBound v ρ) (F : Matrix ι κ ℝ) :
    pair v (act (Fᵀ * F) v) ≤ ρ * (Fᵀ * F).trace := by
  rw [act_mul,← act_trans,pair_sq,trace_mul_comm]
  have he : (F * Fᵀ).trace = ∑ i, energy (fun j => F i j) := by
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,energy,sq]
  rw [he,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h (fun j => F i j)

/-- Conditions on the raised coefficient and its inverse. Only one
direction of each normalized trace estimate is used. -/
structure Regularized (A : Matrix ι κ ℝ) (n K δ : ℝ) (B : κ → ℝ) (r : ι → ℝ)
    (H L : Matrix κ κ ℝ) : Prop where
  correction : ∃ F : Matrix κ κ ℝ, H = Fᵀ * F
  cost : H.trace ≤ K
  positive : ∃ F : Matrix κ κ ℝ,
    coefficient A (diagonalCost n B r) (penalty ∘ r) + H = Fᵀ * F
  inverse : (coefficient A (diagonalCost n B r) (penalty ∘ r) + H) * L = 1
  symmetric : Lᵀ = L
  traceL : L.trace ≤ n * (1 + δ)
  traceT : n * (avg n r - δ) ≤ (rowResolvent A (penalty ∘ r) L).trace
  bound : ∀ x, energy (rowMap A (penalty ∘ r) L *ᵥ x) ≤ K * energy x

def UniformResolvents (A : Matrix ι κ ℝ) (n η K δ : ℝ) :=
  ∀ B r, Admissible n η B r → ∃ H L, Regularized A n K δ B r H L

variable {n η K δ p ρ : ℝ} {e : ι → κ → E} {v : κ → E} {A : Matrix ι κ ℝ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem avg_diag (v : κ → E) (n : ℝ) : avg n (diagEnergy v) = pair v v / n := by
  rw [pair_sq]
  rfl

theorem Frame.drift_le (h : Frame e p) (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (v : κ → E) : driftCost n p e v ≤ avg n (diagEnergy v) := by
  rw [avg_diag]
  exact div_le_div_of_nonneg_right (h.drift_energy hc v) hn.le

omit [DecidableEq ι] [DecidableEq κ] in
theorem testError_bound {H L : Matrix κ κ ℝ} {T : Matrix ι ι ℝ} {U D b V : ℝ}
    (hn : 0 < n) (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (hd : 0 ≤ D) (hu : 0 ≤ U)
    (hv : D ≤ V) (hg : GramBound v ρ) (hf : ∃ F : Matrix κ κ ℝ, H = Fᵀ * F)
    (hcost : H.trace ≤ K) (hl : L.trace ≤ n*(1+δ)) (ht : n*(b-δ) ≤ T.trace) :
    testError n D U b L T (pair v (act H v)) K ≤
      K * (ρ/n) + (V+U)*δ + (V + K*U)/n := by
  obtain ⟨F,rfl⟩ := hf
  have hh := (hg.raise F).trans (mul_le_mul_of_nonneg_left hcost hr)
  have hl' := mul_le_mul_of_nonneg_left hl hd
  have ht' := mul_le_mul_of_nonneg_left ht hu
  have hv' := mul_le_mul_of_nonneg_right hv (mul_nonneg hn.le hδ)
  unfold testError
  rw [div_le_iff₀ hn, add_mul,add_mul,mul_assoc K (ρ/n) n,div_mul_cancel₀ _ hn.ne',
    div_mul_cancel₀ _ hn.ne']
  linarith


/-- Stable tests for data chosen after observing the matrix. -/
theorem UniformResolvents.tests (a : UniformResolvents A n η K δ) (hn : 0 < n)
    (hc : (Fintype.card κ : ℝ) = n) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hr : 0 ≤ ρ)
    (h : Frame e p) (hg : GramBound v ρ) (x : κ → ℝ) :
    let V := avg n (diagEnergy v)
    let U := baseVariance p x
    Test n η (driftCost n p e v) (V+U)
      (K*(ρ/n) + (V+U)*δ + (V+K*U)/n) (diagEnergy v) (rowVariance A e x v) := by
  intro V U B r had
  obtain ⟨H,L,hh⟩ := a B r had
  obtain ⟨F,hf⟩ := hh.positive
  have sym := show (coefficient A (diagonalCost n B r) (penalty ∘ r) + H)ᵀ =
      coefficient A (diagonalCost n B r) (penalty ∘ r) + H by
    rw [hf,transpose_mul,transpose_transpose]
  have hD : 0 ≤ driftCost n p e v :=
    div_nonneg (div_nonneg (energy_nonneg _) (mul_nonneg hn.le hp)) hn.le
  have hU : 0 ≤ U := mul_nonneg hp (energy_nonneg x)
  have ht := square_test hn hp h A x v B r H L sym hh.symmetric hh.inverse
    (factor_nonneg hf) (hh.bound x)
  exact ht.trans (add_le_add_right
    (testError_bound hn hδ hr hD hU (h.drift_le hn hc v) hg hh.correction hh.cost
      hh.traceL hh.traceT) _)

/-- A deterministic, finite-dimensional bound. In particular, replacing A
by a matrix at a time chosen from a family with common estimates costs
no additional probability. -/
theorem UniformResolvents.joint (a : UniformResolvents A n η K δ) (hn : 0 < n)
    (hc : (Fintype.card κ : ℝ) = n) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hk : 0 ≤ K) (hη : η ∈ Set.Ioc (0 : ℝ) (1/2))
    (h : Frame e p) (hg : GramBound v ρ) (x : κ → ℝ) {M : ℝ}
    (hm : √((Fintype.card ι : ℝ) / n) ≤ M) (hv : avg n (diagEnergy v) ≤ M) :
    let V := avg n (diagEnergy v)
    let U := baseVariance p x
    excess n (driftCost n p e v) (V+U) (diagEnergy v) (rowVariance A e x v) ≤
      16*η*M + 4*(3+M)*((K*(ρ/n) + (V+U)*δ + (V+K*U)/n)/η) := by
  intro V U
  have hU : 0 ≤ U := mul_nonneg hp (energy_nonneg x)
  have hV : 0 ≤ V := avg_nonneg hn.le fun _ => sq_nonneg _
  have hD : 0 ≤ driftCost n p e v :=
    div_nonneg (div_nonneg (energy_nonneg _) (mul_nonneg hn.le hp)) hn.le
  exact excess_le hn hc (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hD
    (le_add_of_nonneg_right hU) hv hm hη.1 hη.2 (by positivity)
    (a.tests hn hc hp hδ hr h hg x)

end RegularCapacity.Spectral
end
