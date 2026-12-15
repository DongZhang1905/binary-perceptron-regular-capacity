import RegularCapacity.Spectral.Noise
import RegularCapacity.Spectral.Elimination

/-!
# The two trace terms and the stable test

Completing a square leaves the contribution of the raised directions,
two normalized traces, and one rank-one cross term. This file retains
all four terms, including their signs and normalizations.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [DecidableEq ι] [DecidableEq κ]

def coefficient (A : Matrix ι κ ℝ) (c : κ → ℝ) (d : ι → ℝ) :=
  diagonal c + Aᵀ * diagonal d * A

def rowMap (A : Matrix ι κ ℝ) (d : ι → ℝ) (L : Matrix κ κ ℝ) :=
  diagonal d * A * L

def rowResolvent (A : Matrix ι κ ℝ) (d : ι → ℝ) (L : Matrix κ κ ℝ) :=
  diagonal d - rowMap A d L * (Aᵀ * diagonal d)

theorem expand_square (A : Matrix ι κ ℝ) (c : κ → ℝ) (d : ι → ℝ)
    (H : Matrix κ κ ℝ) (v j : κ → E) (m : ι → E) :
    pair v (act (coefficient A c d + H) v) -
      2*pair v (j - act (Aᵀ * diagonal d) m) + pair m (act (diagonal d) m) =
    (∑ k, c k * ‖v k‖^2) + (∑ i, d i * ‖(act A v + m) i‖^2) +
      pair v (act H v) - 2*pair v j := by
  rw [coefficient,act_add,act_add,pair_add_right,pair_add_right,pair_diag,
    pair_sub_right,act_mul,act_mul,act_mul,← act_trans,← act_trans,
    ← pair_diag d,act_add_vec,pair_add_left,pair_add_right,pair_add_right,
    act_symm (diagonal_transpose d) m (act A v)]
  ring

theorem trace_identity {e : ι → κ → E} {p : ℝ} (h : Frame e p)
    (A : Matrix ι κ ℝ) (d : ι → ℝ) {L : Matrix κ κ ℝ} (hL : Lᵀ = L)
    (x : κ → ℝ) (l : ι → ℝ) :
    let m := noise e x
    let g := linear e l - act (Aᵀ * diagonal d) m
    pair m (act (diagonal d) m) - pair g (act L g) =
      p * energy x * (rowResolvent A d L).trace - p * energy l * L.trace +
        2 * pair m (act (rowMap A d L) (linear e l)) := by
  intro m g
  have aux : ∀ v : κ → E,
      pair (act (Aᵀ * diagonal d) m) (act L v) =
        pair m (act (rowMap A d L) v) := by
    intro v
    rw [act_trans,transpose_mul,diagonal_transpose,transpose_transpose,← act_mul]
    rfl
  have gm : ∀ i j, ⟪m i,m j⟫_ℝ = if i = j then p * energy x else 0 := h.noise_gram x
  unfold g
  rw [act_sub_vec,pair_sub_left,pair_sub_right,pair_sub_right,
    act_symm hL (linear e l) (act _ m),aux,aux,← act_mul (rowMap A d L),
    quadratic_orthogonal _ gm,quadratic_orthogonal _ (h.linear_gram l),
    quadratic_orthogonal _ gm,rowResolvent,trace_sub]
  ring


def driftCost (n p : ℝ) (e : ι → κ → E) (v : κ → E) :=
  energy (drift e v) / (n*p) / n

def baseVariance (p : ℝ) (x : κ → ℝ) := p * energy x

def diagEnergy (v : κ → E) (j : κ) := ‖v j‖^2

def rowVariance (A : Matrix ι κ ℝ) (e : ι → κ → E) (x : κ → ℝ)
    (v : κ → E) := diagEnergy (act A v + noise e x)

def diagonalCost (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) (j : κ) := 1 / B j - avg n r

def testError (n D U b : ℝ) (L : Matrix κ κ ℝ) (T : Matrix ι ι ℝ) (raise K : ℝ) :=
  (raise + D * (L.trace - n) + U * (n*b - T.trace) + (D + K*U)) / n

omit [DecidableEq ι] [DecidableEq κ] in
theorem rearrange {n D U raise K : ℝ} (hn : 0 < n)
    (B W : κ → ℝ) (r R : ι → ℝ) (L : Matrix κ κ ℝ) (T : Matrix ι ι ℝ)
    (h : U * T.trace - D * L.trace - (D + K*U) ≤
      (∑ j, diagonalCost n B r j * W j) + (∑ i, penalty (r i) * R i) + raise - 2*(n*D)) :
    D + avg n (fun i => r i * (avg n W + U) - penalty (r i)*R i) ≤
      avg n (fun j => W j / B j) + testError n D U (avg n r) L T raise K := by
  have he : (∑ j, diagonalCost n B r j * W j) =
      (∑ j, W j / B j) - avg n r * (n * avg n W) := by
    rw [show n * avg n W = ∑ j, W j from mul_div_cancel₀ _ hn.ne',
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold diagonalCost
    ring
  rw [he] at h
  rw [avg_sub,avg_mul_right,testError]
  have hw : avg n (fun j => W j / B j) = (∑ j, W j / B j) / n := rfl
  have hr : avg n (fun i => penalty (r i)*R i) = (∑ i, penalty (r i)*R i) / n := rfl
  rw [hw,hr]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_sub,mul_div_cancel₀ _ hn.ne',mul_add n (_ / n),
    mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne']
  linarith


theorem square_test {n p K : ℝ} {e : ι → κ → E} (hn : 0 < n) (hp : 0 ≤ p)
    (h : Frame e p) (A : Matrix ι κ ℝ) (x : κ → ℝ) (v : κ → E)
    (B : κ → ℝ) (r : ι → ℝ) (H L : Matrix κ κ ℝ)
    (hsym : (coefficient A (diagonalCost n B r) (penalty ∘ r) + H)ᵀ =
      coefficient A (diagonalCost n B r) (penalty ∘ r) + H)
    (hl : Lᵀ = L)
    (hinv : (coefficient A (diagonalCost n B r) (penalty ∘ r) + H)*L = 1)
    (hpos : ∀ w : κ → E, 0 ≤ pair w
      (act (coefficient A (diagonalCost n B r) (penalty ∘ r) + H) w))
    (hmap : energy (rowMap A (penalty ∘ r) L *ᵥ x) ≤ K * energy x) :
    let D := driftCost n p e v
    let U := baseVariance p x
    let W := diagEnergy v
    let R := rowVariance A e x v
    D + avg n (fun i => r i * (avg n W + U) - penalty (r i)*R i) ≤
      avg n (fun j => W j / B j) +
        testError n D U (avg n r) L (rowResolvent A (penalty ∘ r) L) (pair v (act H v)) K := by
  intro D U W R
  let d := penalty ∘ r
  let c := diagonalCost n B r
  let m := noise e x
  let l := slopeVector (n*p) (drift e v)
  let j := linear e l
  let g := j - act (Aᵀ * diagonal d) m
  have he : p * energy l = D := by
    change p * energy l = energy (drift e v) / (n*p) / n
    rw [eq_div_iff hn.ne',← slope_energy]
    unfold l
    ring
  have hj : pair v j = n*D := by
    unfold j l D driftCost
    rw [slope_pair,mul_div_cancel₀ _ hn.ne']
  have hc := complete_square hsym hinv hpos v g
  have hm := expand_square A c d H v j m
  have ht := trace_identity h A d hl x l
  have hb := h.cross_bound hp (rowMap A d L) x l hmap
  dsimp only at ht
  rw [he] at ht hb
  rw [hj] at hm
  apply rearrange hn
  change U*(rowResolvent A d L).trace - D*L.trace - (D + K*U) ≤
    (∑ k, c k * ‖v k‖^2) + (∑ i, d i * ‖(act A v + m) i‖^2) + pair v (act H v) - 2*(n*D)
  change -pair g (act L g) ≤ pair v (act (coefficient A c d + H) v) - 2*pair v g at hc
  change pair m (act (diagonal d) m) - pair g (act L g) =
    U*(rowResolvent A d L).trace - D*L.trace + 2*pair m (act (rowMap A d L) j) at ht
  change -(D + K*U) ≤ 2*pair m (act (rowMap A d L) j) at hb
  linarith

end RegularCapacity.Spectral
end
