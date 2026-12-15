import RegularCapacity.Spectral.WhitenChange

/-!
# Stability of both clipped traces near one good matrix

Here R bounds the squared Frobenius distance between the two matrices.
The squared trace errors scale as δ² + R/n. Only the reference matrix
has to have a spectral gap.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A A' : Matrix ι κ ℝ} {B B' : κ → ℝ} {r r' : ι → ℝ}
variable {η n M δ R c : ℝ}

def clippedBudget (η c : ℝ) := (1/η^2)*(1/c^2)*(1/η^2)

def clippedModulus (η c M : ℝ) :=
  let K := 1/η^2
  let J := 1/c^2
  let D := 1*(1/√(η/2))^2
  let V := clipModulus c (totalModulus η M)
  productConstant (K*J) K (productConstant K J D V) D

theorem clippedModulus_nonneg (η c : ℝ) (hm : 0 ≤ M) : 0 ≤ clippedModulus η c M := by
  have hu := totalModulus_nonneg η hm
  simp only [clippedModulus,productConstant,clipModulus]
  positivity

theorem clippedBound (h : Admissible n η B r) (hp : 0 < η) (hc : 0 < c)
    (s : Spectrum (whiten A n B r)) : Bound (clippedL s c) (clippedBudget η c) := by
  have he := h.root_bound hp
  exact (he.mul (s.raisedInv_bound c hc) (by positivity)).mul he (by positivity)

theorem clipped_diff (h : Admissible n η B r) (h' : Admissible n η B' r')
    (hp : 0 < η) (hc : 0 < c) (hn : 0 < n) (hd : 0 ≤ δ) (hcard : (Fintype.card κ : ℝ) = n)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (hb : Near B B' δ) (hr : Near r r' δ)
    (ha : Bound A M) (ha' : Bound A' M) (hR : frobSq (A-A') ≤ R)
    (hg : Gap (whiten A' n B' r') c)
    (s : Spectrum (whiten A n B r)) (s' : Spectrum (whiten A' n B' r')) :
    FrobDiff (clippedL s c) (clippedL s' c) (n*δ^2+R) (clippedModulus η c M) := by
  have hf := whiten_both h h' hp hn hd hcard hm hb hr ha ha' hR
  have hi := s.raisedInv_diff s' hg hc hf
  have hr' := (root_diff h h' hp hb).frob (by positivity)
    (by rw [hcard,one_mul] : (Fintype.card κ : ℝ) ≤ 1*n)
  have hu := hr'.enlarge (by positivity) (le_add_of_nonneg_right ((frobSq_nonneg _).trans hR))
  have hl := hu.mul hi (h.root_bound hp) (s'.raisedInv_bound c hc) (by positivity) (by positivity)
  exact hl.mul hu ((h.root_bound hp).mul (s.raisedInv_bound c hc) (by positivity))
    (h'.root_bound hp) (by positivity) (by positivity)

def clippedRowModulus (η c M : ℝ) :=
  let K := 1/η^2
  let D := M*K^2
  let Z := productConstant K M D 1
  let H := productConstant (K*M) (clippedBudget η c) Z (clippedModulus η c M)
  2*D + 2*productConstant (K*M*clippedBudget η c) (K*M) H Z

theorem clippedRowModulus_nonneg (η c : ℝ) (hm : 0 ≤ M) :
    0 ≤ clippedRowModulus η c M := by
  have hl := clippedModulus_nonneg η c hm
  simp only [clippedRowModulus,productConstant,clippedBudget]
  positivity


def clippedRow (s : Spectrum (whiten A n B r)) (c : ℝ) :=
  rowResolvent A (penalty ∘ r) (clippedL s c)

theorem clippedRow_diff (h : Admissible n η B r) (h' : Admissible n η B' r')
    (hp : 0 < η) (hc : 0 < c) (hn : 0 < n) (hd : 0 ≤ δ) (hcard : (Fintype.card κ : ℝ) = n)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (hb : Near B B' δ) (hr : Near r r' δ)
    (ha : Bound A M) (ha' : Bound A' M) (hR : frobSq (A-A') ≤ R)
    (hg : Gap (whiten A' n B' r') c)
    (s : Spectrum (whiten A n B r)) (s' : Spectrum (whiten A' n B' r')) :
    FrobDiff (clippedRow s c) (clippedRow s' c) (n*δ^2+R) (clippedRowModulus η c M) := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have hl := clipped_diff h h' hp hc hn hd hcard hm hb hr ha ha' hR hg s s'
  have hd' := (penalty_diff h h' hp hr).frob (by positivity) ((div_le_iff₀ hn).mp hm)
  have hD := hd'.enlarge (by positivity) (le_add_of_nonneg_right ((frobSq_nonneg _).trans hR))
  have hΔ : FrobDiff A A' (n*δ^2+R) 1 := by
    rw [FrobDiff,one_mul]
    exact hR.trans (le_add_of_nonneg_left (by positivity))
  have hz := hD.mul hΔ (h.penalty_bound hp) ha' (by positivity) hm'
  have hu := (h.penalty_bound hp).mul ha (by positivity)
  have hu' := (h'.penalty_bound hp).mul ha' (by positivity)
  have hx := clippedBound h hp hc s
  have hv := hz.mul hl hu (clippedBound h' hp hc s') (by positivity)
    (by unfold clippedBudget; positivity)
  have hw := hv.mul hz.transpose (hu.mul hx (by positivity)) (hu'.transpose (by positivity))
    (by unfold clippedBudget; positivity) (by positivity)
  rw [transpose_mul,transpose_mul,diagonal_transpose,
    diagonal_transpose] at hw
  exact hD.sub hw

omit [DecidableEq ι] in
theorem FrobDiff.small_trace {F G : Matrix ι ι ℝ} {E K J a : ℝ}
    (h : FrobDiff F G E K) (hn : 0 < n) (hm : (Fintype.card ι : ℝ) ≤ J*n)
    (ha : 0 ≤ a) (he : J*K*(E/n) ≤ a^2) : |F.trace/n-G.trace/n| ≤ a :=
  le_of_sq_le_sq ((h.normalized hn hm).trans he) ha

end RegularCapacity.Spectral
end
