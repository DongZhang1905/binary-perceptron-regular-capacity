import RegularCapacity.Endpoint.Partition

/-!
# Clock blocks with adaptive tests and a common operator bound

The sample points can be fixed on the simultaneous spectral events
before passing to this deterministic argument. The row and column
tests in the integrated terms below use their current path values.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix MeasureTheory Filter Topology

universe u v w
variable {ι : Type u} {κ : Type v} {S : Type w} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ] [MeasurableSpace S]

structure Block (ι κ S : Type*) [MeasurableSpace S] where
  μ : Measure S
  finite : IsFiniteMeasure μ
  p : ℝ
  t : ℝ
  A : Matrix ι κ ℝ
  x : κ → ℝ
  Y : S → Matrix ι κ ℝ
  X : S → κ → ℝ
  V : S → Matrix κ (ι × κ) ℝ
  l : ι → ℝ
  d : ι → ℝ
  z : κ → ℝ
  e : S → ι → ℝ
  Z : S → κ → ℝ

namespace Block

attribute [instance] finite

variable (b : Block ι κ S) (n : ℝ)

def P := b.μ.real Set.univ
def T := (integratedGram b.μ b.V).trace/n
def mass := b.T n + b.P
def design := (√b.p)⁻¹ • b.A
def start := (√b.p)⁻¹ • b.x
def error := intervalError b.μ n b.V b.design b.start

def test :=
  let Δq := (b.p+b.P)*(b.t+b.T n)-b.p*b.t
  let drift := integratedDrift b.μ n b.V
  let row := ∫ s, weightedRows n (b.e s) (b.Y s) (b.V s) (b.X s) ∂b.μ
  let col := ∫ s, avg n (fun j => energy (b.V s j)/b.Z s j) ∂b.μ
  avg n (fun i => 2*b.l i*drift i-b.P*b.l i^2) +
    (avg n (fun i => weight (b.d i))*Δq - row)/b.p - avg n b.z * col

structure Controls (a D K B δ : ℝ) : Prop where
  clock : a ≤ b.p
  length : b.P ≤ 1
  trace : b.T n ≤ δ
  moment : b.t-energy b.x/n ≤ δ
  square : SquareIntegrable b.μ b.V
  rows : ∀ i, b.d i ∈ Set.Icc 0 D
  columns : ∀ j, 0 < b.z j
  minorant : ∀ᵐ s ∂b.μ, ∀ i, b.d i ≤ b.e s i
  majorant : ∀ᵐ s ∂b.μ, ∀ j, 0 < b.Z s j ∧ b.Z s j ≤ b.z j
  operator : Bound b.A K
  vector : energy b.x/n ≤ B
  matrixChange : ∀ᵐ s ∂b.μ, Bound (b.A-b.Y s) (δ^2)
  vectorChange : ∀ᵐ s ∂b.μ, energy (b.x-b.X s)/n ≤ δ^2
  row : Integrable (fun s => weightedRows n (b.e s) (b.Y s) (b.V s) (b.X s)) b.μ
  col : Integrable (fun s => avg n (fun j => energy (b.V s j)/b.Z s j)) b.μ

variable {b n} {a D K B M δ : ℝ}

theorem Controls.estimate (h : b.Controls n a D K B δ)
    (hn : 0 < n) (ha : 0 < a) (hδ : 0 < δ) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    b.test n ≤ b.error n + meshConstant a D K B M*δ*b.mass n := by
  have hT : 0 ≤ b.T n := div_nonneg (Finset.sum_nonneg (fun j _ => by
    rw [diag_apply,gram_diag h.square]; positivity)) hn.le
  have hm' : 0 ≤ (Fintype.card ι : ℝ)/n := by positivity
  have h₀ := clock_block h.square hn (ha.trans_le h.clock) hδ hD hδ.le h.moment
    h.rows h.minorant h.columns h.majorant h.operator h.vector h.matrixChange
    h.vectorChange h.row h.col b.l
  have h₁ := block_bound ha h.clock (hm'.trans hm) ⟨hm',hm⟩ hD hK hB hδ le_rfl
    le_rfl le_rfl (P := b.P) measureReal_nonneg ⟨hT,h.trace⟩
  dsimp only at h₀
  unfold test error mass T P design start
  unfold T P at h₁
  dsimp only
  linarith only [h₀,h₁]

end Block

variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {n ρ : ℕ → ℝ} {a D K B M : ℝ}

omit [∀ i, DecidableEq (J i)] in
theorem block_error_zero {b : ∀ i, Block (I i) (J i) S}
    (h : JointSequence.{u,v,w} (fun i => (b i).design) n)
    (hn : Tendsto n atTop atTop) (ha : 0 < a)
    (hb : ∀ᶠ i in atTop, (b i).Controls (n i) a D K B 1)
    (hw : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ Bound (integratedGram (b i).μ (b i).V) (ρ i^2))
    (hr : Tendsto (fun i => ρ i/n i) atTop (𝓝 0)) :
    Tendsto (fun i => (b i).error (n i)) atTop (𝓝 0) := by
  apply h (L := max 1 (B/a)) _ hr
  filter_upwards [hb,hw,hn.eventually (eventually_gt_atTop 0)] with i hi hi' hpos
  refine ⟨hi.square,hi.length,hi'.1,hi'.2,hi.trace.trans (le_max_left _ _),?_⟩
  apply le_trans _ (le_max_right _ _)
  have hp := ha.trans_le hi.clock
  rw [Block.start,energy_smul,inv_pow,Real.sq_sqrt hp.le,
    mul_div_assoc,← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right hi.vector hp.le).trans
    (div_le_div_of_nonneg_left (le_trans (div_nonneg (energy_nonneg _) hpos.le)
      hi.vector) ha hi.clock)

theorem block_limit {H : ℕ → Type*} [∀ k, Fintype (H k)]
    {b : ∀ k, H k → ∀ i, Block (I i) (J i) S}
    {w : ∀ k, H k → ℝ} {C u : ℝ}
    (hn : Tendsto n atTop atTop) (ha : 0 < a)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hw : ∀ k j, 0 ≤ w k j)
    (hmass : ∀ᶠ r in refineLimit, ∑ j, w r.1 j*(b r.1 j r.2).mass (n r.2) ≤ C)
    (h : ∀ᶠ k in atTop, ∀ j, JointSequence.{u,v,w} (fun i => (b k j i).design) n)
    (hb : ∀ δ > 0, ∀ᶠ r in refineLimit, ∀ j,
      (b r.1 j r.2).Controls (n r.2) a D K B δ)
    (hρ : ∀ᶠ r in refineLimit, ∀ j, 0 ≤ ρ r.2 ∧
      Bound (integratedGram (b r.1 j r.2).μ (b r.1 j r.2).V) (ρ r.2^2))
    (hr : Tendsto (fun i => ρ i/n i) atTop (𝓝 0))
    (ht : Tendsto (fun r : ℕ × ℕ => ∑ j, w r.1 j*(b r.1 j r.2).test (n r.2))
      refineLimit (𝓝 u)) :
    u ≤ 0 := by
  let E := fun k j i => w k j*(b k j i).error (n i)
  have he : ∀ᶠ k in atTop, ∀ j, Tendsto (E k j) atTop (𝓝 0) := by
    filter_upwards [h,eventually_curry_iff.mp (hb 1 zero_lt_one),
      eventually_curry_iff.mp hρ] with k hk hbk hρk
    intro j
    have hf := block_error_zero (b := b k j) (hk j) hn ha
      (hbk.mono (fun _ hi => hi j)) (hρk.mono (fun _ hi => hi j)) hr
    simpa only [mul_zero] using hf.const_mul (w k j)
  apply pass_blocks (C := meshConstant a D K B M*C) ht tendsto_const_nhds
    tendsto_const_nhds he
  intro δ hδ
  have hx : ∀ᶠ r in refineLimit, 0 < n r.2 ∧ (Fintype.card (I r.2) : ℝ)/n r.2 ≤ M :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ =>
      (hn.eventually (eventually_gt_atTop 0)).and hm)
  filter_upwards [hmass,hb δ hδ,hx] with r hs hc hi
  simp only [zero_add]
  have h₀ := mesh_constant_nonneg ha hD hK hB hM
  let c := meshConstant a D K B M * δ
  calc
    _ ≤ ∑ j, (E r.1 j r.2 + c * (w r.1 j * (b r.1 j r.2).mass (n r.2))) := by
      apply Finset.sum_le_sum
      intro j _
      apply (mul_le_mul_of_nonneg_left ((hc j).estimate hi.1 ha hδ hi.2 hD hK hB)
        (hw r.1 j)).trans
      unfold E c
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      apply add_le_add le_rfl
      apply (mul_le_mul_of_nonneg_left hs (mul_nonneg h₀ hδ.le)).trans
      exact le_of_eq (by ring)

end RegularCapacity.Endpoint
end
