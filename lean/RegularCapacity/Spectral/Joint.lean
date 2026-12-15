import RegularCapacity.Spectral.Resolvents

/-!
# Deterministic implication of the uniform resolvent estimates

For an interval of length P, p = P/n. The Hilbert-valued family v
stores the rows of the matrix integrand. Its Gram operator bound is ρ.
The conclusion measures only the positive part of the violation of
the target inequality.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [DecidableEq ι] [DecidableEq κ]

open Filter Topology

def jointGap (n p : ℝ) (A : Matrix ι κ ℝ) (e : ι → κ → E) (x : κ → ℝ)
    (v : κ → E) :=
  excess n (driftCost n p e v) (avg n (diagEnergy v) + baseVariance p x)
    (diagEnergy v) (rowVariance A e x v)

omit [DecidableEq ι] [DecidableEq κ] in
theorem jointGap_eq (n p : ℝ) (A : Matrix ι κ ℝ) (e : ι → κ → E) (x : κ → ℝ)
    (v : κ → E) :
    jointGap n p A e x v = max 0
      (energy (drift e v) / (n * (n*p)) +
      avg n (fun i => (max 0 (√(avg n (diagEnergy v) + p * energy x) -
          ‖act A v i + noise e x i‖)) ^ 2) - (avg n (fun j => ‖v j‖)) ^ 2) := by
  simp only [jointGap,excess,driftCost,div_div,mul_comm (n*p) n,baseVariance,
    loss,rowVariance,diagEnergy,Pi.add_apply,Real.sqrt_sq (norm_nonneg _)]

structure PathBounds (n p M ρ : ℝ) (e : ι → κ → E) (x : κ → ℝ) (v : κ → E) : Prop where
  pos : 0 < n
  columns : (Fintype.card κ : ℝ) = n
  noiseScale : 0 ≤ p
  rho : 0 ≤ ρ
  frame : Frame e p
  gram : GramBound v ρ
  trace : avg n (diagEnergy v) ≤ M
  fixed : baseVariance p x ≤ M
  ratio : √((Fintype.card ι : ℝ) / n) ≤ M

theorem PathBounds.test {n p M ρ η K δ t : ℝ} {e : ι → κ → E} {x : κ → ℝ} {v : κ → E}
    {A : Matrix ι κ ℝ} (h : PathBounds n p M ρ e x v)
    (hr : UniformResolvents A n η K δ) (hk : 0 ≤ K) (hd : 0 ≤ δ)
    (ht : K*(ρ/n) + (M+M)*δ + (M+K*M)/n ≤ t) :
    Test n η (driftCost n p e v) (avg n (diagEnergy v) + baseVariance p x)
      t (diagEnergy v) (rowVariance A e x v) := by
  intro B r had
  have he := hr.tests h.pos h.columns h.noiseScale hd h.rho h.frame h.gram x B r had
  apply he.trans
  apply add_le_add_right
  apply le_trans _ ht
  exact add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add h.trace h.fixed) hd) _)
    (div_le_div_of_nonneg_right
      (add_le_add h.trace (mul_le_mul_of_nonneg_left h.fixed hk)) h.pos.le)


/-- For any family of data, take the fixed trace tolerances first.
This covers sequences of arbitrary choices on a common event. -/
theorem joint_of_uniform {α : Type*} {l : Filter α} {I J H : α → Type*}
    [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]
    [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)]
    [∀ a, NormedAddCommGroup (H a)] [∀ a, InnerProductSpace ℝ (H a)]
    {A : ∀ a, Matrix (I a) (J a) ℝ} {e : ∀ a, I a → J a → H a}
    {v : ∀ a, J a → H a} {x : ∀ a, J a → ℝ} {n p ρ : α → ℝ} {M : ℝ}
    (hn : Tendsto n l atTop) (ho : Tendsto (fun a => ρ a / n a) l (𝓝 0))
    (hb : ∀ᶠ a in l, PathBounds (n a) (p a) M (ρ a) (e a) (x a) (v a))
    (hr : ∀ η ∈ Set.Ioc (0 : ℝ) (1/2), ∀ δ > 0, ∃ K ≥ 0,
      ∀ᶠ a in l, UniformResolvents (A a) (n a) η K δ) :
    Tendsto (fun a => jointGap (n a) (p a) (A a) (e a) (x a) (v a)) l (𝓝 0) := by
  apply joint_limit (K := M)
  · apply hb.mono
    intro a h
    have hd := div_nonneg (div_nonneg (energy_nonneg (drift (e a) (v a)))
      (mul_nonneg h.pos.le h.noiseScale)) h.pos.le
    exact ⟨h.pos,h.columns,fun _ => sq_nonneg _,fun _ => sq_nonneg _,hd,
      le_add_of_nonneg_right (mul_nonneg h.noiseScale (energy_nonneg _)),h.trace,h.ratio⟩
  intro η hη t ht
  have small : Tendsto (fun δ : ℝ => (M+M)*δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ => (M+M)*δ) 0 := by fun_prop
    simpa using hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hsmall⟩ := (pos.and (small.eventually_lt_const ht)).exists
  obtain ⟨K,hk,hr'⟩ := hr η hη δ hd
  have lim : Tendsto (fun a => K*(ρ a/n a) + (M+M)*δ + (M+K*M)/n a)
      l (𝓝 ((M+M)*δ)) := by
    simpa using (((ho.const_mul K).add (tendsto_const_nhds (x := (M+M)*δ))).add
      (hn.const_div_atTop (M+K*M)))
  apply ((hb.and hr').and (lim.eventually_lt_const hsmall)).mono
  rintro a ⟨⟨ha,hreg⟩,hle⟩
  exact ha.test hreg hk hd.le hle.le

end RegularCapacity.Spectral
end
