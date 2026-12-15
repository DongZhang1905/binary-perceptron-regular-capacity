import RegularCapacity.Endpoint.Block

/-!
# Summing errors over a clock partition

The filter used below takes the dimension to infinity for each fixed
mesh before passing to finer meshes. There is no bound uniform in the
number of blocks on the spectral error of a single block.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Filter Topology

variable {a p P T m M δ D K B α β γ : ℝ}

def meshConstant (a D K B M : ℝ) := (2*D*(K+1+M*(B+1))+2*M)/a

theorem mesh_constant_nonneg (ha : 0 < a) (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hM : 0 ≤ M) : 0 ≤ meshConstant a D K B M := by
  unfold meshConstant
  positivity

theorem block_bound (ha : 0 < a) (hp : a ≤ p) (hM : 0 ≤ M) (hm : m ∈ Set.Icc 0 M)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hα : α ≤ δ^2) (hβ : β ≤ δ^2) (hγ : γ ≤ δ)
    (hP : 0 ≤ P) (hT : T ∈ Set.Icc 0 δ) :
    blockError δ D K B α β γ m p T P ≤ meshConstant a D K B M*δ*(T+P) := by
  have h₁ : δ*K+α/δ ≤ (K+1)*δ := by
    have := (div_le_iff₀ hδ).mpr (show α ≤ δ*δ by rwa [← sq])
    linarith
  have h₂ : m*(δ*B+β/δ) ≤ M*(B+1)*δ := by
    have := (div_le_iff₀ hδ).mpr (show β ≤ δ*δ by rwa [← sq])
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith : δ*B+β/δ ≤ (B+1)*δ) hm.1).trans
      (mul_le_mul_of_nonneg_right hm.2 (by positivity))
  have h₃ : m*P*(T+γ) ≤ 2*M*δ*(T+P) := by
    calc
      _ ≤ m*P*(2*δ) := mul_le_mul_of_nonneg_left (by linarith [hT.2]) (mul_nonneg hm.1 hP)
      _ = 2*m*δ*P := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm.2 (by norm_num)) hδ.le) (le_add_of_nonneg_left hT.1)
        hP (by positivity)
  have h₄ : unfreezeError δ D K B α β m T P ≤
      2*D*((K+1+M*(B+1))*δ*(T+P)) := by
    unfold unfreezeError
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn := hT.1
    apply (add_le_add (mul_le_mul_of_nonneg_right h₁ hn)
      (mul_le_mul_of_nonneg_right h₂ hP)).trans
    linarith only [show 0 ≤ M*(B+1)*δ*T by positivity,show 0 ≤ (K+1)*δ*P by positivity]
  rw [blockError,meshConstant,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div₀ _ _ ha hp
  · have := hT.1
    positivity
  · linarith only [h₃,h₄]

def refineLimit : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

instance : refineLimit.NeBot := by
  rw [neBot_iff]
  intro h
  have hf := eventually_curry_iff.mp (eventually_false_iff_eq_bot.mpr h)
  obtain ⟨k,hk⟩ := hf.exists
  exact hk.exists.choose_spec

theorem iterated_limit {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {x : ℝ}
    (h : ∀ᶠ k in atTop, Tendsto (fun i => f (k,i)) atTop (𝓝 (g k)))
    (hg : Tendsto g atTop (𝓝 x)) : Tendsto f refineLimit (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    apply eventually_curry_iff.mpr
    filter_upwards [h,hg.eventually_const_lt hy] with k hk hky
    exact hk.eventually_const_lt hky
  · intro y hy
    apply eventually_curry_iff.mpr
    filter_upwards [h,hg.eventually_lt_const hy] with k hk hky
    exact hk.eventually_lt_const hky

variable {I : ℕ → Type*} [∀ k, Fintype (I k)]

theorem finite_errors {E : ∀ k, I k → ℕ → ℝ}
    (he : ∀ᶠ k in atTop, ∀ j, Tendsto (E k j) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ × ℕ => ∑ j, E r.1 j r.2) refineLimit (𝓝 0) := by
  apply iterated_limit _ (tendsto_const_nhds (x := (0:ℝ)))
  filter_upwards [he] with k hk
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (f := E k)
    (a := fun _ => (0:ℝ)) Finset.univ (fun j _ => hk j)

theorem pass_blocks {C u v : ℝ} {U V err : ℕ × ℕ → ℝ}
    {E : ∀ k, I k → ℕ → ℝ}
    (hu : Tendsto U refineLimit (𝓝 u)) (hv : Tendsto V refineLimit (𝓝 v))
    (herr : Tendsto err refineLimit (𝓝 0))
    (he : ∀ᶠ k in atTop, ∀ j, Tendsto (E k j) atTop (𝓝 0))
    (h : ∀ δ > 0, ∀ᶠ r in refineLimit,
      U r ≤ V r + err r + (∑ j, E r.1 j r.2) + C*δ) :
    u ≤ v := by
  apply le_of_forall_pos_le_add
  intro ε he'
  obtain ⟨δ,hδ,hc,_⟩ := small_mesh C 0 he' he'
  have hh := le_of_tendsto_of_tendsto hu
    (((hv.add herr).add (finite_errors he)).add_const (C*δ)) (h δ hδ)
  simp only [add_zero] at hh
  exact hh.trans (by linarith)

end RegularCapacity.Endpoint
end
