import RegularCapacity.Spectral.Gordon
import RegularCapacity.Spectral.Risk

/-!
# Fixed-time probability of a small eigenvalue

The comparison hypothesis is the one-sided min-max inequality for the
specified compact domains. The second probabilistic input is a tail
bound for a deterministic quadratic form. Its use here only requires
diagonal matrices. All probabilities concern fixed choices of weights.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {n K η t q ε : ℝ} {A : Ω → Matrix ι κ ℝ} {B : κ → ℝ} {r : ι → ℝ}
variable {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ}

/-- g is already scaled by 1 / √n. The multiplier K bounds the
*square* of the operator norm. -/
def QuadTail (ν : Measure Ξ) (g : Ξ → ι → ℝ) (n K ε q : ℝ) : Prop :=
  ∀ F : Matrix ι ι ℝ, Bound F K →
    risk ν (fun ω => |g ω ⬝ᵥ F *ᵥ g ω - F.trace/n| ≤ ε) ≤ q

def momentBudget (η : ℝ) := (1/η^2)^4

omit [IsFiniteMeasure ν] in
theorem QuadTail.diagonal (hg : QuadTail ν g n K ε q)
    {a : ι → ℝ} (ha : ∀ i, (a i)^2 ≤ K) :
    risk ν (fun ω => |moment a (g ω) - avg n a| ≤ ε) ≤ q := by
  simpa only [diagonal_dot,trace_diagonal,avg] using hg (Matrix.diagonal a) (bound_diag ha)

theorem moment_power (hp : η ∈ Set.Ioc (0 : ℝ) (1/2))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/η^2)) :
    x^2 ≤ momentBudget η ∧ (x^2)^2 ≤ momentBudget η := by
  have hη := hp.1
  have hk : 1 ≤ 1/η^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith [hp.2])
  have he := pow_le_pow_left₀ hx.1 hx.2 2
  exact ⟨he.trans (pow_le_pow_right₀ hk (by decide : 2 ≤ 4)),
    by rw [← pow_mul]; exact pow_le_pow_left₀ hx.1 hx.2 4⟩

theorem moments_risk (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) (had : Admissible n η B r)
    (hg : QuadTail ν g n (momentBudget η) ε q)
    (hh : QuadTail ν h n (momentBudget η) ε q) :
    risk ν (fun ω => Moments n ε B r (g ω) (h ω)) ≤ 4*q := by
  have hη := hp.1
  have hk : 1 ≤ 1/η^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith [hp.2])
  have hb := fun j => moment_power hp ⟨(had.column_pos hη j).le,had.high j⟩
  have hr := fun i => moment_power hp ⟨(had.rows i).1,(had.rows i).2.trans (by linarith)⟩
  have h₁ := risk_and (hg.diagonal (a := r) fun i => (hr i).1)
    (hg.diagonal (a := fun i => r i ^ 2) fun i => (hr i).2)
  have h₂ := risk_and (hh.diagonal (a := B) fun j => (hb j).1)
    (hh.diagonal (a := fun j => B j ^ 2) fun j => (hb j).2)
  rw [show 4*q = q+q+(q+q) by ring]
  apply risk_transfer (risk_and h₁ h₂)
  rintro ω ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨h₁,h₂,h₃,h₄⟩


/-- The one-sided comparison at a threshold u. The auxiliary event
uses a weak inequality, the primary event a strict one. -/
def GordonComparison (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) (ν : Measure Ξ)
    (g : Ξ → ι → ℝ) (h : Ξ → κ → ℝ) (n K t u : ℝ) (B : κ → ℝ) (r : ι → ℝ) : Prop :=
  μ.real {ω | ∃ v, energy v = 1 ∧ ∀ w, Allowed (tilt r t) w K →
      primary (A ω) n B (tilt r t) v w < u} ≤
    2 * ν.real {ω | ∃ v, energy v = 1 ∧ ∀ w, Allowed (tilt r t) w K →
      auxiliary n t B r (g ω) (h ω) v w ≤ u}

theorem gap_risk (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) (had : Admissible n η B r)
    (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcmp : GordonComparison μ A ν g h n (trialBudget η) t (gordonGap η/2) B r)
    (hg : QuadTail ν g n (momentBudget η) (gordonTol η) q)
    (hh : QuadTail ν h n (momentBudget η) (gordonTol η) q) :
    risk μ (fun ω => Gap (whiten (A ω) n B (tilt r t)) (gordonGap η/2)) ≤ 8*q := by
  unfold GordonComparison at hcmp
  refine le_trans (measureReal_mono ?_) (hcmp.trans ?_)
  · intro ω hfail
    have hex : ∃ v, energy v = 1 ∧ v ⬝ᵥ whiten (A ω) n B (tilt r t) *ᵥ v < gordonGap η/2 := by
      by_contra! hn'
      exact hfail (gap_of_unit hn')
    obtain ⟨v,hv,hle⟩ := hex
    exact ⟨v,hv,fun w hw => (primary_le (A ω) n hp.1 (had.tilt hn ht) hv hw).trans_lt hle⟩
  · rw [show 8*q = 2*(4*q) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (measureReal_mono ?_).trans (moments_risk hp had hg hh)
    rintro ω ⟨v,hv,hbad⟩ hm
    obtain ⟨w,hw,hle⟩ := Moments.trial_bound hm had hn hc hp.1 ht v hv
    exact (half_lt_self (gordonGap_pos hp.1)).not_ge (hle.trans (hbad w hw))

end RegularCapacity.Spectral
end
