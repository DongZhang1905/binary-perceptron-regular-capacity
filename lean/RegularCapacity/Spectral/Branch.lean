import RegularCapacity.Spectral.Cutoff
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stability of the two trace equations

A finite-dimensional continuation argument. The center of the row trace is
the empirical average, so the same proof works for every admissible pair
without passing to a limit law. The errors are measured on the deleted
quadratic forms before taking reciprocals.
-/

set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {n η : ℝ} {B : κ → ℝ} {r : ι → ℝ}

theorem abs_avg_le (hn : 0 < n) (x : ι → ℝ) :
    |avg n x| ≤ avg n (fun i => |x i|) := by
  rw [avg,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le

def response (b x : ℝ) := b / (1 + b*x)

theorem response_bound {b z d U : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    (hz : |z| ≤ U) (hu : b*U ≤ 1-d) :
    d * |response b z - b| ≤ b^2 * U := by
  have hl : d ≤ 1+b*z := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hb
    linarith
  have hp := hd.trans_le hl
  have hid : response b z - b = -(b^2*z)/(1+b*z) := by
    unfold response
    field_simp
    ring
  rw [hid,abs_div,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg b),abs_of_pos hp]
  calc
    _ ≤ (1+b*z)*(b^2*|z|/(1+b*z)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = b^2 * |z| := mul_div_cancel₀ _ hp.ne'
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (sq_nonneg _)

theorem response_avg {b z : ι → ℝ} {d U : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, |z i| ≤ U) (hu : ∀ i, b i*U ≤ 1-d) :
    d * |avg n (fun i => response (b i) (z i)) - avg n b| ≤
    avg n (fun i => b i^2) * U := by
  rw [← avg_sub]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_avg_le hn _) hd.le)
  rw [← avg_mul,← avg_mul_right]
  exact avg_mono hn.le fun i => response_bound hd (hb i) (hz i) (hu i)


/-- The two off-diagonal slopes may be quite different. Only their
product needs to lie below the stability threshold. -/
theorem coupled_error {x y a b d ε K : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hak : a ≤ K) (he : 0 ≤ ε)
    (hstab : a*b ≤ 1-η) (hm : 1-η + η/2 ≤ d^2)
    (h₁ : d*x ≤ a*(y+ε)) (h₂ : d*y ≤ b*(x+ε)) (hp : 0 < η) :
    η/2*x ≤ (1+K)*ε := by
  have step := mul_le_mul_of_nonneg_left h₁ hd.1
  have back := mul_le_mul_of_nonneg_left h₂ ha
  have cross := mul_le_mul_of_nonneg_right hstab (add_nonneg hx he)
  have diag : d*a ≤ K := (mul_le_of_le_one_left ha hd.2).trans hak
  linarith only [step,back,cross,mul_le_mul_of_nonneg_right diag he,
    mul_le_mul_of_nonneg_right hm hx,mul_nonneg hp.le he]

theorem Admissible.second (had : Admissible n η B r) (hn : 0 < n)
    (hc : (Fintype.card κ : ℝ) = n) (hp : 0 < η) :
    avg n (fun j => B j ^ 2) ∈ Set.Icc (1 : ℝ) (1/η^2) ∧
    avg n (fun i => r i ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := sq_avg_le hn hc B
  rw [had.mean,one_pow] at hb
  have hr := avg_nonneg (f := fun i => r i ^ 2) hn.le fun i => sq_nonneg _
  refine ⟨⟨hb,?_⟩,hr,?_⟩
  · have h := avg_mono hn.le (fun j => show B j ^ 2 ≤ 1/η^2 * B j by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (had.high j) (by linarith [had.low j]))
    rwa [avg_mul,had.mean,mul_one] at h
  · exact (le_mul_of_one_le_left hr hb).trans (had.stable.trans (by linarith))

/-- Exact scalar representation, with errors in the two deleted quadratic
forms. The variables z and w already include the respective shifts. -/
def TraceEquations (n ε : ℝ) (B : κ → ℝ) (r : ι → ℝ) (t s e : ℝ) : Prop :=
  ∃ (z : ι → ℝ) (w : κ → ℝ),
    (∀ i, |z i - (s-1)| ≤ ε) ∧ (∀ j, |w j - (e-t*avg n r)| ≤ ε) ∧
    e = avg n (fun i => response (t*r i) (z i)) ∧
    s = avg n (fun j => response (B j) (w j))

def deviation (n : ℝ) (r : ι → ℝ) (t s e : ℝ) := max |s-1| |e-t*avg n r|


variable {t s e ε R K : ℝ}

theorem near_center {z x ε : ℝ} (hz : |z-x| ≤ ε) : |z| ≤ |x|+ε := by
  calc
    |z| = |x+(z-x)| := by rw [add_sub_cancel]
    _ ≤ |x|+|z-x| := abs_add_le _ _
    _ ≤ _ := by gcongr

theorem TraceEquations.local_bound (h : TraceEquations n ε B r t s e)
    (had : Admissible n η B r) (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : 0 ≤ ε) (hk : 1 ≤ K) (hk' : 1/η^2 ≤ K)
    (hr : K*(deviation n r t s e + ε) ≤ η/4) :
    η/2 * deviation n r t s e ≤ (1+K)*ε := by
  obtain ⟨hz,hw,hz',hw',heq,hsq⟩ := h
  obtain ⟨hB,hC⟩ := had.second hn hc hp.1
  let d := 1-η/4
  have hd : 0 < d := by unfold d; linarith [hp.2]
  have hd' : d ∈ Set.Icc (0 : ℝ) 1 := ⟨hd.le,by unfold d; linarith [hp.1]⟩
  have hm : 1-η + η/2 ≤ d^2 := by unfold d; nlinarith
  have hu : ∀ i, t*r i ∈ Set.Icc (0 : ℝ) (r i) := fun i =>
    ⟨mul_nonneg ht.1 (had.rows i).1,mul_le_of_le_one_left (had.rows i).1 ht.2⟩
  have h₁ : d * |e-t*avg n r| ≤ avg n (fun i => r i ^ 2) * (|s-1|+ε) := by
    rw [heq,← avg_mul]
    apply le_trans (response_avg (b := fun i => t*r i) hn hd
      (fun i => (hu i).1) (fun i => near_center (hz' i)) ?_)
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact avg_mono hn.le fun i => pow_le_pow_left₀ (hu i).1 (hu i).2 2
    · intro i
      calc
        _ ≤ K*(deviation n r t s e + ε) := mul_le_mul
          (by linarith [(hu i).2,(had.rows i).2,hp.1])
          (add_le_add_left (le_max_left _ _) ε) (by positivity) (by linarith)
        _ ≤ 1-d := hr.trans (by unfold d; linarith)
  have h₂ : d * |s-1| ≤ avg n (fun j => B j ^ 2) * (|e-t*avg n r|+ε) := by
    have hu' : ∀ j, B j * (|e-t*avg n r|+ε) ≤ 1-d := by
      intro j
      calc
        _ ≤ K*(deviation n r t s e + ε) := mul_le_mul
          ((had.high j).trans hk') (add_le_add_left (le_max_right _ _) ε)
            (by positivity) (by linarith)
        _ ≤ 1-d := hr.trans (by unfold d; linarith)
    have h' := response_avg (b := B) hn hd (fun j => by linarith [had.low j,hp.1])
      (fun j => near_center (hw' j)) hu'
    rwa [← hsq,had.mean] at h'
  rw [deviation,mul_max_of_nonneg _ _ (by linarith [hp.1] : 0 ≤ η/2)]
  exact max_le
    (coupled_error hd' (abs_nonneg _) (by linarith [hB.1]) (hB.2.trans hk') he
      had.stable hm h₂ h₁ hp.1)
    (coupled_error hd' (abs_nonneg _) hC.1 (hC.2.trans hk) he
      ((mul_comm _ _).le.trans had.stable) hm h₁ h₂ hp.1)


/-- First hitting of the boundary is impossible, even if the equations
are only known close to the distinguished branch. -/
theorem no_exit {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h0 : f 0 < R) (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = R → False)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : f t < R := by
  by_contra! h
  have sub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl ht.2
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1 (hf.mono sub) (show R ∈
    Set.Icc (f 0) (f t) from ⟨h0.le,h⟩)
  exact hbd u (sub hu) he

/-- The tolerance depends only on the cutoff and desired accuracy.
In particular it precedes the dimension and both arrays. -/
theorem branch_accuracy (hp : η ∈ Set.Ioc (0 : ℝ) (1/2))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      {n : ℝ} {B : κ → ℝ} {r : ι → ℝ} {s e : ℝ → ℝ},
      0 < n → (Fintype.card κ : ℝ) = n → Admissible n η B r →
      ContinuousOn s (Set.Icc 0 1) → ContinuousOn e (Set.Icc 0 1) →
      s 0 = 1 → e 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, TraceEquations n ε B r t (s t) (e t)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |s t-1| < δ ∧ |e t-t*avg n r| < δ := by
  let K := max 1 (1/η^2)
  have hk : 1 ≤ K := le_max_left _ _
  have hk0 : 0 < K := by linarith
  have hη := hp.1
  let R := min δ (η/(8*K))
  have hR : 0 < R := by unfold R; positivity
  let ε := min R (η*R/(4*(1+K)))
  have he : 0 < ε := by unfold ε; positivity
  have hr₁ : K*(R+ε) ≤ η/4 := by
    have hk' := (le_div_iff₀ (by positivity : 0 < 8*K)).mp
      (show R ≤ η/(8*K) from min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_left (show ε ≤ R from min_le_left _ _) hk0.le]
  have hr₂ : (1+K)*ε < η/2*R := by
    have hk' := (le_div_iff₀ (by positivity : 0 < 4*(1+K))).mp
      (show ε ≤ η*R/(4*(1+K)) from min_le_right _ _)
    linarith [mul_pos hη hR]
  refine ⟨ε,he,?_⟩
  intro ι κ _ _ n B r s e hn hc had hs he' hs0 he0 h t ht
  let f := fun u => deviation n r u (s u) (e u)
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    (hs.sub continuousOn_const).abs.sup
      (he'.sub (continuousOn_id.mul continuousOn_const)).abs
  have h0 : f 0 < R := by simpa [f,deviation,hs0,he0] using hR
  have hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = R → False := by
    intro u hu hu'
    have hu'' := (h u hu).local_bound had hn hc hp hu he.le hk (le_max_right _ _)
      (by change K*(f u+ε) ≤ η/4; rwa [hu'])
    change η/2*f u ≤ (1+K)*ε at hu''
    rw [hu'] at hu''
    exact hr₂.not_ge hu''
  exact max_lt_iff.mp ((no_exit hf h0 hbd ht).trans_le (min_le_left _ _))

end RegularCapacity.Spectral
end
