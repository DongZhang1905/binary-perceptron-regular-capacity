import RegularCapacity.Spectral.TraceChange

/-!
# Transfer from nearby good matrices

The reference matrix and the original matrix may differ. So may the
weights. For counting small eigenvalues we keep the operator error in
the weights separate from the Frobenius error in the matrix. For traces
we combine them after normalizing by the dimension.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A A' : Matrix ι κ ℝ} {B B' : κ → ℝ} {r r' : ι → ℝ}
variable {η n M δ R γ ε : ℝ}

def whitenSpectrum (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :
    Spectrum (whiten A n B r) :=
  spectral (by rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,whiten_symm])

structure Reference (A : Matrix ι κ ℝ) (n η M γ ε δ R : ℝ)
    (B : κ → ℝ) (r : ι → ℝ) : Prop where
  nearby : ∃ (B' : κ → ℝ) (r' : ι → ℝ) (A' : Matrix ι κ ℝ),
    Admissible n η B' r' ∧ Near B B' δ ∧ Near r r' δ ∧
    Bound A' M ∧ frobSq (A-A') ≤ R ∧ Gap (whiten A' n B' r') γ ∧
    ∃ s' : Spectrum (whiten A' n B' r'), TraceEstimates A' n (γ/2) ε 0 B' r' s'

theorem Reference.count (h : Reference A n η M γ ε δ R B r)
    (hp : 0 < η) (hg : 0 < γ) (hn : 0 < n) (hd : 0 ≤ δ)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (had : Admissible n η B r) (ha : Bound A M)
    (hmesh : √(weightModulus η M)*δ ≤ γ/4)
    (s : Spectrum (whiten A n B r)) :
    (s.smallCount (γ/2) : ℝ)*(γ/4)^2 ≤ matrixModulus η M * R := by
  obtain ⟨B',r',A',h',hb,hr,ha',hR,hgap,_⟩ := h.nearby
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have hd' := whiten_weights had h' hp hn hd hm hb hr ha
  have he := whiten_matrix h' hp ha ha' hm' hR
  apply s.count_of_perturbation hg hgap hd' _ he
  rwa [Real.sqrt_mul (weightModulus_nonneg η hm'),Real.sqrt_sq hd]

def traceModulus (η γ M : ℝ) :=
  max (1*clippedModulus η (γ/2) M) (M*clippedRowModulus η (γ/2) M)

theorem traceModulus_nonneg (η γ : ℝ) (hm : 0 ≤ M) : 0 ≤ traceModulus η γ M :=
  le_trans (mul_nonneg zero_le_one (clippedModulus_nonneg _ _ hm)) (le_max_left _ _)

theorem Reference.traces (h : Reference A n η M γ (ε/3) δ R B r)
    (hp : 0 < η) (hg : 0 < γ) (hn : 0 < n) (hd : 0 ≤ δ) (he : 0 < ε)
    (hcard : (Fintype.card κ : ℝ) = n) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (had : Admissible n η B r) (ha : Bound A M)
    (hmesh : M*δ ≤ ε/3)
    (ht : traceModulus η γ M * ((n*δ^2+R)/n) ≤ (ε/3)^2)
    (s : Spectrum (whiten A n B r)) :
    |(clippedL s (γ/2)).trace/n - 1| ≤ ε ∧
      |(clippedRow s (γ/2)).trace/n-avg n r| ≤ ε := by
  obtain ⟨B',r',A',h',hb,hr,ha',hR,hgap,s',hs'⟩ := h.nearby
  have hx : 0 ≤ R := (frobSq_nonneg _).trans hR
  have hpos : 0 ≤ (n*δ^2+R)/n := by positivity
  have hc := hgap.mono (half_le_self hg.le)
  have hl := clipped_diff had h' hp (half_pos hg) hn hd hcard hm hb hr ha ha' hR hc s s'
  have hw := clippedRow_diff had h' hp (half_pos hg) hn hd hcard hm hb hr ha ha' hR hc s s'
  have h₁ := hl.small_trace hn (by rw [hcard,one_mul] : (Fintype.card κ : ℝ) ≤ 1*n)
    (by positivity : 0 ≤ ε/3) ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpos).trans ht)
  have h₂ := hw.small_trace hn ((div_le_iff₀ hn).mp hm)
    (by positivity : 0 ≤ ε/3) ((mul_le_mul_of_nonneg_right (le_max_right _ _) hpos).trans ht)
  refine ⟨?_,?_⟩
  · rw [← sub_add_sub_cancel _ ((clippedL s' (γ/2)).trace/n) 1]
    exact (abs_add_le _ _).trans ((add_le_add h₁ hs'.columns).trans (by linarith))
  · have h₃ : |(clippedRow s' (γ/2)).trace/n-avg n r'| ≤ ε/3 := hs'.rows
    have h₄ := (hr.average hn hd hm).trans hmesh
    have h₅ := abs_le.mp h₂
    have h₆ := abs_le.mp h₃
    have h₇ := abs_le.mp h₄
    exact abs_le.mpr ⟨by linarith,by linarith⟩


open Filter Topology

/-- Pick the covering radius in the weight coordinates before specifying
the allowed squared distance R in the matrix coordinates. -/
theorem transfer_mesh (η M : ℝ) (hg : 0 < γ) (he : 0 < ε) :
    ∃ δ > 0, √(weightModulus η M)*δ ≤ γ/4 ∧ M*δ ≤ ε/3 ∧
      ∀ R : ℝ, ∀ᶠ n : ℝ in atTop,
        traceModulus η γ M * ((n*δ^2+R)/n) ≤ (ε/3)^2 := by
  let W := √(weightModulus η M)
  let V := traceModulus η γ M
  have h₁ : Tendsto (fun x : ℝ => W*x) (𝓝[>] 0) (𝓝 0) := by
    have hu : ContinuousAt (fun x : ℝ => W*x) 0 := by fun_prop
    simpa using (hu.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
  have h₂ : Tendsto (fun x : ℝ => M*x) (𝓝[>] 0) (𝓝 0) := by
    have hu : ContinuousAt (fun x : ℝ => M*x) 0 := by fun_prop
    simpa using (hu.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
  have h₃ : Tendsto (fun x : ℝ => V*x^2) (𝓝[>] 0) (𝓝 0) := by
    have hu : ContinuousAt (fun x : ℝ => V*x^2) 0 := by fun_prop
    simpa using (hu.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨δ,hd,hw,hm,hv⟩ := (pos.and
    ((h₁.eventually_lt_const (by positivity : 0 < γ/4)).and
    ((h₂.eventually_lt_const (by positivity : 0 < ε/3)).and
     (h₃.eventually_lt_const (by positivity : 0 < (ε/3)^2))))).exists
  refine ⟨δ,hd,hw.le,hm.le,?_⟩
  intro R
  have hl : Tendsto (fun n : ℝ => V*(δ^2 + R/n)) atTop (𝓝 (V*δ^2)) := by
    simpa using ((tendsto_const_nhds (x := δ^2)).add
      ((tendsto_id (α := ℝ) (x := atTop)).const_div_atTop R)).const_mul V
  filter_upwards [eventually_gt_atTop (0 : ℝ),hl.eventually_lt_const hv] with n hn h
  rw [add_div,mul_div_cancel_left₀ _ hn.ne']
  exact h.le

theorem eigenvalue_budget (η M R : ℝ) (hg : 0 < γ) :
    ∃ k : ℕ, ∀ l : ℕ, (l:ℝ)*(γ/4)^2 ≤ matrixModulus η M * R → l ≤ k := by
  obtain ⟨k,hk⟩ := exists_nat_ge (matrixModulus η M * R / (γ/4)^2)
  refine ⟨k,fun l hl => ?_⟩
  exact_mod_cast ((le_div_iff₀ (by positivity)).mpr hl).trans hk

end RegularCapacity.Spectral
end
