import RegularCapacity.Spectral.RowIntegral

/-!
# Joint drift and row variance inequality on an interval

The matrix and the noise directions can depend on the same observations.
The interval measure only needs to have total mass at most one. For the
zero measure the quotient with zero denominator is zero, as in the
statement of the inequality.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix MeasureTheory
universe u v w
variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable {T : Type w} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
variable {V : T → Matrix κ (ι × κ) ℝ} {n L τ ε ρ : ℝ} {A : Matrix ι κ ℝ}

omit [DecidableEq κ] in
theorem noise_action (U : Matrix ι κ ℝ) (n : ℝ) (x : κ → ℝ) (i : ι) :
    (noiseMatrix (ι := ι) n x *ᵥ (fun p => U p.1 p.2)) i = (U *ᵥ x) i / √n := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,noiseMatrix,Matrix.of_apply,
    ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem integrated_drift_bound (hv : SquareIntegrable μ V) (hn : 0 < n)
    (hc : (Fintype.card κ : ℝ) = n) :
    energy (integratedDrift μ n V) / μ.real Set.univ ≤ (integratedGram μ V).trace := by
  have he := (interval_frame (ι := ι) (κ := κ) μ hn).drift_energy hc (lifted hv)
  rw [drift_eq,mul_div_cancel₀ _ hn.ne',pair_sq] at he
  simpa only [Matrix.trace,diag_apply,gram_diag hv] using he

theorem UniformJoint.interval (h : UniformJoint.{u,v,max u v w} A n L τ ε)
    (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hm : √((Fintype.card ι : ℝ)/n) ≤ L)
    (hv : SquareIntegrable μ V) (hp : μ.real Set.univ ≤ 1)
    (hρ : 0 ≤ ρ) (hsmall : ρ/n ≤ τ) (hw : Bound (integratedGram μ V) (ρ^2))
    (htrace : (integratedGram μ V).trace/n ≤ L) (x : κ → ℝ) (hx : energy x/n ≤ L) :
    let P := μ.real Set.univ
    let W := integratedGram μ V
    let R := integratedRow μ n V A x
    let b := integratedDrift μ n V
    energy b/(n*P) + avg n (fun i => (max 0
        (√(W.trace/n + energy x/n*P) - √(R i)))^2) <
      (avg n (fun j => √(W j j)))^2 + ε := by
  intro P W R b
  have he : baseVariance (P/n) x = energy x/n*P := by
    rw [baseVariance]
    ring
  have h0 : 0 ≤ P := measureReal_nonneg
  have hpath : PathBounds n (P/n) L ρ (intervalFrame μ n) x (lifted hv) := by
    refine ⟨hn,hc,div_nonneg h0 hn.le,hρ,interval_frame μ hn,gram_bound hv hρ hw,?_,?_,hm⟩
    · rwa [← gram_trace hv]
    · rw [he]
      exact (mul_le_of_le_one_right (div_nonneg (energy_nonneg x) hn.le) hp).trans hx
  have ht := h hpath hsmall
  have hd : driftCost n (P/n) (intervalFrame μ n) (lifted hv) = energy b/(n*P) := by
    rw [driftCost,drift_eq,mul_div_cancel₀ _ hn.ne',div_div,mul_comm P n]
  have hr : rowVariance A (intervalFrame μ n) x (lifted hv) = R := by
    funext i
    exact integrated_row_eq hv n A x i
  have hdg : diagEnergy (lifted hv) = fun j => W j j := funext fun j => (gram_diag hv j).symm
  rw [jointGap,excess,hd,he,hr,← gram_trace hv,hdg] at ht
  exact sub_lt_iff_lt_add'.mp (lt_of_le_of_lt (le_max_right _ _) ht)

end RegularCapacity.Spectral
end
