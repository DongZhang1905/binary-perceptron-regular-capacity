import RegularCapacity.Projection.Terminal

/-!
# From a row realization to a feasible correction

At one scale, a column budget bounds the weighted total and tail
costs of the projected correction. Across scales only the law of
the observation and the target budgets are fixed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {m : Measure ℝ} [IsFiniteMeasure m]
variable {F : Information Ω} {Z : Lp ℝ 2 μ}
variable {a A : ℝ} {tail : ℝ → ℝ}

omit [IsFiniteMeasure m] [IsFiniteMeasure ν] in
theorem cost_nonneg (C : Clock m) (b v : ℝ → Lp ℝ 2 ν) (x : ℝ) :
    0 ≤ cost C b v x :=
  add_nonneg (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (C.physical x))
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (C.nonneg x))

structure Realization (F : Information Ω) (Z : Lp ℝ 2 μ) (a A : ℝ) (tail : ℝ → ℝ)
    (m : Measure ℝ) (ν : Measure Ξ) [IsFiniteMeasure ν] (Y U : Lp ℝ 2 ν) where
  C : Clock m
  f : Ξ → Ω
  preserves : MeasurePreserving f ν μ
  b : ℝ → Lp ℝ 2 ν
  v : ℝ → Lp ℝ 2 ν
  representation : Representation C (F.past μ) (observation preserves)
    (Y-U) (unit ν) Z b (response C v)
  flat : ∀ᵐ x ∂m, C.P x = 0 → ∀ᵐ ω ∂ν, b x ω = 0
  zero : ∀ᵐ x ∂m, C.p x = 0 → ∀ᵐ ω ∂ν, √(C.Q x) ≤ v x ω
  measurable : AEStronglyMeasurable (cost C b v) m
  w : ℝ → ℝ
  integrable : Integrable w m
  charge : ∀ᵐ x ∂m, a*cost C b v x ≤ w x
  total : (∫ x, w x ∂m) ≤ A
  remaining : ∀ r ∈ Set.Icc (0:ℝ) 1, (∫ x in {x | r < C.t x}, w x ∂m) ≤ tail r

theorem Realization.approximate {Y U : Lp ℝ 2 ν}
    (R : Realization F Z a A tail m ν Y U) (ha : 0 < a) :
    ∃ D, Within (F.past μ) a A tail D ∧
      deficit (Z+D) ≤ deficit Y + ∫ ξ, |U ξ| ∂ν := by
  have hi : Integrable (cost R.C R.b R.v) m := by
    apply (R.integrable.div_const a).mono' R.measurable
    filter_upwards [R.charge] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (cost_nonneg _ _ _ _)]
    exact (le_div_iff₀ ha).mpr ((mul_comm _ _).le.trans hx)
  have had := admissible R.b R.v R.flat R.zero hi
  refine ⟨correction (observation R.preserves) (Y-U) Z,?_,
    (correction_deficit R.preserves (Y-U) Z).trans (shift_deficit Y U)⟩
  exact R.representation.within had ha.le R.integrable
    (by simp only [price_eq]; exact R.charge) R.total R.remaining

theorem feasible_of_realizations {Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {ν : ∀ i, Measure (Ξ i)} [∀ i, IsFiniteMeasure (ν i)]
    {m : ℕ → Measure ℝ} [∀ i, IsFiniteMeasure (m i)]
    {Y U : ∀ i, Lp ℝ 2 (ν i)}
    (ha : 0 < a) (h : ∀ i, Realization F Z a A tail (m i) (ν i) (Y i) (U i))
    (ht : Tendsto (fun i => deficit (Y i) + ∫ ξ, |U i ξ| ∂ν i) atTop (𝓝 0)) :
    Feasible F Z a A tail := by
  apply feasible_of_approx ha
  intro ε he
  obtain ⟨i,hi⟩ := (ht.eventually_le_const he).exists
  obtain ⟨D,hd,hs⟩ := (h i).approximate ha
  exact ⟨D,hd,hs.trans hi⟩

end RegularCapacity.Projection
end
