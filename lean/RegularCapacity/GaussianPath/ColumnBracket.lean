import RegularCapacity.GaussianPath.Field

/-!
# Isometry for a column increment and its integrated row of the Jacobian
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)

theorem output_field : Field e (U e j) := by
  refine ⟨fun hs hu q => slope_adapted e ⟨hs,hu.le⟩ j q,
    fun _ hu q => (U_top e j q hu).mono_exponent le_top,U_joint e j,?_⟩
  intro q
  refine ⟨e.L^2,?_⟩
  intro u _ hu
  refine le_trans ?_ (power_le e j hu)
  exact Finset.single_le_sum (f := fun i => second (law e) (U e j u i))
    (fun _ _ => second_nonneg _) (Finset.mem_univ q)

theorem output_integral (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    Integral e (U e j) s t (X e j t - X e j s) := by
  have hm (n) : Mesh (subgrid s t n) (n+1) (accuracy n) := by
    simpa only [Real.sq_sqrt (accuracy_pos n).le] using subgrid_mesh hs ht hr hu n
  have hv := accuracy_zero.mul_const (e.L^2)
  rw [zero_mul] at hv
  refine ⟨output_field e j,hs,ht,hr,hu,(X_l2 e j t).sub (X_l2 e j s),?_,?_⟩
  · exact squeeze_zero (fun _ => integralError_nonneg e j _ _)
      (fun n => integrand_error e j (hm n)) hv
  · refine squeeze_zero (fun _ => second_nonneg _) ?_ hv
    intro n
    have ha := sum_error e j (hm n)
    rw [show subgrid s t n 0 = s by simp [subgrid,grid],
      show subgrid s t n (n+1) = t by simp [subgrid,grid_end]] at ha
    exact ha

theorem column_conditional (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[fun w => (X e j t w - X e j s w)^2 | info e s] =ᵐ[law e]
      (law e)[fun w => ∫ u in Ioo s t, energy (V e w u j) | info e s] :=
  (output_integral e j hs ht hr hu).conditional

end RegularCapacity.GaussianPath
end

/-!
# Conditional isometry for the compensated rows
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

theorem rowKernel_l4 (hs : s < 1) (q : Index e) :
    MemLp (rowKernel e i s q) 4 (law e) := by
  rw [row_kernel,contract]
  refine (memLp_finsetSum' _ (fun j _ => ?_)).const_smul _
  unfold prodKernel
  refine ((raw_l4 e (i,j) s).mul (U_top e j q hs)).add ?_
  split
  · exact (X_top e j s).mono_exponent le_top
  · exact MemLp.zero

theorem row_field : Field e (rowKernel e i) := by
  refine ⟨fun hs hu q => rowKernel_known e i q hs hu,fun _ hu q => rowKernel_l4 e i hu q,
    rowKernel_joint e i,?_⟩
  intro q
  let c := ∑ _ : Fin e.cols, (kernelConstant e + 2*e.L^2)
  refine ⟨2*(c + second (law e) (rowKernel e i 0 q)),?_⟩
  intro u hs hu
  have hi : rowGap e i q 0 u ≤ c := by
    refine (row_gap e i q zero_lt_one hu).trans (Finset.sum_le_sum ?_)
    intro j _
    have h := kernel_cost e j (i,j) q le_rfl hs hu zero_le_one (by linarith) le_rfl
    linarith only [h,slopeEnergy_le e j u,slopeEnergy_nonneg e j 0]
  have hv := rowKernel_l2 e i q zero_lt_one
  have he := second_add ((rowKernel_l2 e i q hu).sub hv) hv
  rw [sub_add_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by norm_num))

theorem row_cost_eq (h : Mesh τ n r) :
    meshCost e (rowKernel e i) τ n = ∑ q, rowError e i q τ n := by
  unfold meshCost gapAt mass rowError
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h₀ := Finset.mem_range.mp hk
  have hi (q) (_ : q ∈ Finset.univ) := (row_field e i).gap_int (h.nonnegative k)
    (h.intervals k h₀).1 (h.end_le h₀) q
  exact integral_finsetSum _ hi

theorem row_integral (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    Integral e (rowKernel e i) s t (rowMartingale e i s t) := by
  have h := row_formula_uniform e i hs ht hr hu
  refine ⟨row_field e i,hs,ht,hr,hu,row_l2 e i s hr,?_,h.2.2.2⟩
  exact h.2.2.1.congr (fun k => (row_cost_eq e i (subgrid_mesh hs ht hr hu k)).symm)

theorem row_conditional (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[fun w => (rowMartingale e i s t w)^2 | info e s] =ᵐ[law e]
      (law e)[fun w => ∫ u in Ioo s t,
        energy ((Y e u w * V e w u + noiseMatrix (ι := Fin e.rows) e.n (output e u w)) i)
        | info e s] :=
  (row_integral e i hs ht hr hu).conditional

end RegularCapacity.GaussianPath
end

/-!
# Closure of stochastic integrands under addition
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {e : Experiment.{u}} {s t : ℝ}
open Step
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {Z : Sample e → ℝ}

theorem Field.add (h : Field e K) (g : Field e H) : Field e (K + H) := by
  refine ⟨fun hs hu q => (h.known hs hu q).add (g.known hs hu q),
    fun hs hu q => (h.four hs hu q).add (g.four hs hu q),fun q => (h.joint q).add (g.joint q),?_⟩
  intro q
  obtain ⟨a,ha⟩ := h.bounded q
  obtain ⟨b,hb⟩ := g.bounded q
  refine ⟨2*(a+b),?_⟩
  intro u hs hu
  exact (second_add (h.two hs hu q) (g.two hs hu q)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (ha hs hu) (hb hs hu)) (by norm_num))

theorem elementary_add (τ : ℕ → ℝ) (n : ℕ) :
    elementary e (K+H) τ n = elementary e K τ n + elementary e H τ n := by
  simp only [elementary,pulse,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem gapAt_add (h : Field e K) (g : Field e H) (hs : 0 ≤ s) (hu : s < 1)
    (ht : 0 ≤ t) (hr : t < 1) :
    gapAt e (K+H) s t ≤ 2*(gapAt e K s t + gapAt e H s t) := by
  unfold gapAt mass
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [show K t q + H t q - (K s q + H s q) =
    (K t q - K s q) + (H t q - H s q) by ring]
  exact second_add ((h.two ht hr q).sub (h.two hs hu q)) ((g.two ht hr q).sub (g.two hs hu q))

theorem meshCost_nonneg (e : Experiment.{u}) (K : ℝ → Index e → Sample e → ℝ)
    (τ : ℕ → ℝ) (n : ℕ) : 0 ≤ meshCost e K τ n := Finset.sum_nonneg fun _ _ =>
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => second_nonneg _

theorem meshCost_add (h : Field e K) (g : Field e H) (hm : Mesh τ n δ) :
    meshCost e (K+H) τ n ≤ 2*(meshCost e K τ n + meshCost e H τ n) := by
  unfold meshCost
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hs := hm.nonnegative k
  have hu := (hm.intervals k (Finset.mem_range.mp hk)).1
  have hr := hm.end_le (Finset.mem_range.mp hk)
  have hi := h.gapAt_int hs hu hr
  have hj := g.gapAt_int hs hu hr
  rw [← integral_add hi hj,← integral_const_mul]
  exact setIntegral_mono_on ((h.add g).gapAt_int hs hu hr) ((hi.add hj).const_mul 2)
    measurableSet_Ioo fun _ hv => gapAt_add h g hs hu (hs.trans hv.1.le) (hv.2.trans_le hr)

theorem Integral.add {W : Sample e → ℝ} (h : Integral e K s t Z) (g : Integral e H s t W) :
    Integral e (K+H) s t (Z+W) := by
  have hm := subgrid_mesh h.start h.le h.finish h.pre
  refine ⟨h.field.add g.field,h.start,h.le,h.finish,h.pre,h.two.add g.two,?_,?_⟩
  · have hv := (h.coeff.add g.coeff).const_mul 2
    rw [add_zero,mul_zero] at hv
    exact squeeze_zero (fun _ => meshCost_nonneg _ _ _ _)
      (fun n => meshCost_add h.field g.field (hm n)) hv
  have hv := (h.value.add g.value).const_mul 2
  rw [add_zero,mul_zero] at hv
  apply squeeze_zero (fun _ => second_nonneg _) _ hv
  intro n
  rw [elementary_add,add_sub_add_comm]
  exact second_add (h.two.sub (h.field.finite_sum (hm n))) (g.two.sub (g.field.finite_sum (hm n)))

end RegularCapacity.GaussianPath
end
