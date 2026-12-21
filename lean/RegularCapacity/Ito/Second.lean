import RegularCapacity.Step.Characteristics
import RegularCapacity.Ito.Taylor

/-!
# A subsequence criterion and the second moment of the limiting stochastic sum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Step
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
variable {F G : ℕ → Ω → ℝ} {f g : Ω → ℝ} {C : ℝ}

theorem inMeasure (hi : ∀ n, MemLp (F n) 2 μ)
    (h : Tendsto (fun n => second μ (F n)) atTop (𝓝 0)) :
    TendstoInMeasure μ F atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h.sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply,sub_zero,MemLp.eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num) (hi n),ENNReal.toReal_ofNat,Real.sqrt_eq_rpow,one_div,
    Real.rpow_two,Real.norm_eq_abs,sq_abs,second]

theorem fatou (hi : ∀ n, MemLp (F n) 2 μ)
    (hb : ∀ n, second μ (F n) ≤ C)
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 (f w))) :
    MemLp f 2 μ ∧ second μ f ≤ C := by
  have ha := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) h
  have he : (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    let A := fun n w => ENNReal.ofReal (F n w ^ 2)
    have hl := lintegral_liminf_le' (μ := μ) (u := atTop) (f := A)
      (fun n => (hi n).integrable_sq.aemeasurable.ennreal_ofReal)
    have hr : (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂μ) =
        ∫⁻ w, liminf (fun n => A n w) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h] with w hw
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw.pow 2)).liminf_eq.symm
    rw [hr]
    refine hl.trans (liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n => ?_)))
    exact (ofReal_integral_eq_lintegral_ofReal (hi n).integrable_sq
      (.of_forall fun _ => sq_nonneg _)).symm.le.trans (ENNReal.ofReal_le_ofReal (hb n))
  have hi' : Integrable (fun w => f w ^ 2) μ := by
    refine ⟨ha.pow 2,?_⟩
    rw [hasFiniteIntegral_def]
    simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact he.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun _ => sq_nonneg _)] at he
  exact ⟨(memLp_two_iff_integrable_sq ha).2 hi',
    (ENNReal.ofReal_le_ofReal_iff ((second_nonneg _).trans (hb 0))).mp he⟩

end RegularCapacity.Ito
end

/-!
# Joint passage to a subsequence for a finite family of coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Step
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
variable {F G : ℕ → Ω → ℝ} {f g : Ω → ℝ} {C : ℝ}

def Subseq (μ : Measure Ω) (F : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∃ u : ℕ → ℕ, StrictMono u ∧
    ∀ᵐ w ∂μ, Tendsto (fun k => F (r (u k)) w) atTop (𝓝 (f w))

theorem Subseq.add (h : Subseq μ F f) (h' : Subseq μ G g) :
    Subseq μ (fun k w => F k w + G k w) (fun w => f w + g w) := by
  intro r hr
  obtain ⟨u,hu,ha⟩ := h r hr
  obtain ⟨v,hv,hb⟩ := h' _ (hr.comp hu)
  refine ⟨u ∘ v,hu.comp hv,?_⟩
  filter_upwards [ha,hb] with w h₁ h₂
  exact (h₁.comp hv.tendsto_atTop).add h₂

theorem Subseq.finite {ι : Type*} {X : ι → ℕ → Ω → ℝ} {x : ι → Ω → ℝ}
    (s : Finset ι) (h : ∀ i, Subseq μ (X i) (x i)) :
    Subseq μ (fun k w => ∑ i ∈ s, X i k w) (fun w => ∑ i ∈ s, x i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact fun r _ => ⟨id,strictMono_id,.of_forall fun _ => by simp⟩
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a).add ih

theorem Subseq.bound (h : Subseq μ F f) (hi : ∀ n, MemLp (F n) 2 μ)
    (hb : ∀ n, second μ (F n) ≤ C) :
    MemLp f 2 μ ∧ second μ f ≤ C := by
  obtain ⟨u,_,hu⟩ := h id strictMono_id
  exact fatou (fun k => hi (u k)) (fun k => hb (u k)) hu

end RegularCapacity.Ito
end

/-!
# From scalar characteristics to Itô's identity along a subsequence
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Ito

open MeasureTheory Filter Topology Set
open Step Columns
open GaussianPath (Mesh)
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℝ → MeasurableSpace Ω} {Z M d q : ℝ → Ω → ℝ} {s t D : ℝ}
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}
variable (T : Test)

def cum (q : ℝ → Ω → ℝ) (t : ℝ) (w : Ω) := primitive (fun v => q v w) t

structure Process (μ : Measure Ω) (m : ℝ → MeasurableSpace Ω)
    (Z M d q : ℝ → Ω → ℝ) : Prop where
  adapted : ∀ {s}, 0 ≤ s → s ≤ 1 → StronglyMeasurable[m s] (Z s)
  path : ∀ w, Curve (fun u => Z u w) (fun u => M u w) (fun u => d u w) (fun u => q u w)
  data : ∃ B, Characteristics μ m M (cum q) B

def testSum (Z M : ℝ → Ω → ℝ) (τ : ℕ → ℝ) (n : ℕ) (w : Ω) :=
  pathSum T (fun u => Z u w) (fun u => M u w) τ n

def defect (Z d q : ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) :=
  residual T (fun u => Z u w) (fun u => d u w) (fun u => q u w) s t

theorem Process.limit (h : Process μ m Z M d q)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, ∀ w, ‖T.dd (Z u w)‖ ≤ D)
    (hm : ∀ k, Mesh (clock k) (count k) (width k)) (hd : Tendsto width atTop (𝓝 0))
    (hs : ∀ k, clock k 0 = s) (ht : ∀ k, clock k (count k) = t) :
    Subseq μ (fun k => testSum T Z M (clock k) (count k)) (defect T Z d q s t) := by
  obtain ⟨B,hB⟩ := h.data
  let x := fun k l w => T.dd (Z (clock k l) w)/2
  have hx (k l) (hl : l < count k) : StronglyMeasurable[m (clock k l)] (x k l) :=
    (T.continuous.comp_stronglyMeasurable
      (h.adapted ((hm k).nonnegative l) ((hm k).intervals l hl).1.le)).div stronglyMeasurable_const
  have he (k l) (hl : l < count k) (w) : ‖x k l w‖ ≤ D/2 := by
    simp only [x,norm_div,Real.norm_eq_abs (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hb _ ⟨(hm k).nonnegative l,
      ((hm k).intervals l hl).1.le⟩ w) (by norm_num)
  have hq := inMeasure (fun k => hB.total_l2 (hm k))
    ((hB.costs_zero hm hd).congr (fun k => (hB.total_second (hm k)).symm))
  have hw := inMeasure (fun k => (hB.weighted_cost (hm k) (hx k) (he k)).1)
    (hB.weighted_zero hm hd hx he)
  intro r hr
  obtain ⟨u,hu,ha⟩ := (hq.comp hr.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv,hc⟩ := (hw.comp (hr.comp hu).tendsto_atTop).exists_seq_tendsto_ae
  let a := r ∘ (u ∘ v)
  refine ⟨u ∘ v,hu.comp hv,?_⟩
  filter_upwards [ha,hc] with w hw₁ hw₂
  refine (h.path w).ito T (fun k => hm (a k))
    (hd.comp (hr.comp (hu.comp hv)).tendsto_atTop) (fun k => hs (a k)) (fun k => ht (a k))
    (b := cum q t w-cum q s w) ?_ ?_
  · have H := (hw₁.comp hv.tendsto_atTop).add_const (cum q t w-cum q s w)
    rw [Pi.zero_apply,zero_add] at H
    refine H.congr fun k => ?_
    change Characteristics.total M (cum q) (clock (a k)) (count (a k)) w + _ = _
    simp only [Characteristics.total,Finset.sum_apply,squareStep,Finset.sum_sub_distrib,variation]
    rw [← Finset.sum_sub_distrib (s := Finset.range (count (a k)))
      (f := fun l => cum q (clock (a k) (l+1)) w),
      Finset.sum_range_sub (fun l => cum q (clock (a k) l) w),ht,hs,sub_add_cancel]
    rfl
  · refine hw₂.congr fun k => ?_
    change Characteristics.weighted M (cum q) (clock (a k)) (count (a k)) (x (a k)) w = _
    simp only [Characteristics.weighted,Finset.sum_apply,Pi.mul_apply,varError,squareStep]
    refine Finset.sum_congr rfl fun l hl => ?_
    unfold cum
    rw [primitive_increment (h.path w).power ((hm (a k)).nonnegative l) ((hm (a k)).order l)
      ((hm (a k)).end_le (Finset.mem_range.mp hl))]
    rfl

end RegularCapacity.Ito
end
