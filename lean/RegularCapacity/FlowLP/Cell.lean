import RegularCapacity.FlowLP.Atoms
import RegularCapacity.Sampling.Tape

/-!
# Sampling a feasible table by independent Gaussian pairs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {D : ℝ → κ} {p q v : ι → ℝ} {w : Table ι κ} {e : ℝ} {F : ι × (ℝ × ℝ) → ι}

structure Cell (D : ℝ → κ) (p q : ι → ℝ) (w : Table ι κ) : Prop where
  nn : ∀ x a y, 0 ≤ w x a y
  source : ∀ x a, ∑ y, w x a y = p x * mass normal D a
  target : ∀ y, ∑ x, ∑ a, w x a y = q y

def Drift (v p : ι → ℝ) (w : Table ι κ) (e : ℝ) : Prop :=
  ∀ x, |∑ a, ∑ y, w x a y * (v y - v x)| ≤ e * p x

def next (D : ℝ → κ) (F : ι × (ℝ × ℝ) → ι) (x : ι) (z : ℝ × ℝ) := (D z.1,F (x,z))

structure KernelLaw (D : ℝ → κ) (p : ι → ℝ) (w : Table ι κ)
    (F : ι × (ℝ × ℝ) → ι) : Prop where
  meas : Measurable F
  value : ∀ x a y, p x * mass pairLaw (next D F x) (a,y) = w x a y

omit [MeasurableSingletonClass ι] in
theorem Cell.kernel [Nonempty ι] [StandardBorelSpace ι] (h : Cell D p q w) (hd : Measurable D) :
    ∃ F, KernelLaw D p w F := by
  choose f hf he using fun x a => split _ (h.nn x a) (h.source x a)
  let T (u : (ι × κ) × ℝ) := f u.1.1 u.1.2 u.2
  have ht : Measurable T := measurable_from_prod_countable_right fun u => hf u.1 u.2
  let F (u : ι × (ℝ × ℝ)) := f u.1 (D u.2.1) u.2.2
  refine ⟨F,ht.comp ((measurable_fst.prodMk (hd.comp measurable_snd.fst)).prodMk
    measurable_snd.snd),fun x a y => ?_⟩
  have hset : {z | next D F x z = (a,y)} = {r | D r = a} ×ˢ {s | f x a s = y} := by
    ext ⟨r,s⟩
    by_cases hr : D r = a <;> simp [next,F,hr]
  rw [mass,hset,measureReal_prod_prod,← mul_assoc]
  exact he x a y

omit [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] [Fintype κ] [Fintype ι] in
theorem KernelLaw.meas_next (h : KernelLaw D p w F) (hd : Measurable D) (x : ι) :
    Measurable (next D F x) :=
  (hd.comp measurable_fst).prodMk (h.meas.comp (measurable_const.prodMk measurable_id))

theorem KernelLaw.expected (h : KernelLaw D p w F) (hd : Measurable D) (v : ι → ℝ) (x : ι) :
    p x * ((∫ z, v (F (x,z)) ∂pairLaw) - v x) =
      ∑ a, ∑ y, w x a y * (v y - v x) := by
  classical
  have hv : Integrable (fun z => v (F (x,z))) pairLaw :=
    int_finite (h.meas.comp (measurable_const.prodMk measurable_id)) v
  have hi := expectation (μ := pairLaw) (h.meas_next hd x) (fun u => v u.2 - v x)
  change (∫ z, v (F (x,z)) - v x ∂pairLaw) = _ at hi
  rw [integral_sub hv (integrable_const _),integral_const,probReal_univ,one_smul] at hi
  rw [hi,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,← mul_assoc,h.value]

theorem KernelLaw.bound (h : KernelLaw D p w F) (hd : Measurable D)
    (hr : Drift v p w e) {x : ι} (hx : 0 < p x) :
    |(∫ z, v (F (x,z)) ∂pairLaw) - v x| ≤ e := by
  have hh := hr x
  rw [← h.expected hd,abs_mul,abs_of_pos hx,mul_comm e] at hh
  exact (mul_le_mul_iff_right₀ hx).mp hh

end RegularCapacity.FlowLP
end

/-!
# Transition law and conditional mean given the entire tape history
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {D : ℝ → κ} {p q v : ι → ℝ} {w : Table ι κ} {e : ℝ} {F : ι × (ℝ × ℝ) → ι}
variable {n i j : ℕ} {l : Fin n} {X : Input n → ι}

def knows (i : ℕ) (X : Input n → ι) := Measurable X ∧ X ∘ tape n i = X

def step (F : ι × (ℝ × ℝ) → ι) (l : Fin n) (X : Input n → ι) (s : Input n) :=
  F (X s,tag l s)

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem knows.mono (h : knows i X) (hi : i ≤ j) : knows j X := by
  have he : tape n i ∘ tape n j = tape n i := by
    ext s l <;> by_cases hl : l.val < i
    all_goals first
      | simp only [Function.comp_apply,tape,hl,ite_true,hl.trans_le hi]
      | simp only [Function.comp_apply,tape,hl,ite_false]
  exact ⟨h.1,calc
    _ = (X ∘ tape n i) ∘ tape n j := by rw [h.2]
    _ = X := by rw [Function.comp_assoc,he,h.2]⟩

theorem knows.value (h : knows i X) (v : ι → ℝ) : Before i (v ∘ X) :=
  ⟨(measurable_of_countable v).comp h.1,by rw [Function.comp_assoc,h.2]⟩

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem knows.update (h : knows l.val X) (hf : Measurable F) :
    knows (l.val+1) (step F l X) := by
  refine ⟨hf.comp (h.1.prodMk (tag_law l).measurable),?_⟩
  have he := (h.mono (Nat.le_succ l.val)).2
  funext s
  have hs := congrFun he s
  rw [Function.comp_apply] at hs
  simp only [Function.comp_apply,step,hs]
  simp [tag,tape]

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem knows.fresh (h : knows l.val X) : IndepFun X (tag l) (iid n) := by
  have he := (Sampling.fresh l).comp h.1 measurable_id
  rw [h.2] at he
  exact he

omit [Fintype ι] [Fintype κ] in
theorem KernelLaw.realized (h : KernelLaw D p w F) (hd : Measurable D)
    (hx : knows l.val X) (hp : mass (iid n) X = p) :
    joint (iid n) X (D ∘ shock l) (step F l X) = w := by
  classical
  funext x a y
  let V := next D F x
  have hm := h.meas_next hd x
  have ht := tag_law l
  have he : {s | (X s,D (shock l s),step F l X s) = (x,a,y)} =
      {s | (X s,V (tag l s)) = (x,a,y)} := by
    ext s
    by_cases hs : X s = x <;> simp [V,next,step,hs,shock,tag]
  change (iid n).real {s | (X s,D (shock l s),step F l X s) = (x,a,y)} = _
  rw [he]
  have hi : IndepFun X (V ∘ tag l) (iid n) := hx.fresh.comp measurable_id hm
  have hl := independent hx.1 (hm.comp ht.measurable) hi x (a,y)
  rw [hp,show mass (iid n) (V ∘ tag l) (a,y) = mass pairLaw V (a,y)
    from ht.measureReal_preimage ((hm (measurableSet_singleton _)).nullMeasurableSet)] at hl
  exact hl.trans (h.value x a y)

theorem KernelLaw.past (h : KernelLaw D p w F) (hd : Measurable D)
    (hx : knows l.val X) (hp : mass (iid n) X = p) (hr : Drift v p w e) :
    ∀ᵐ s ∂iid n,
    |(iid n)[v ∘ step F l X | Bridge.sees (tape n l.val)] s - v (X s)| ≤ e := by
  classical
  let u (z : Input n × (ℝ × ℝ)) := v (F (X z.1,z.2))
  have hu : Measurable u := (measurable_of_countable v).comp
    (h.meas.comp ((hx.1.comp measurable_fst).prodMk measurable_snd))
  have he : (fun s => u (tape n l.val s,tag l s)) = v ∘ step F l X := by
    funext s
    exact congrArg (fun x => v (F (x,tag l s))) (congrFun hx.2 s)
  have hi := int_finite (μ := iid n) (hx.update h.meas).1 v
  have hc := Bridge.product_conditional (tape_meas n l.val) (tag_law l).measurable
    (Sampling.fresh l) hu (by rw [he];exact hi)
  rw [he,(tag_law l).map_eq] at hc
  filter_upwards [hc,ae_positive (μ := iid n) X] with s hs hpos
  rw [hs]
  change |(∫ z, v (F (X (tape n l.val s),z)) ∂pairLaw) - v (X s)| ≤ e
  rw [show X (tape n l.val s) = X s from congrFun hx.2 s]
  exact h.bound hd hr (hp ▸ hpos)

end RegularCapacity.FlowLP
end

/-!
# Recovering the linear drift inequalities by rounding conditional means
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open scoped Real
variable {Ω ι κ : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
  {X Y : Ω → ι} {B : Ω → κ}

theorem joint_cell {G : Ω → ℝ} {D : ℝ → κ} (hd : Measurable D) (hx : Measurable X)
    (hy : Measurable Y) (hg : MeasurePreserving G μ normal) (hi : IndepFun X G μ) :
    Cell D (mass μ X) (mass μ Y) (joint μ X (D ∘ G) Y) where
  nn := joint_nonneg _ _ _ _
  source := by
    intro x a
    rw [left hx (hd.comp hg.measurable) hy (hi.comp measurable_id hd),change hg hd]
  target := right hx (hd.comp hg.measurable) hy

theorem drift_sum (hx : Measurable X) (hb : Measurable B) (hy : Measurable Y)
    (v : ι → ℝ) (x : ι) :
    (∑ a, ∑ y, joint μ X B Y x a y * (v y - v x)) =
      ∫ ω in {ω | X ω = x}, v (Y ω) - v (X ω) ∂μ := by
  have h := mean (μ := μ) hx hb hy (fun i _ j => if i = x then v j - v i else 0)
  rw [← integral_indicator (show MeasurableSet {ω | X ω = x} from hx (measurableSet_singleton x))]
  unfold pay at h
  rw [Finset.sum_eq_single x] at h
  · simpa only [Set.indicator,mem_ofPred_eq,ite_true] using h.symm
  · intro i _ hi
    simp [hi]
  simp

theorem rounded (hx : Measurable X) (hb : Measurable B) (hy : Measurable Y)
    {S T : Ω → ℝ} {v : ι → ℝ} {δ : ℝ} (hs : Integrable S μ) (ht : Integrable T μ)
    (hl : ∀ᵐ ω ∂μ, |v (X ω) - S ω| ≤ δ) (hr : ∀ᵐ ω ∂μ, |v (Y ω) - T ω| ≤ δ)
    (h : ∀ x, (∫ ω in {ω | X ω = x}, T ω ∂μ) = ∫ ω in {ω | X ω = x}, S ω ∂μ) :
    Drift v (mass μ X) (joint μ X B Y) (2*δ) := by
  intro x
  let A := {ω | X ω = x}
  have he : (∫ ω in A, T ω - S ω ∂μ) = 0 := by
    rw [integral_sub ht.integrableOn hs.integrableOn,h x,sub_self]
  rw [drift_sum hx hb hy,← sub_zero (∫ ω in A, v (Y ω) - v (X ω) ∂μ),← he,
    ← integral_sub (f := fun ω => v (Y ω) - v (X ω)) (g := fun ω => T ω - S ω)
      ((int_finite hy v).sub (int_finite hx v)).integrableOn (ht.sub hs).integrableOn]
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
  filter_upwards [ae_restrict_of_ae hl,ae_restrict_of_ae hr] with ω hω hω'
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hω).2,(abs_le.mp hω').1],
    by linarith only [(abs_le.mp hω).1,(abs_le.mp hω').2]⟩

end RegularCapacity.FlowLP
end
