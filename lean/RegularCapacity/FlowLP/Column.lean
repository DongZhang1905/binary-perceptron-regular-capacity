import RegularCapacity.FlowLP.Values
import RegularCapacity.FlowLP.Forecast

/-!
# Column program with a centered terminal law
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
variable {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ} {S : ℕ → Input n → ι}
  {x₀ : ι} {r : ℕ}
open Connector Mesh Columns
variable [DecidableEq ι] [DecidableEq κ]
  {δ θ : ℝ} {a : κ → ℝ} {t : ℕ → ℝ}

def variance (v p : ι → ℝ) := ∑ x, p x * (v x)^2

def payoff (v : ι → ℝ) (a : κ → ℝ) (w : Table ι κ) :=
  pay w (fun _ b y => a b * v y)

def clipped (v : ι → ℝ) (a : κ → ℝ) (W : Fin n → Table ι κ) :=
  fun l => max (payoff v a (W l)) 0

structure Column (D : ℝ → κ) (v : ι → ℝ) (x₀ : ι) (δ : ℝ) (t : ℕ → ℝ)
    (P : ℕ → ι → ℝ) (W : Fin n → Table ι κ) : Prop where
  feasible : Feasible D v x₀ (2*δ) 0 P W
  centered : ∑ x, P n x * v x = 0
  signs : ∀ x, 0 < P n x → |v x| = 1
  early : ∀ i ≤ n, t i - 3*δ ≤ variance v (P i)

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq ι] [DecidableEq κ] in
theorem Realizes.bound (h : Realizes D v x₀ e r P W S) (hv : ∀ x, |v x| ≤ 1)
    (hi : i ≤ n) : Bounded (iid n) (v ∘ S i) :=
  ⟨((h.before _ hi).value v).1,ae_of_all _ fun _ => hv _⟩

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq ι] [DecidableEq κ] in
theorem Realizes.projected (h : Realizes D v x₀ e r P W S) (hv : ∀ x, |v x| ≤ 1)
    (i : ℕ) : Bounded (iid n) (forecast (v ∘ S n) i) := by
  have ht := h.bound hv le_rfl
  refine ⟨forecast_meas _ _,?_⟩
  have hr := forecast_support ht.int i (ht.bound.mono fun _ hb => abs_le.mp hb)
  exact hr.mono fun _ hu => abs_le.mpr hu

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ] in
theorem Realizes.energy (h : Realizes D v x₀ e 0 P W S) (hv : ∀ x, |v x| ≤ 1)
    (he : 0 ≤ e) (hi : i ≤ n) :
    |FlowLP.energy (v ∘ S n) i - variance v (P i)| ≤ 2*(n*e) := by
  have hu := moved (h.projected hv i) (h.bound hv hi) (h.err_uniform he hi (Nat.zero_le _))
  unfold variance
  rw [← h.test hi (fun x => v x ^ 2)]
  exact hu

theorem Realizes.compare (h : Realizes D v x₀ e 0 P W S) (hv : ∀ x, |v x| ≤ 1)
    (hd : Quant D a δ) (he : 0 ≤ e) (l : Fin n) :
    |score (v ∘ S n) l - clipped v a W l| ≤ n*e+δ := by
  have hh := correlation hd (shock_law l) (h.projected hv (l.val+1)) (h.bound hv l.isLt)
    (mul_nonneg (Nat.cast_nonneg _) he) (h.err_uniform he l.isLt (Nat.zero_le _))
  unfold score clipped payoff
  rw [← h.payout hd.meas l (fun _ b y => a b * v y)]
  exact max_move hh

end RegularCapacity.FlowLP
end

/-!
# Reverse bound for the column program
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
variable {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ} {S : ℕ → Input n → ι}
  {x₀ : ι} {r : ℕ}
open Connector Mesh Columns
variable [DecidableEq ι] [DecidableEq κ]
  {δ θ : ℝ} {a : κ → ℝ} {t : ℕ → ℝ}

omit [MeasurableSingletonClass ι] in
theorem Column.reverse [StandardBorelSpace ι] (h : Column D v x₀ δ t P W) (ht : Times n t)
    (hd : Quant D a δ) (hv : ∀ x, |v x| ≤ 1) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hgap : ∀ i < n, (4*n+3)*δ ≤ θ*(1-t i)) :
    ∃ g ∈ body n t, ∀ i, |clipped v a W i - g i| ≤ (2*n+1)*δ + θ := by
  obtain ⟨S,hs⟩ := h.feasible.simulate hd.meas
  have he : 0 ≤ 2*δ := mul_nonneg (by norm_num) hd.pos.le
  let T := v ∘ S n
  have hm : (∫ s, T s ∂iid n) = 0 := (hs.test le_rfl v).trans h.centered
  have hu : ∀ᵐ s ∂iid n, |T s| = 1 := hs.terminal (p := fun x => |v x| = 1) h.signs
  obtain ⟨A,hA⟩ := forecast_chain ht.positive ((hs.before _ le_rfl).value v)
    (hs.bound hv le_rfl).int hm hu
  have hl (i : ℕ) (hi : i ≤ n) : t i - (4*n+3)*δ ≤ energy T i := by
    have hh := (abs_le.mp (hs.energy hv he hi)).1
    unfold T
    linarith only [hh,h.early i hi]
  obtain ⟨g,hg,hg'⟩ := restore_close ht hA hθ hl hgap
  refine ⟨g,hg,fun i => (abs_sub_le _ (score T i) _).trans ?_⟩
  rw [abs_sub_comm (clipped v a W i)]
  apply add_le_add _ (hg' i)
  exact (hs.compare hv hd he i).trans_eq (by ring)

end RegularCapacity.FlowLP
end

/-!
# Rounding a martingale step without conditioning on null events
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Connector Mesh
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y G B : Ω → ℝ} {δ ε : ℝ} {ι κ : Type}
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
  {D : ℝ → κ} {a : κ → ℝ} {v : ι → ℝ} {M N : Law}
variable {R : ℝ → ι} {x₀ : ι} {n : ℕ} {t : ℕ → ℝ}

structure Net (v : ι → ℝ) (x₀ : ι) (R : ℝ → ι) (δ : ℝ) (I : Set ℝ) : Prop where
  meas : Measurable R
  zero : R 0 = x₀
  origin : v x₀ = 0
  range : ∀ i, v i ∈ I
  near : ∀ x ∈ I, |v (R x)-x| ≤ δ

structure Signed (v : ι → ℝ) (x₀ : ι) (R : ℝ → ι) (δ : ℝ) : Prop extends
    Net v x₀ R δ (Icc (-1:ℝ) 1) where
  terminal : ∀ x, x = 1 ∨ x = -1 → v (R x) = x

omit [IsProbabilityMeasure μ] [Fintype ι] [MeasurableSingletonClass ι] [DecidableEq ι] in
theorem Signed.close (h : Signed v x₀ R δ) (hx : Bounded μ X) :
    ∀ᵐ ω ∂μ, |v (R (X ω))-X ω| ≤ δ :=
  hx.bound.mono fun _ he => h.near _ (abs_le.mp he)

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
theorem Signed.bounded (h : Signed v x₀ R δ) (hx : Bounded μ X) :
    Bounded μ (fun ω => v (R (X ω))) :=
  ⟨(measurable_of_countable v).comp (h.meas.comp hx.measurable),
    ae_of_all _ fun _ => abs_le.mpr (h.range _)⟩

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem Signed.source (h : Signed v x₀ R δ) (hm : M.moment = 0) (x : ι) :
    mass M.μ R x = if x₀ = x then 1 else 0 := by
  rw [mass,Start.dirac hm,measureReal_def,Measure.dirac_apply]
  by_cases he : x₀ = x <;> simp [Set.indicator,h.zero,he]

omit [Fintype ι] [MeasurableSingletonClass ι] [DecidableEq ι] in
theorem Signed.last (h : Signed v x₀ R δ) (hm : M.moment = 1) :
    v ∘ R =ᵐ[M.μ] id :=
  (M.sign_iff.mp (by simp [Law.remaining,hm])).mono h.terminal

omit [Fintype ι] [MeasurableSingletonClass ι] [DecidableEq ι] in
theorem Signed.sign (h : Signed v x₀ R δ) (hm : M.moment = 1) {x : ι}
    (hx : 0 < mass M.μ R x) : |v x| = 1 := by
  by_contra hne
  have he : M.μ {r | R r = x} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h.last hm,M.sign_iff.mp (by simp [Law.remaining,hm])] with r hr hs
    intro hx'
    change R r = x at hx'
    change v (R r) = r at hr
    apply hne
    rw [← hx',hr]
    rcases hs with rfl|rfl <;> norm_num
  simp [mass,measureReal_def,he] at hx

theorem Signed.variance (h : Signed v x₀ R δ) (M : Law) :
    M.moment - 2*δ ≤ FlowLP.variance v (mass M.μ R) := by
  have hx : Bounded M.μ id := bounded_law (MeasurePreserving.id M.μ)
  have he := (abs_le.mp (moved (h.bounded hx) hx (h.close hx))).1
  unfold FlowLP.variance
  rw [← expectation h.meas (fun x => (v x)^2)]
  unfold Law.moment Law.eval
  simp only [id_eq] at he
  linarith only [he]

end RegularCapacity.FlowLP
end

/-!
# Sampling the optimal chain for the lower estimate on the column objective
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Connector Mesh
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y G B : Ω → ℝ} {δ ε : ℝ} {ι κ : Type}
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
  {D : ℝ → κ} {a : κ → ℝ} {v : ι → ℝ} {M N : Law}
variable {R : ℝ → ι} {x₀ : ι} {n : ℕ} {t : ℕ → ℝ}

theorem transport_indep (h : Joint μ X G Y M N) : IndepFun X G μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map h.left.measurable.aemeasurable
    h.noise.measurable.aemeasurable,h.left.map_eq,h.noise.map_eq]
  exact h.input.map_eq

theorem sampled (hd : Quant D a δ) (hv : Signed v x₀ R δ) {c : ℝ} (h : Edge M N c) :
    ∃ w, Cell D (mass M.μ R) (mass N.μ R) w ∧ Drift v (mass M.μ R) w (2*δ) ∧
      c ≤ payoff v a w + 2*δ := by
  obtain ⟨ρ,hρ,hp⟩ := h.2
  have hi := plan_joint hp
  let G : Static.Triple → ℝ := fun z => z.1.2
  let X := R ∘ Static.start
  let Y : Static.Triple → ι := R ∘ Prod.snd
  have hx : Measurable X := hv.meas.comp hi.left.measurable
  have hy : Measurable Y := hv.meas.comp hi.output.measurable
  have hb : Measurable (D ∘ G) := hd.meas.comp hi.noise.measurable
  let w := joint ρ X (D ∘ G) Y
  have hl : mass ρ X = mass M.μ R := funext (change hi.left hv.meas)
  have hr : mass ρ Y = mass N.μ R := funext (change hi.output hv.meas)
  refine ⟨w,?_,?_,?_⟩
  · rw [← hl,← hr]
    exact joint_cell hd.meas hx hy hi.noise ((transport_indep hi).comp hv.meas measurable_id)
  · rw [← hl]
    exact rounded hx hb hy hi.first.int hi.last.int (hv.close hi.first) (hv.close hi.last)
      fun x => (set_condition hi.left.measurable hi.last.int hi.condition
        (hv.meas (measurableSet_singleton x))).symm
  have he := correlation hd hi.noise hi.last (hv.bounded hi.last) hd.pos.le
    ((hv.close hi.last).mono fun _ hw => by rw [abs_sub_comm];exact hw)
  have hc : Cov ρ G Prod.snd = c := hp.cov
  have hw : (∫ ω, a (D (G ω))*v (Y ω) ∂ρ) = payoff v a w :=
    mean hx hb hy (fun _ b j => a b*v j)
  have hh : Cov ρ G Prod.snd - (∫ ω, a (D (G ω))*v (Y ω) ∂ρ) ≤ δ+δ :=
    (abs_le.mp he).2
  linarith only [hh,hc,hw]

theorem columns_forward (hd : Quant D a δ) (hv : Signed v x₀ R δ)
    {g : Fin n → ℝ} (hg : g ∈ body n t) :
    ∃ P W, Column D v x₀ δ t P W ∧ ∀ i : Fin n, g i ≤ payoff v a (W i) + 2*δ := by
  obtain ⟨u,A,hA,hu⟩ := hg
  choose W hw hf hc using fun i : Fin n => sampled hd hv (hA.edge i.val i.isLt)
  let P := fun i => mass (A i).μ R
  have hr := (hA.moment n le_rfl).trans hA.finish
  refine ⟨P,W,⟨⟨hv.source ((hA.moment 0 (Nat.zero_le _)).trans hA.start),hw,fun i _ => hf i⟩,
    ?_,fun _ => hv.sign hr,?_⟩,fun i => ?_⟩
  · refine (expectation (μ := (A n).μ) hv.meas v).symm.trans ?_
    exact (integral_congr_ae (hv.last hr)).trans (mean_zero hA le_rfl)
  · intro i hi
    unfold P
    linarith only [hv.variance (A i),hA.moment i hi,hu i hi,hd.pos]
  simpa only [pad_eq _ i.isLt] using hc i

end RegularCapacity.FlowLP
end
