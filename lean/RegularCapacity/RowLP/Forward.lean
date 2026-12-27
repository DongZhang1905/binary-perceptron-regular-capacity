import RegularCapacity.RowLP.Noise
import RegularCapacity.ScaleGame.Average

/-!
# Rounding a bounded row on the Gaussian tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowLP

open MeasureTheory Filter Topology Set
open Sampling (Input iid shock shock_law)
open FlowLP Mesh GridGame Projection GridObservation Truncated
open scoped Real
variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {D : ℝ → κ} {a : κ → ℝ} {δ c d K L : ℝ}
  {n i : ℕ} {l : Fin n} {Y U : TapeRows n} {Z : Input n → ℝ}
variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [DecidableEq ι] [DecidableEq κ]
  {v : ι → ℝ} {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ}
  {S : ℕ → Input n → ι} {x₀ : ι} {r : ℕ} {R : ℝ → ι}
  {t : ℕ → ℝ} {C E : Fin n → ℝ}

open Sampling (Before)
open Connector (set_condition)

theorem transition (hd : Quant D a δ) (hv : Net v x₀ R δ (Icc 0 L))
    (hb : Y ∈ Box (iid n) L) (hL : 0 ≤ L) :
    ∃ P W, Feasible D v x₀ (2*δ) 1 P W ∧
      ∀ l : Fin n, joint (iid n) (R ∘ state (⇑Y) l.val) (D ∘ shock l)
        (R ∘ state (⇑Y) (l.val+1)) = W l := by
  let S := fun i => R ∘ state (⇑Y) i
  have hm (i : ℕ) : Measurable (S i) := hv.meas.comp (state_before _ _).1
  have ha (i : ℕ) : ∀ᵐ s ∂iid n, |v (S i s) - state (⇑Y) i s| ≤ δ :=
    (state_mem ((Lp.memLp Y).integrable (by norm_num)) (box_iff.mp hb) hL i).mono
      fun _ he => hv.near _ he
  refine ⟨fun i => mass (iid n) (S i),fun l : Fin n =>
    joint (iid n) (S l.val) (D ∘ shock l) (S (l.val+1)),⟨?_,?_,?_⟩,fun _ => rfl⟩
  · have hz : S 0 = fun _ => x₀ := by ext; simp [S,state,hv.zero]
    rw [hz]
    exact initial x₀ n
  · intro l
    exact joint_cell hd.meas (hm _) (hm _) (shock_law l)
      ((state_before _ _).independent.comp hv.meas measurable_fst)
  intro l hl
  refine rounded (hm _) (hd.meas.comp (shock_law l).measurable) (hm _) (state_int _ _)
    (state_int _ _) (ha _) (ha _) ?_
  intro x
  exact (set_condition (state_before _ _).1 (state_int _ _) (state_cond _ hl)
    (hv.meas (measurableSet_singleton x))).symm

theorem round (hd : Quant D a δ) (hv : Net v x₀ R δ (Icc 0 L))
    (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (hc : Coeff t C δ)
    (hb : Y ∈ Box (iid n) L) (hL : 0 ≤ L) :
    ∃ E ∈ errors D v a x₀ δ C, ∀ l : Fin n,
      |(fullRow hn).sizes (Y - firstLift n (GridObservation.endpoint ht hs)) l -
        √(E l)| ≤ 4*δ := by
  obtain ⟨P,W,hf,hw⟩ := transition hd hv hb hL
  obtain ⟨V,he,hV⟩ := record (S := fun i => R ∘ state (⇑Y) i) hd
    (fun i _ => hv.meas.comp (state_before (⇑Y) i).1) hw C v
  have hh (i : ℕ) (_ : i ≤ n) :
      ∀ᵐ s ∂iid n, |state (⇑Y) i s - v (R (state (⇑Y) i s))| ≤ δ := by
    filter_upwards [state_mem ((Lp.memLp Y).integrable (by norm_num)) (box_iff.mp hb) hL i]
      with s h
    rw [abs_sub_comm]
    exact hv.near _ h
  have hp := state_close hn (Lp.stronglyMeasurable Y).measurable
    (Y := Y) EventuallyEq.rfl hV hd.pos.le hh
  refine ⟨_,⟨P,W,hf,rfl⟩,fun l => (he.compare hd hn ht hs hc hp l).trans_eq ?_⟩
  ring

theorem forward (hd : Quant D a δ) (hv : Net v x₀ R δ (Icc 0 L))
    (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (hc : Coeff t C δ)
    {A : Rows n} (hb : A ∈ Box (product n) L) (hL : 0 ≤ L) :
    ∃ E ∈ errors D v a x₀ δ C, ∀ l : Fin n,
      |(row hn).sizes (A - GridObservation.endpoint ht hs) l - √(E l)| ≤ 4*δ := by
  obtain ⟨E,hE,he⟩ := round hd hv hn ht hs hc (lift_box hb) hL
  refine ⟨E,hE,fun l => ?_⟩
  rw [← lift_size,map_sub]
  exact he l

end RegularCapacity.RowLP
end

/-!
# One bounded row controls all costs in reverse
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowLP

open MeasureTheory Filter Topology Set
open Sampling (Input iid shock shock_law)
open FlowLP Mesh GridGame Projection GridObservation Truncated
open scoped Real
variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {D : ℝ → κ} {a : κ → ℝ} {δ c d K L : ℝ}
  {n i : ℕ} {l : Fin n} {Y U : TapeRows n} {Z : Input n → ℝ}
variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [DecidableEq ι] [DecidableEq κ]
  {v : ι → ℝ} {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ}
  {S : ℕ → Input n → ι} {x₀ : ι} {r : ℕ} {R : ℝ → ι}
  {t : ℕ → ℝ} {C E : Fin n → ℝ}

omit [MeasurableSingletonClass ι] in
theorem reverse [StandardBorelSpace ι] (hd : Quant D a δ) (hv : Net v x₀ R δ (Icc 0 L))
    (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (hc : Coeff t C δ)
    (hδ : δ ≤ 1) (hL : 0 ≤ L) (hE : E ∈ errors D v a x₀ δ C) :
    (∀ i, E i ∈ Icc 0 ((L+3)^2)) ∧ ∃ A ∈ Box (product n) L, ∀ i,
      (row hn).sizes (A - GridObservation.endpoint ht hs) i ≤ √(E i) + (4*n+2)*δ := by
  obtain ⟨P,W,hf,rfl⟩ := hE
  obtain ⟨S,h⟩ := hf.simulate hd.meas
  obtain ⟨V,he,hV⟩ := record hd (fun i hi => (h.before i hi).1) h.cell C v
  have hb (i : ℕ) (hi : i ≤ n) : ∀ᵐ s ∂iid n, V i s ∈ Icc 0 L := by
    filter_upwards [hV i hi] with s hs
    rw [hs];exact hv.range _
  let Y := V n
  have hY : Y ∈ Box (iid n) L := box_iff.mpr (hb _ le_rfl)
  have hK : 0 ≤ (n:ℝ)*(2*δ) := by have := hd.pos; positivity
  have ha (i : ℕ) (hi : i ≤ n) :
      ∀ᵐ s ∂iid n, |state (v ∘ S n) i s - v (S i s)| ≤ (n:ℝ)*(2*δ) := by
    rcases (Nat.zero_le i).eq_or_lt with rfl|hp
    · simp [state,h.start,hv.origin,hK]
    rw [state,ite_eq_right hp.ne']
    exact h.err_uniform (by have := hd.pos; positivity) hi hp
  have hz : Measurable (v ∘ S n) := (measurable_of_countable v).comp (h.before n le_rfl).1
  have hp := state_close hn hz (hV _ le_rfl) hV hK ha
  refine ⟨he.limits hd hc hδ hL hb,forget n Y,forget_box hY,fun l => ?_⟩
  have hr := forget_size hn (Y - firstLift n (GridObservation.endpoint ht hs)) l
  rw [map_sub,forget_lift] at hr
  apply hr.trans
  have hu := (abs_le.mp (he.compare hd hn ht hs hc hp l)).2
  unfold Y
  linarith only [hu]

omit [MeasurableSingletonClass ι] in
theorem controlled [StandardBorelSpace ι] (hd : Quant D a δ) (hv : Net v x₀ R δ (Icc 0 L))
    (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (hc : Coeff t C δ)
    (hδ : δ ≤ 1) (hL : 0 ≤ L) :
    ScaleGame.Controlled (row hn) (GridObservation.endpoint ht hs) L (L+3) δ
      (errors D v a x₀ δ C) where
  bounds := fun _ hE => (reverse hd hv hn ht hs hc hδ hL hE).1
  forward := by
    intro A ha
    obtain ⟨E,hE,he⟩ := forward hd hv hn ht hs hc ha hL
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨E,hE,fun i => by linarith only [(abs_le.mp (he i)).1,
      mul_le_mul_of_nonneg_right hn' hd.pos.le,hd.pos]⟩
  reverse := by
    intro E hE
    obtain ⟨A,ha,he⟩ := (reverse hd hv hn ht hs hc hδ hL hE).2
    exact ⟨A,ha,fun i => by linarith only [he i,hd.pos]⟩

end RegularCapacity.RowLP
end
