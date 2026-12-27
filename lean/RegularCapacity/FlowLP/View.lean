import RegularCapacity.FlowLP.Best
import RegularCapacity.FlowLP.Product
import RegularCapacity.Sampling.Moments

/-!
# The first row piece includes the free mean
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection GridObservation Truncated
open scoped Real InnerProductSpace
open Sampling (Input iid shock tape)
variable {n i j : ℕ} {t : ℕ → ℝ} {L : ℝ} {f g : GridObservation.Vec n → ℝ}
open Sampling (Before shock_law shock_before)
variable {Z : Input n → ℝ} {Y : TapeRows n} {l : Fin n}

theorem knows_end (hz : Measurable Z) : Before n Z := by
  have he : tape n n = id := by ext s l <;> simp [tape]
  exact ⟨hz,by rw [he,Function.comp_id]⟩

def state (Z : Input n → ℝ) (i : ℕ) := if i = 0 then fun _ => 0 else forecast Z i

theorem state_before (Z : Input n → ℝ) (i : ℕ) : Before i (state Z i) := by
  unfold state
  split
  · exact ⟨measurable_const,rfl⟩
  exact forecast_before _ _

theorem state_int (Z : Input n → ℝ) (i : ℕ) : Integrable (state Z i) (iid n) := by
  unfold state
  split
  · exact integrable_const _
  exact integrable_condExp

theorem state_cond (Z : Input n → ℝ) (hi : 0 < i) :
    (iid n)[state Z (i+1) | Connector.info (state Z i)] =ᵐ[iid n] state Z i := by
  rw [state,state,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right hi.ne']
  exact forecast_condition _ (Nat.le_succ _)

theorem state_mem (hi : Integrable Z (iid n)) (hb : ∀ᵐ s ∂iid n, Z s ∈ Icc 0 L)
    (hl : 0 ≤ L) (i : ℕ) : ∀ᵐ s ∂iid n, state Z i s ∈ Icc 0 L := by
  unfold state
  split
  · exact ae_of_all _ fun _ => ⟨le_rfl,hl⟩
  exact forecast_support hi i hb

theorem state_view (hn : 0 < n) (hi : i ≤ n) (hz : Measurable Z)
    (he : ⇑Y =ᵐ[iid n] Z) : ⇑((fullRow hn).view i Y) =ᵐ[iid n] state Z i := by
  rcases (Nat.zero_le i).eq_or_lt with rfl|hp
  · rw [Ladder.first,state,ite_eq_left rfl]
    exact Lp.coeFn_zero _ _ _
  rw [state,ite_eq_right hp.ne']
  rcases hi.eq_or_lt with rfl|hi
  · have hi' := ((Lp.memLp Y).integrable (by norm_num)).congr he
    rw [Ladder.last,forecast_end (knows_end hz) hi']
    exact he
  rw [fullRow,middle _ _ hp hi]
  exact ((recorded n i).prediction 0 Y).trans (condExp_congr_ae he)

theorem state_piece (hn : 0 < n) (hz : Measurable Z) (he : ⇑Y =ᵐ[iid n] Z)
    (l : Fin n) :
    ⇑((fullRow hn).piece l Y) =ᵐ[iid n]
      fun s => state Z (l.val+1) s - state Z l.val s := by
  rw [Ladder.piece,Ladder.difference]
  exact (Lp.coeFn_sub _ _).trans ((state_view hn l.isLt hz he).sub
    (state_view hn l.isLt.le hz he))

def unitShock (l : Fin n) : TapeRows n := (Sampling.shock_square l).toLp _

theorem unitShock_ae (l : Fin n) : ⇑(unitShock l) =ᵐ[iid n] shock l :=
  (Sampling.shock_square l).coeFn_toLp

theorem shock_mean (l : Fin n) : (∫ s, shock l s ∂iid n) = 0 :=
  (Polarization.pull (shock_law l) (g := id) measurable_id.aestronglyMeasurable).trans
    Smoothing.zero

theorem shock_prior (l : Fin n) : forecast (shock l) l.val =ᵐ[iid n] (fun _ => 0) := by
  have hi : ProbabilityTheory.IndepFun (shock l) (tape n l.val) (iid n) :=
    (Sampling.fresh l).symm.comp measurable_fst measurable_id
  have hh : Measurable[Bridge.sees (shock l)] (shock l) := Bridge.sees_meas _
  have he := condExp_indep_eq (shock_law l).measurable.comap_le (past_le n l.val)
    hh.stronglyMeasurable hi
  rw [shock_mean] at he
  exact he

theorem unit_piece (hn : 0 < n) (l : Fin n) :
    (fullRow hn).piece l (unitShock l) = unitShock l := by
  have he : state (shock l) (l.val+1) = shock l := by
    rw [state,ite_eq_right (Nat.succ_ne_zero _)]
    exact condExp_of_stronglyMeasurable (past_le _ _) (shock_before l).known.stronglyMeasurable
      ((Sampling.shock_square l).integrable (by norm_num))
  have hz : state (shock l) l.val =ᵐ[iid n] fun _ => 0 := by
    unfold state
    split
    · exact EventuallyEq.rfl
    exact shock_prior l
  apply Lp.ext
  refine (state_piece hn (shock_law l).measurable (unitShock_ae l) l).trans ?_
  filter_upwards [hz,unitShock_ae l] with s hs hs'
  rw [he,hs,sub_zero,hs']

end RegularCapacity.FlowLP
end

/-!
# Expressing the residual using the two adjacent predictions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection GridObservation Truncated
open scoped Real InnerProductSpace
open Sampling (Input iid shock tape)
variable {n i j : ℕ} {t : ℕ → ℝ} {L : ℝ} {f g : GridObservation.Vec n → ℝ}
open Sampling (Before shock_law shock_before)
variable {Z : Input n → ℝ} {Y : TapeRows n} {l : Fin n}

theorem lift_endpoint (ht : Times n t) (hs : Strict n t) :
    firstLift n (GridObservation.endpoint ht hs) =
      ∑ i : Fin n, √(lengths t i.val) • unitShock i := by
  have hp : MeasurePreserving Prod.fst (iid n) (product n) := measurePreserving_fst
  let c (i : Fin n) := √(lengths t i.val)
  apply Lp.ext
  refine (firstLift_ae _).trans ((hp.quasiMeasurePreserving.ae_eq_comp
    (weighted_L2 ht hs).coeFn_toLp).trans ?_)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • unitShock i),
    ae_all_iff.mpr (fun i : Fin n => unitShock_ae i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (unitShock i))] with ω he h e
  rw [he,Finset.sum_apply,Function.comp_apply,GridObservation.weighted]
  exact Finset.sum_congr rfl fun i _ => by
    rw [e i,Pi.smul_apply,smul_eq_mul,h i]; rfl

theorem piece_endpoint (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (i : Fin n) :
    (fullRow hn).piece i (firstLift n (GridObservation.endpoint ht hs)) =
      √(lengths t i.val) • unitShock i := by
  rw [lift_endpoint,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,unit_piece]
  · intro j _ h
    rw [map_smul,← unit_piece hn j,Ladder.comp,ite_eq_right (Ne.symm h),smul_zero]
  simp

def deltaRow (t : ℕ → ℝ) (Z : Input n → ℝ) (i : Fin n) (ω : Input n) :=
  state Z (i.val+1) ω - state Z i.val ω - √(lengths t i.val) * shock i ω

theorem deltaRow_ae (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (hz : Measurable Z)
    (he : ⇑Y =ᵐ[iid n] Z) (i : Fin n) :
    ⇑((fullRow hn).piece i (Y - firstLift n (GridObservation.endpoint ht hs))) =ᵐ[iid n]
      deltaRow t Z i := by
  rw [map_sub,piece_endpoint]
  refine (Lp.coeFn_sub _ _).trans ((state_piece hn hz he i).sub ?_)
  exact (Lp.coeFn_smul _ _).trans
    (EventuallyEq.const_smul (unitShock_ae i) (√(lengths t i.val)))

theorem deltaRow_norm (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (hz : Measurable Z)
    (he : ⇑Y =ᵐ[iid n] Z) (i : Fin n) :
    (fullRow hn).sizes (Y - firstLift n (GridObservation.endpoint ht hs)) i =
      √(∫ s, (deltaRow t Z i s)^2 ∂iid n) := by
  rw [Ladder.sizes,← Real.sqrt_sq (norm_nonneg _),Projection.norm_sq]
  congr 1
  exact integral_congr_ae ((deltaRow_ae hn ht hs hz he i).pow_const 2)

end RegularCapacity.FlowLP
end
