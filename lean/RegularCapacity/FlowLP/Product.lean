import RegularCapacity.FlowLP.Forecast
import RegularCapacity.Truncated.Reduce

/-!
# Projecting a function that only depends on the Gaussian inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection GridObservation Truncated
open scoped Real InnerProductSpace
open Sampling (Input iid shock tape)
variable {n i j : ℕ} {t : ℕ → ℝ} {L : ℝ} {f g : GridObservation.Vec n → ℝ}

abbrev TapeRows (n : ℕ) := Lp ℝ 2 (iid n)

def firstLift (n : ℕ) : Rows n →ₗᵢ[ℝ] TapeRows n :=
  observation measurePreserving_fst

theorem firstLift_ae (V : Rows n) :
    ⇑(firstLift n V) =ᵐ[iid n] V ∘ Prod.fst :=
  Lp.coeFn_compMeasurePreserving _ _

theorem tape_integral {s : Set (Input n)} (hs : MeasurableSet s)
    (hf : Integrable f (product n)) (hg : Integrable g (product n)) (i : ℕ)
    (he : ∀ t : Set (Vec n), MeasurableSet[visible n i] t →
      (∫ x in t, f x ∂product n) = ∫ x in t, g x ∂product n) :
    (∫ z in tape n i ⁻¹' s, f z.1 ∂iid n) = ∫ z in tape n i ⁻¹' s, g z.1 ∂iid n := by
  let A := tape n i ⁻¹' s
  have ha : MeasurableSet A := Sampling.tape_meas n i hs
  rw [← integral_indicator ha,← integral_indicator ha]
  rw [integral_prod_symm _ ((hf.comp_fst (product n)).indicator ha),
    integral_prod_symm _ ((hg.comp_fst (product n)).indicator ha)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  let B := {x | (x,y) ∈ A}
  have hm : MeasurableSet[visible n i] B :=
    ((Bridge.sees_meas (take n i)).prodMk (measurable_const (a := take n i y))) hs
  have hb : MeasurableSet B := (meas_take n i).comap_le B hm
  have hu (h : Vec n → ℝ) (x : Vec n) :
      A.indicator (fun z => h z.1) (x,y) = B.indicator h x := by
    by_cases hx : (x,y) ∈ A
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ B from hx)]
    rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ B from hx)]
  simp only [hu,integral_indicator hb,he B hm]

theorem tape_predict (hf : Integrable f (product n)) (i : ℕ) :
    forecast (f ∘ Prod.fst) i =ᵐ[iid n] (product n)[f | visible n i] ∘ Prod.fst := by
  let g := (product n)[f | visible n i]
  have hg : Integrable g (product n) := integrable_condExp
  have hb : Measurable[past n i] (take n i ∘ (Prod.fst : Input n → Vec n)) :=
    (Bridge.sees_meas (tape n i)).fst
  have hm : Measurable[past n i] (g ∘ Prod.fst) := by
    have hx : @Measurable (Input n) (Vec n) (past n i) (visible n i) Prod.fst := by
      apply Measurable.of_comap_le
      rw [visible,Bridge.sees,MeasurableSpace.comap_comp]
      exact hb.comap_le
    exact stronglyMeasurable_condExp.measurable.comp hx
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (past_le n i) (hf.comp_fst (product n))
    (fun _ _ _ => (hg.comp_fst (product n)).integrableOn) ?_ hm.aestronglyMeasurable
  rintro _ ⟨s,hs,rfl⟩ _
  exact tape_integral hs hg hf i fun t ht =>
    setIntegral_condExp (meas_take n i).comap_le hf ht

def recorded (n i : ℕ) : Information (Input n) :=
  ⟨fun _ => past n i,monotone_const,fun _ => past_le n i⟩

def larger (n i : ℕ) := ((recorded n i).past (iid n)).space 0

instance larger_proj (n i : ℕ) : (larger n i).HasOrthogonalProjection :=
  ((recorded n i).past (iid n)).project _

theorem larger_mono (n : ℕ) : Monotone (larger n) := fun _ _ hij _ h =>
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp h).mono (past_mono n hij))

def fullRow (hn : 0 < n) := ladder (S := larger n) hn (fun _ _ h _ => larger_mono n h)

theorem lift_view (hn : 0 < n) (hi : i ≤ n) (V : Rows n) :
    (fullRow hn).view i (firstLift n V) = firstLift n ((row hn).view i V) := by
  rcases (Nat.zero_le i).eq_or_lt with rfl|hp
  · rw [Ladder.first,Ladder.first,map_zero]
  rcases hi.eq_or_lt with rfl|hi
  · rw [Ladder.last,Ladder.last]
  rw [row,fullRow,middle _ _ hp hi,middle _ _ hp hi]
  apply Lp.ext
  have hu := (recorded n i).prediction 0 (firstLift n V)
  have hv := (source n i).prediction 0 V
  have ht := tape_predict ((Lp.memLp V).integrable (by norm_num)) i
  have hs : MeasurePreserving Prod.fst (iid n) (product n) := measurePreserving_fst
  exact hu.trans ((condExp_congr_ae (firstLift_ae V)).trans
    (ht.trans ((hs.quasiMeasurePreserving.ae_eq_comp hv).symm.trans (firstLift_ae _).symm)))

end RegularCapacity.FlowLP
end

/-!
# Forgetting the auxiliary randomness preserves the box and contracts every residual
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open Mesh GridGame Projection GridObservation Truncated
open scoped Real InnerProductSpace
open Sampling (Input iid shock tape)
variable {n i j : ℕ} {t : ℕ → ℝ} {L : ℝ} {f g : GridObservation.Vec n → ℝ}
open Canonical

def forget (n : ℕ) := ContinuousLinearMap.adjoint (firstLift n).toContinuousLinearMap

theorem forget_lift (V : Rows n) : forget n (firstLift n V) = V :=
  DFunLike.congr_fun (firstLift n).adjoint_comp_self V

theorem lift_positive {V : Rows n} (hV : Up V) : Up (firstLift n V) := by
  have hs : MeasurePreserving Prod.fst (iid n) (product n) := measurePreserving_fst
  filter_upwards [firstLift_ae V,hs.quasiMeasurePreserving.ae hV] with ω he h
  rw [he];exact h

theorem forget_positive {Y : TapeRows n} (hY : Up Y) : Up (forget n Y) := by
  apply dual_up
  intro V hv
  rw [forget,ContinuousLinearMap.adjoint_inner_left]
  exact Up.pair hY (lift_positive hv)

theorem lifted_constant (n : ℕ) (L : ℝ) :
    firstLift n (Lp.const 2 (product n) L) = Lp.const 2 (iid n) L := by
  apply Lp.ext
  have hs : MeasurePreserving Prod.fst (iid n) (product n) := measurePreserving_fst
  exact (firstLift_ae _).trans
    ((hs.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 (product n) L)).trans
      (Lp.coeFn_const 2 (iid n) L).symm)

theorem forget_box {Y : TapeRows n} (hY : Y ∈ Box (iid n) L) :
    forget n Y ∈ Box (product n) L := by
  refine ⟨forget_positive hY.1,?_⟩
  have h := forget_positive hY.2
  rwa [map_sub,← lifted_constant,forget_lift] at h

theorem lift_box {V : Rows n} (h : V ∈ Box (product n) L) :
    firstLift n V ∈ Box (iid n) L := by
  have hv := lift_positive h.2
  rw [map_sub,lifted_constant] at hv
  exact ⟨lift_positive h.1,hv⟩

theorem lift_piece (hn : 0 < n) (i : Fin n) (V : Rows n) :
    firstLift n ((row hn).piece i V) = (fullRow hn).piece i (firstLift n V) := by
  simp only [Ladder.piece,Ladder.difference,lift_view hn i.isLt,
    lift_view hn i.isLt.le,map_sub]

theorem lift_size (hn : 0 < n) (i : Fin n) (V : Rows n) :
    (fullRow hn).sizes (firstLift n V) i = (row hn).sizes V i := by
  rw [Ladder.sizes,← lift_piece,LinearIsometry.norm_map]
  rfl

theorem forget_size (hn : 0 < n) (Y : TapeRows n) (i : Fin n) :
    (row hn).sizes (forget n Y) i ≤ (fullRow hn).sizes Y i := by
  let V := (row hn).piece i (forget n Y)
  have h : ‖V‖^2 ≤ (fullRow hn).sizes Y i * ‖V‖ := calc
    _ = ⟪(row hn).piece i (forget n Y),V⟫_ℝ := (real_inner_self_eq_norm_sq V).symm
    _ = ⟪Y,firstLift n ((row hn).piece i V)⟫_ℝ := by
      rw [Ladder.swap,forget,ContinuousLinearMap.adjoint_inner_left]
      rfl
    _ = ⟪(fullRow hn).piece i Y,firstLift n V⟫_ℝ := by rw [lift_piece,Ladder.swap]
    _ ≤ _ := by simpa only [LinearIsometry.norm_map,Ladder.sizes] using
      real_inner_le_norm ((fullRow hn).piece i Y) (firstLift n V)
  change ‖V‖ ≤ _
  rcases (norm_nonneg V).eq_or_lt with hv|hv
  · rw [← hv];exact norm_nonneg _
  exact le_of_mul_le_mul_right (by rwa [← sq]) hv

end RegularCapacity.FlowLP
end
