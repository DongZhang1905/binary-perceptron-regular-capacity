import RegularCapacity.FlowLP.View
import RegularCapacity.FlowLP.Column

/-!
# Quantizing a scaled Gaussian innovation in the row objective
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

theorem squared (Y : TapeRows n) {f : Input n → ℝ} (he : ⇑Y =ᵐ[iid n] f) :
    ‖Y‖^2 = ∫ s, f s ^ 2 ∂iid n := by
  rw [Projection.norm_sq]
  exact integral_congr_ae (he.pow_const 2)

theorem bounded (hK : 0 ≤ K) (hy : ∀ᵐ s ∂iid n, |Y s| ≤ K) : ‖Y‖ ≤ K := by
  rw [← sq_le_sq₀ (norm_nonneg _) hK,Projection.norm_sq]
  have h := integral_mono_ae (Lp.memLp Y).integrable_sq (integrable_const (K^2))
    (hy.mono fun _ hw => sq_le_sq.mpr (hw.trans (le_abs_self K)))
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem finite_square [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : Input n → ι} (hx : Measurable X) (v : ι → ℝ) :
    MemLp (v ∘ X) 2 (iid n) := by
  classical
  rw [memLp_two_iff_integrable_sq ((measurable_of_countable v).comp hx).aestronglyMeasurable]
  exact int_finite hx (fun i => v i^2)

def bin (hd : Quant D a δ) (l : Fin n) : TapeRows n :=
  (finite_square (hd.meas.comp (shock_law l).measurable) a).toLp _

theorem bin_ae (hd : Quant D a δ) (l : Fin n) :
    ⇑(bin hd l) =ᵐ[iid n] a ∘ D ∘ shock l :=
  (finite_square (hd.meas.comp (shock_law l).measurable) a).coeFn_toLp

theorem norm_shock (l : Fin n) : ‖unitShock l‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [squared _ (unitShock_ae l),one_pow]
  exact (Polarization.pull (shock_law l) (g := fun x => x^2)
    (measurable_id.pow_const 2).aestronglyMeasurable).trans Smoothing.second

theorem bin_close (hd : Quant D a δ) (l : Fin n) : ‖unitShock l - bin hd l‖ ≤ δ := by
  rw [← sq_le_sq₀ (norm_nonneg _) hd.pos.le,
    squared _ ((Lp.coeFn_sub _ _).trans ((unitShock_ae l).sub (bin_ae hd l)))]
  have hf : Measurable (fun x => (x-a (D x))^2) :=
    (measurable_id.sub ((measurable_of_countable a).comp hd.meas)).pow_const _
  exact (Polarization.pull (shock_law l) hf.aestronglyMeasurable).le.trans hd.error

theorem bin_size (hd : Quant D a δ) (hδ : δ ≤ 1) (hc : c ∈ Icc (0:ℝ) 1)
    (l : Fin n) : ‖c • bin hd l‖ ≤ 2 := by
  rw [norm_smul,Real.norm_of_nonneg hc.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans ?_
  have h := abs_le.mp (abs_norm_sub_norm_le (unitShock l) (bin hd l))
  linarith only [h.1,norm_shock l,bin_close hd l,hδ]

theorem bin_scaled (hd : Quant D a δ) (hc : c ∈ Icc (0:ℝ) 1)
    (he : |d-c| ≤ δ) (l : Fin n) : ‖d • unitShock l - c • bin hd l‖ ≤ 2*δ := by
  calc
    _ = ‖(d-c) • unitShock l + c • (unitShock l-bin hd l)‖ := by
      rw [sub_smul,smul_sub];congr 1;abel
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [norm_smul,Real.norm_eq_abs,norm_shock,mul_one,norm_smul,
        Real.norm_of_nonneg hc.1,two_mul]
      exact add_le_add he ((mul_le_of_le_one_left (norm_nonneg _) hc.2).trans (bin_close hd l)))

end RegularCapacity.RowLP
end

/-!
# A representation of all linear row costs by residuals on a common tape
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

def residual (v : ι → ℝ) (a : κ → ℝ) (C : Fin n → ℝ) (W : Fin n → Table ι κ) :=
  fun i => pay (W i) (fun x b y => (v y - v x - C i*a b)^2)

def errors (D : ℝ → κ) (v : ι → ℝ) (a : κ → ℝ) (x₀ : ι) (δ : ℝ) (C : Fin n → ℝ) :=
  {E | ∃ P W, Feasible D v x₀ (2*δ) 1 P W ∧ E = residual v a C W}

structure Coeff (t : ℕ → ℝ) (C : Fin n → ℝ) (δ : ℝ) : Prop where
  small : ∀ l, C l ∈ Icc (0:ℝ) 1
  close : ∀ l, |√(lengths t l.val) - C l| ≤ δ

structure Representation (D : ℝ → κ) (a : κ → ℝ) (C E : Fin n → ℝ)
    (U : ℕ → TapeRows n) : Prop where
  loss : ∀ l : Fin n, E l = ∫ s, (U (l.val+1) s - U l.val s - C l*a (D (shock l s)))^2 ∂iid n

variable {V : ℕ → TapeRows n}

theorem record (hd : Quant D a δ) (h : ∀ i ≤ n, Measurable (S i))
    (hw : ∀ l : Fin n, joint (iid n) (S l.val) (D ∘ shock l) (S (l.val+1)) = W l)
    (C : Fin n → ℝ) (v : ι → ℝ) :
    ∃ V, Representation D a C (residual v a C W) V ∧
      ∀ i ≤ n, ⇑(V i) =ᵐ[iid n] v ∘ S i := by
  let V := fun i => if hi : i ≤ n then (finite_square (h i hi) v).toLp _ else 0
  have he (i : ℕ) (hi : i ≤ n) : ⇑(V i) =ᵐ[iid n] v ∘ S i := by
    rw [show V i = _ from dite_eq_left hi]
    exact (finite_square (h i hi) v).coeFn_toLp
  refine ⟨V,⟨fun l => ?_⟩,he⟩
  unfold residual
  rw [← hw]
  refine (mean (μ := iid n) (h _ l.isLt.le) (hd.meas.comp (shock_law l).measurable)
    (h _ l.isLt) (fun x b y => (v y-v x-C l*a b)^2)).symm.trans ?_
  exact integral_congr_ae (by
    filter_upwards [he _ l.isLt.le,he _ l.isLt] with ω hx hy
    rw [hx,hy];rfl)

omit [DecidableEq κ] in
theorem Representation.exact_loss (h : Representation D a C E V)
    (hd : Quant D a δ) (l : Fin n) :
    E l = ‖V (l.val+1) - V l.val - C l • bin hd l‖^2 := by
  rw [h.loss]
  symm
  apply squared
  refine (Lp.coeFn_sub _ _).trans ((Lp.coeFn_sub _ _).sub ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [bin_ae hd l] with ω hx
  rw [Pi.smul_apply,smul_eq_mul,hx];rfl

omit [DecidableEq κ] in
theorem Representation.limits (h : Representation D a C E V) (hd : Quant D a δ)
    (hc : Coeff t C δ) (hδ : δ ≤ 1) (hL : 0 ≤ L)
    (hv : ∀ i ≤ n, ∀ᵐ s ∂iid n, V i s ∈ Icc 0 L) (l : Fin n) :
    E l ∈ Icc (0:ℝ) ((L+3)^2) := by
  rw [h.exact_loss hd]
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) _⟩
  have hh : ‖V (l.val+1) - V l.val‖ ≤ L := by
    refine bounded hL ?_
    filter_upwards [hv _ l.isLt,hv _ l.isLt.le,
      Lp.coeFn_sub (V (l.val+1)) (V l.val)] with s hy hx he
    rw [he,Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith only [hy.1,hx.2],by linarith only [hy.2,hx.1]⟩
  linarith only [hh,bin_size hd hδ (hc.small l) l]

end RegularCapacity.RowLP
end

/-!
# Two errors in the predicted states and one innovation error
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

variable {V : ℕ → TapeRows n}

omit [DecidableEq κ] in
theorem Representation.compare (h : Representation D a C E V) (hd : Quant D a δ)
    (hn : 0 < n) (ht : Times n t) (hs : Strict n t) (hc : Coeff t C δ)
    (hp : ∀ i ≤ n, ‖(fullRow hn).view i Y - V i‖ ≤ K) (l : Fin n) :
    |(fullRow hn).sizes (Y - firstLift n (GridObservation.endpoint ht hs)) l - √(E l)| ≤
      2*K + 2*δ := by
  rw [h.exact_loss hd,Real.sqrt_sq (norm_nonneg _),Ladder.sizes,map_sub,piece_endpoint,
    Ladder.piece,Ladder.difference]
  apply (abs_norm_sub_norm_le _ _).trans
  let A := fun i => (fullRow hn).view i Y - V i
  let B := √(lengths t l.val) • unitShock l - C l • bin hd l
  have hx : ‖A (l.val+1) - A l.val - B‖ ≤ 2*K+2*δ :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (by rw [two_mul]; exact add_le_add (hp _ l.isLt) (hp _ l.isLt.le)))
      (bin_scaled hd (hc.small l) (hc.close l) l))
  convert hx using 2
  unfold A B
  abel

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι] in
theorem state_close (hn : 0 < n) (hz : Measurable Z) (he : ⇑Y =ᵐ[iid n] Z)
    (hv : ∀ i ≤ n, ⇑(V i) =ᵐ[iid n] v ∘ S i) (hK : 0 ≤ K)
    (ha : ∀ i ≤ n, ∀ᵐ s ∂iid n, |state Z i s - v (S i s)| ≤ K) :
    ∀ i ≤ n, ‖(fullRow hn).view i Y - V i‖ ≤ K := by
  intro i hi
  refine bounded hK ?_
  filter_upwards [ha i hi,Lp.coeFn_sub ((fullRow hn).view i Y) (V i),hv i hi,
    state_view hn hi hz he] with s hx hh h₁ h₂
  rw [hh,Pi.sub_apply,h₁,h₂];exact hx

end RegularCapacity.RowLP
end
