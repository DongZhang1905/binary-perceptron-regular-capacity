import RegularCapacity.GaussianPath.Modulus

/-!
# Observable terms of a physical block
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}
variable {l : ℝ → ℝ}
variable (w : Sample e)

def varianceFlow (w : Sample e) (s t : ℝ) (f : ℝ → ℝ) :=
  avg e.n (fun i => ∫ u in Ioo s t, f (rowValue e i u w)*rowVol e i u w)

def columnFlow (w : Sample e) (s t : ℝ) (f : ℝ → ℝ) :=
  avg e.n (fun j => ∫ u in Ioo s t, f (X e j u w)*colVol e j u w)

theorem drift_formula (l d z : ℝ → ℝ) (s t : ℝ) :
    (block e w s t l d z).driftTest e.n =
      2*fixedFlow e w s t l - (block e w s t l d z).P * rowMean e w s (fun x => l x^2) := by
  unfold Block.driftTest fixedFlow rowMean
  simp only [mul_assoc,avg_sub,avg_mul]
  rfl

theorem row_formula_test (hs : 0 ≤ s) (hr : t ≤ 1) (hd : RowAdmissible d) (l z : ℝ → ℝ) :
    (block e w s t l d z).rowTestValue e.n =
      (avg e.n (fun i => weight ((block e w s t l d z).d i)) *
        referenceStep (block e w s t l d z) e.n - varianceFlow e w s t d)/s := by
  have he := (integrate_avg (f := fun i u => d (rowValue e i u w)*rowVol e i u w)
    (fun i => row_integrableOn e hs hr w hd i) e.n).2
  unfold varianceFlow
  rw [← he]
  rfl

theorem col_formula_test (hs : 0 ≤ s) (hr : t ≤ 1) (hz : ColumnAdmissible z) (l d : ℝ → ℝ) :
    (block e w s t l d z).columnTest e.n =
      avg e.n (block e w s t l d z).z * columnFlow e w s t (fun x => (z x)⁻¹) := by
  have he := (integrate_avg (f := fun j u => colVol e j u w/z (X e j u w))
    (fun j => col_integrableOn e hs hr w hz j) e.n).2
  have hh : columnFlow e w s t (fun x => (z x)⁻¹) =
      ∫ u in Ioo s t, avg e.n (fun j => colVol e j u w/z (X e j u w)) := by
    rw [he]
    simp only [columnFlow,div_eq_inv_mul]
  rw [hh]
  rfl

end RegularCapacity.GaussianPath
end

/-!
# Expansion of the limiting spectral test in terms of the six observables
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Spectral Endpoint
variable (R : Rates) {l d z m : ℝ → ℝ} {Q : ℝ}

theorem drift_separate (hl : Continuous l) (hk : HasCompactSupport l) :
    driftValue R.ν R.P R.g l =
      2*(∫ y, l y * R.g y ∂R.ν) - R.P*(∫ y, (l y)^2 ∂R.ν) := by
  have hm : MemLp l 2 R.ν := hl.memLp_of_hasCompactSupport hk
  have hi : Integrable (fun y => l y * R.g y) R.ν := hm.integrable_mul R.drift
  unfold driftValue
  simp only [mul_assoc]
  rw [integral_sub (hi.const_mul _) (hm.integrable_sq.const_mul _),integral_const_mul,
    integral_const_mul]

theorem row_separate (h : RowLaw R Q m) (hd : RowAdmissible d) :
    Endpoint.rowValue R.row R.r R.s d =
      (∫ y, weight (d y) ∂R.ν)*Q - (∫ y, d y*R.s y ∂R.row) := by
  have hw : Measurable (fun y => weight (d y)) :=
    hd.1.measurable.div (measurable_const.add hd.1.measurable)
  obtain ⟨_,_,hD⟩ := row_bounded hd
  have hi := R.reference.weighted R.row (le_refl 0) hw
    (fun y => show weight (d y) ∈ Icc (0:ℝ) 1 from
      ⟨(weight_bounds (hd.2.2 y)).1,(weight_bounds (hd.2.2 y)).2.le⟩)
  have hj := R.variance.weighted R.row (le_refl 0) hd.1.measurable hD
  rw [Endpoint.rowValue,integral_sub hi hj,h.integral,← integral_mul_const,h.reference]
  congr 1
  exact integral_congr_ae <| .of_forall fun y => by ring

def residual (P Q p L F W G U Z : ℝ) :=
  2*F-P*L + (W*Q-G)/p - Z*U

theorem residual_eq (h : RowLaw R Q m) (hl : Continuous l)
    (hk : HasCompactSupport l) (hd : RowAdmissible d) (z : ℝ → ℝ) :
    residual R.P Q R.p
      (R.a*(∫ y, (l y)^2 ∂R.ν)) (R.a*(∫ y, l y*R.g y ∂R.ν))
      (R.a*(∫ y, weight (d y) ∂R.ν)) (R.a*(∫ y, d y*R.s y ∂R.row))
      (R.T*(∫ y, R.k y/z y ∂R.col)) (∫ y, z y*R.m y ∂R.col) =
      R.deviation l d z := by
  rw [Rates.deviation,drift_separate R hl hk,row_separate R h hd,columnValue,residual]
  ring

end RegularCapacity.GaussianPath
end

/-!
# The rescaled tested block as a function of its component rates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}
variable {l : ℝ → ℝ}
variable (w : Sample e)

theorem test_residual (hs : 0 ≤ s) (hr : t ≤ 1) (hd : RowAdmissible d)
    (hz : ColumnAdmissible z) (l : ℝ → ℝ) (δ : ℝ) :
    let b := block e w s t l d z
    b.test e.n/δ = residual (b.P/δ) (referenceStep b e.n/δ) s
      (rowMean e w s (fun y => (l y)^2)) (fixedFlow e w s t l/δ)
      (avg e.n (fun i => weight (b.d i))) (varianceFlow e w s t d/δ)
      (columnFlow e w s t (fun x => (z x)⁻¹)/δ) (avg e.n b.z) := by
  dsimp only
  rw [Block.test_eq,drift_formula,row_formula_test _ _ hs hr hd,
    col_formula_test _ _ hs hr hz,residual]
  ring

theorem residual_limit {I : Type*} {m : Filter I}
    {P Q p L F W G U Z : I → ℝ} {a b c d e f g h i : ℝ}
    (hP : Tendsto P m (𝓝 a)) (hQ : Tendsto Q m (𝓝 b)) (hp : Tendsto p m (𝓝 c))
    (hc : 0 < c) (hL : Tendsto L m (𝓝 d)) (hF : Tendsto F m (𝓝 e))
    (hW : Tendsto W m (𝓝 f)) (hG : Tendsto G m (𝓝 g))
    (hU : Tendsto U m (𝓝 h)) (hZ : Tendsto Z m (𝓝 i)) :
    Tendsto (fun x => residual (P x) (Q x) (p x) (L x) (F x) (W x) (G x) (U x) (Z x))
      m (𝓝 (residual a b c d e f g h i)) :=
  (((hF.const_mul 2).sub (hP.mul hL)).add (((hW.mul hQ).sub hG).div hp hc.ne')).sub (hZ.mul hU)

theorem replace_limit {I : Type*} {m : Filter I} {f g : I → ℝ} {a : ℝ}
    (he : Tendsto (fun i => f i-g i) m (𝓝 0)) (hg : Tendsto g m (𝓝 a)) :
    Tendsto f m (𝓝 a) := by
  have ht := he.add hg
  rw [zero_add] at ht
  exact ht.congr fun i => sub_add_cancel _ _

end RegularCapacity.GaussianPath
end

/-!
# Local identification through empirical states and weighted variations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
variable {l d z : ℝ → ℝ}
variable (h : Synchronized a E ω K q p t) (hv : Covers v x)
variable (hc : Tendsto (fun r : ℕ × ℕ => cellSwing E ω r.1 (v r.1) r.2) refineLimit (𝓝 0))

def readRow (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (v : ℕ → ℕ)
    (f : ℝ → ℝ) (r : ℕ × ℕ) :=
  rowMean (E r.2) (ω r.2) (leftAt E v r) f

def readCol (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (v : ℕ → ℕ)
    (f : ℝ → ℝ) (r : ℕ × ℕ) :=
  colMean (E r.2) (ω r.2) (leftAt E v r) f

structure Observes (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (v : ℕ → ℕ) (l d z : ℝ → ℝ) (R : Rates) : Prop where
  square : Tendsto (readRow E ω v (fun y => (l y)^2)) refineLimit
    (𝓝 (R.a*(∫ y, (l y)^2 ∂R.ν)))
  row : Tendsto (readRow E ω v (fun y => weight (d y))) refineLimit
    (𝓝 (R.a*(∫ y, weight (d y) ∂R.ν)))
  col : Tendsto (readCol E ω v z) refineLimit (𝓝 (∫ y, z y*R.m y ∂R.col))
  drift : Tendsto (cellRate E ω v (fun e w s t => driftFlow e w s t l))
    refineLimit (𝓝 (R.a*(∫ y, l y*R.g y ∂R.ν)))
  variance : Tendsto (cellRate E ω v (fun e w s t => varianceFlow e w s t d))
    refineLimit (𝓝 (R.a*(∫ y, d y*R.s y ∂R.row)))
  bracket : Tendsto (cellRate E ω v (fun e w s t => columnFlow e w s t (fun y => (z y)⁻¹)))
    refineLimit (𝓝 (R.T*(∫ y, R.k y/z y ∂R.col)))

include h hv hc
theorem Synchronized.one_cell {R : Rates} {m : ℝ → ℝ}
    (hr : RowLaw R (h.pair.clock.Q x) m)
    (hp : R.p = p x) (hP : R.P = h.pair.clock.P x)
    (hp' : DifferentiableAt ℝ p x) (hq' : DifferentiableAt ℝ (fun y => p y*t y) x)
    (hl : Continuous l) (hk : HasCompactSupport l) (hd : RowAdmissible d)
    (hz : ColumnAdmissible z) (ho : Observes E ω v l d z R) :
    Tendsto (fun r : ℕ × ℕ => (tested E ω v l d z r).test (E r.2).n / meshWidth r.1)
      refineLimit (𝓝 (R.deviation l d z)) := by
  have hW := replace_limit (h.d_small (l := l) (z := z) hv hc hd) ho.row
  have hZ := replace_limit (z_small (l := l) (d := d) hv hc hz) ho.col
  have hF := replace_limit (h.drift_small hv hc hl hk) ho.drift
  have H := residual_limit (h.length_rate (l := l) (d := d) (z := z) hv hp')
    (h.reference_rate (l := l) (d := d) (z := z) hv hq') (h.starts hv.shrinks)
    (R.clock.trans_eq hp) ho.square hF hW ho.variance ho.bracket hZ
  rw [← residual_eq R hr hl hk hd z,hp,hP]
  refine H.congr fun r => ?_
  obtain ⟨hs,_,ht⟩ := hv.bounds E r
  exact (test_residual (E r.2) (ω r.2) hs ht hd hz l (meshWidth r.1)).symm

end RegularCapacity.GaussianPath
end

/-!
# An almost everywhere budget without an integral time-test hypothesis
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Projection Remaining
universe f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S} [IsFiniteMeasure μ₀]
variable {F : Information S} {Z : Lp ℝ 2 μ₀}

def Reads (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (p : ℝ → ℝ)
    (R : ℝ → Rates) : Prop :=
  ∀ l d z, Continuous l → HasCompactSupport l → RowAdmissible d → ColumnAdmissible z →
    ∀ᵐ x ∂window, 0 < p x → ∀ v, Covers v x → Observes E ω v l d z (R x)

theorem Prepared.local_of_reads (h : Prepared a E ω K q p t)
    {D : Limit window a} (hc : D.C = h.pair.clock) (hR : Reads E ω p D.R) :
    LocalLimit E ω p D.R := by
  intro l d z hl hk hd hz
  have he : ∀ᵐ x ∂window, DifferentiableAt ℝ p x :=
    ae_restrict_of_ae h.pair.phys.lip.ae_differentiableAt_real
  have hf : ∀ᵐ x ∂window, DifferentiableAt ℝ (fun y => p y*t y) x :=
    ae_restrict_of_ae h.pair.q_lip.ae_differentiableAt_real
  filter_upwards [window_support,D.data,h.calm,he,hf,hR l d z hl hk hd hz]
    with x hx ht hs hp' hq' ho
  have heq : D.C.p x = p x := by rw [hc,h.pair.physical]
  intro hp
  obtain ⟨v,hv⟩ := cells_cover hx
  obtain ⟨hr,_,h₁,h₂,_⟩ := ht (hp.trans_eq heq.symm)
  rw [heq] at h₁
  rw [hc] at hr h₂
  exact ⟨v,hv,h.toSynchronized.one_cell hv (hs v hv) hr h₁ h₂ hp' hq'
    hl hk hd hz (ho hp v hv)⟩

theorem Prepared.joint_rates (h : Prepared a E ω K q p t)
    {D : Limit window a} (hc : D.C = h.pair.clock) (hR : Reads E ω p D.R) :
    D.link.Joint := by
  have hb := h.budget (h.local_of_reads hc hR)
  filter_upwards [hb] with x hx
  intro hp
  change 0 < D.C.p x at hp
  rw [hc,h.pair.physical] at hp
  exact hx hp

end RegularCapacity.GaussianPath
end
