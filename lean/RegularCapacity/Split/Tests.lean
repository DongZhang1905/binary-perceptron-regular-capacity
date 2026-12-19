import RegularCapacity.Split.Endpoint
import RegularCapacity.Canonical.Invariance
import RegularCapacity.Tightness.Symmetry

/-!
# Both scalar initialization inequalities at the variational maximum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Split

open MeasureTheory Filter Topology Set
open Columns Projection ProbabilityTheory Tightness RegularCapacity.Positive
open Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (H : IsPreBrownianReal B μ)
open Smoothing Retiming Slack
variable {q : NNReal} {U : ℝ → ℝ} {r t u : ℝ}
open Start
open scoped Real

open Remaining

theorem lip_mem {p : ℝ → ℝ} {K : NNReal} (hp : LipschitzWith K p) :
    MemLp p 2 normal ∧ MemLp (deriv p) 2 normal := by
  have h : LipschitzWith (K+0) (fun x => p x - p 0) := hp.sub (LipschitzWith.const _)
  have hi := h.comp_memLp (sub_self _) Smoothing.square
  have he : (fun x => p x - p 0) ∘ id + (fun _ => p 0) = p := by
    ext; simp
  refine ⟨?_,MemLp.of_bound (measurable_deriv p).aestronglyMeasurable K
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hp)⟩
  exact he ▸ (hi.add (memLp_const _))

def covariance (f : ℝ → ℝ) := Connector.Cov normal id f

structure Tests (a Q : ℝ) (f U : ℝ → ℝ) : Prop where
  range : Q ∈ Ioo (0:ℝ) 1
  mono : Monotone f
  odd : Function.Odd f
  bound : ∀ x, f x ∈ Icc (-1:ℝ) 1
  absolute : ∀ x y, AbsolutelyContinuousOnInterval f x y
  derivative : MemLp (deriv f) 2 normal
  variance : energy f = Q
  pos : 0 < covariance f
  margin : ∀ x, 0 ≤ U x
  monotone : Monotone U
  lipschitz : LipschitzWith 1 U
  value_mem : MemLp (displacement Q U) 2 normal
  shift_mem : MemLp (deriv (displacement Q U)) 2 normal
  tight : a * energy (displacement Q U) = covariance f ^ 2
  slope : energy (deriv f) * energy (deriv (displacement Q U)) ≤ Q * energy (displacement Q U)

theorem mass_pos (hd : Optimum (natural H) (endpoint H) P D) (hi : Initial H D P q U) :
    0 < mass P 0 q := by
  have hq := NNReal.coe_pos.2 hi.contact.pos
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  have hq' : (q:ℝ) ≤ 1 := NNReal.coe_le_coe.2 hi.contact.lt.le
  have hs := (mul_pos hi.pos (sub_pos.mpr hr)).trans_le (floor H hd hi le_rfl hr hr')
  apply Real.sqrt_pos.2
  linarith only [hs,split_at P hr.le (hr'.le.trans hq'),split_at P q.coe_nonneg hq',
    split_at P hr'.le hq',mass_sq P r q,sq_nonneg (mass P r q)]

theorem tests (hd : Optimum (natural H) (endpoint H) P D) (hi : Initial H D P q U)
    {f : ℝ → ℝ} (hf : Column P q (cost H q U) f) :
    Tests (threshold (natural H) (endpoint H)) q f U := by
  have hq := NNReal.coe_pos.2 hi.contact.pos
  have hq' : (q:ℝ) < 1 := NNReal.coe_lt_coe.2 hi.contact.lt
  obtain ⟨hv,hd'⟩ := lip_mem (displacement_lipschitz hi.mono hi.lipschitz q)
  have he : threshold (natural H) (endpoint H) * energy (displacement q U) = spent P 0 q :=
    hi.energy_eq
  have hc : covariance f = mass P 0 q := hf.optimum
  refine ⟨⟨hq,hq'⟩,hf.mono,hf.odd,fun x => abs_le.mp (hf.bound x),hf.absolute,hf.mem,
    (second_moment hf.law).trans (hd.full.moment ⟨hq.le,hq'.le⟩),
    (mass_pos H hd hi).trans_eq hc.symm,hi.nonneg,hi.mono,hi.lipschitz,hv,hd',?_,?_⟩
  · rw [hc,mass_sq,he]
  have h := hf.estimate
  rw [← he,Smoothing.cost,← mul_div_assoc,div_le_iff₀ hq] at h
  apply le_of_mul_le_mul_left _ (Bridge.pos H)
  linarith only [h]

end RegularCapacity.Split
end
