import RegularCapacity.Sobolev.Closure

/-!
# The column function at the first tight time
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

structure Column (P : Columns.Path) (r c : ℝ) (f : ℝ → ℝ) : Prop extends Graphic P r f where
  continuous : Continuous f
  absolute : ∀ a b, AbsolutelyContinuousOnInterval f a b
  mono : Monotone f
  odd : Function.Odd f
  mem : MemLp (deriv f) 2 normal
  estimate : energy (deriv f) * c ≤ spent P 0 r

theorem Column.weak {c : ℝ} {f p : ℝ → ℝ} {a b : ℝ} (hf : Column P r c f)
    (hp : ContDiffOn ℝ 1 p (uIcc a b)) (ha : p a = 0) (hb : p b = 0) :
    (∫ x in a..b, f x * deriv p x) = -(∫ x in a..b, deriv f x * p x) := by
  rw [(hf.absolute a b).integral_mul_deriv_eq_deriv_mul hp.absolutelyContinuousOnInterval,
    hb,ha,mul_zero,mul_zero,sub_zero,zero_sub]

theorem column_limit (hd : Optimum (natural H) (endpoint H) P.symm D)
    (hi : Initial H D P.symm q U) :
    ∃ f, Column P.symm q (cost H q U) f := by
  have h₀ := NNReal.coe_pos.2 hi.contact.pos
  have hq : (q:ℝ) ≤ 1 := NNReal.coe_le_coe.2 hi.contact.lt.le
  obtain ⟨s,_,hs,ht⟩ := exists_seq_strictMono_tendsto' h₀
  choose F hf using fun n => before H hd hi (hs n).1 (hs n).2
  have he := fun n => bounded_energy H hi (hf n) (hs n).1.le (hs n).2.le
  obtain ⟨f,k,hk,hc,ha,hm,hb,hl⟩ := Sobolev.sequence hf he
  have ht' := ht.comp hk.tendsto_atTop
  have hr : ∀ n, (s ∘ k) n ∈ Icc (0:ℝ) 1 := fun n =>
    ⟨(hs _).1.le,(hs _).2.le.trans hq⟩
  have hout := Sobolev.law_limit (P := P.symm) (F := F ∘ k)
    (fun n => (hf (k n)).law) ht' hc hl
  have hg := Sobolev.cov_limit (P := P.symm) (F := F ∘ k)
    (fun n => (hf (k n)).toGraphic) ht' hr ⟨h₀.le,hq⟩ hl
  refine ⟨f,⟨hout,?_,hg⟩,hc,ha,?_,?_,hm,(le_div_iff₀ hi.pos).1 hb⟩
  · exact fun x => le_of_tendsto (hl x).norm (Eventually.of_forall fun n => (hf (k n)).bound x)
  · exact fun x y h => le_of_tendsto_of_tendsto (hl x) (hl y)
      (Eventually.of_forall fun n => (hf (k n)).mono h)
  intro x
  exact tendsto_nhds_unique (hl (-x)) ((hl x).neg.congr'
    (Eventually.of_forall fun n => ((hf (k n)).odd x).symm))

end RegularCapacity.Split
end
