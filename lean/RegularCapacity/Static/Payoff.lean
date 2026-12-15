import RegularCapacity.Static.Covariance

/-!
# Separating costs for the output law, conditional mean and Gaussian covariance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

structure Price where
  p : ℝ → ℝ
  g : ℝ → ℝ
  hp : Continuous p
  hg : Continuous g

def Price.xyCost (z : Price) (p : Pair) := (p.2-p.1)*z.g p.1-z.p p.2

theorem Price.cont (z : Price) : Continuous z.xyCost :=
  ((continuous_snd.sub continuous_fst).mul (z.hg.comp continuous_fst)).sub (z.hp.comp continuous_snd)

def score (N : Columns.Law) (t : ℝ) (z : Price) (q : Plan M) :=
  cov q + mean q z.xyCost + N.eval z.p - t

theorem test_cont (z : Price) : Continuous (score (M := M) N t z) :=
  ((cov_cont.add (mean_cont z.cont)).add continuous_const).sub continuous_const

theorem law_mix (M N : Columns.Law) (t : ℝ) :
    Mixable (fun q : Plan M => fun z => score N t z q) := by
  intro q r a b ha hb h
  obtain ⟨s,hs⟩ := mix q r ha hb h
  refine ⟨s,fun z => ?_⟩
  simp only [score,cov,mean]
  rw [hs _ (cov_integrable q) (cov_integrable r),hs _ (xy_integrable q z.cont)
    (xy_integrable r z.cont)]
  linear_combination (t-N.eval z.p)*h

theorem test_mix (M N : Columns.Law) (t : ℝ) :
    Mixable (score (M := M) N t) := by
  intro z w a b _ _ h
  let k : Price :=
    ⟨fun y => a*z.p y+b*w.p y,fun x => a*z.g x+b*w.g x,
      (continuous_const.mul z.hp).add (continuous_const.mul w.hp),
      (continuous_const.mul z.hg).add (continuous_const.mul w.hg)⟩
  have he : k.xyCost = fun p => a*z.xyCost p+b*w.xyCost p := by
    ext p
    simp only [Price.xyCost,k]
    ring
  refine ⟨k,fun q => ?_⟩
  unfold score
  rw [he,mean_mix q z.cont w.cont]
  have h₁ : N.eval k.p = _ := price_mix N z.hp w.hp a b
  rw [h₁]
  linear_combination (t-cov q)*h

theorem common (h : ∀ z : Price, ∃ q : Plan M, 0 ≤ score N t z q) :
    ∃ q : Plan M, ∀ z : Price, 0 ≤ score N t z q :=
  simultaneous test_cont (test_mix M N t) (law_mix M N t) h

end RegularCapacity.Static
end
