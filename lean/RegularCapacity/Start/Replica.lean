import RegularCapacity.Start.Origin

/-!
# Two normal inputs recover the earlier optimum by Gaussian averaging
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Start

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {M N K : Law} {P : Columns.Path} {F H : Signal}
variable {x y z r t a b : ℝ} {f g : ℝ → ℝ}

def combination (a b : ℝ) (p : ℝ × ℝ) := a*p.1+b*p.2

theorem combination_law (he : a^2+b^2=1) :
    MeasurePreserving (combination a b) (normal.prod normal) normal :=
  (measurePreserving_fst (μ := normal) (ν := normal)).comp (orthogonal he)

def inject (p : ℝ × ℝ) : Midpoint.Sample := (insert p.1,p.2)

theorem inject_law (hz : M.moment = 0) :
    MeasurePreserving inject (normal.prod normal) (Midpoint.law M) :=
  (embed hz).prod (MeasurePreserving.id normal)

def average (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ j, g (a*x+b*j) ∂normal

theorem replica (hz : (P.state 0).moment = 0)
    (hf : Midpoint.Link (P.state 0) (P.state r) F)
    (hh : Midpoint.Link (P.state r) (P.state t) H)
    (hs : Stationary P 0 t) (ht : 0 < t)
    (he : a^2+b^2 = 1)
    (hc : mass P 0 t ≤ a*score (P.state 0) F + b*score (P.state r) H) :
    ∃ g, Payoff g ∧ MeasurePreserving g normal (P.state t).μ ∧
        average a b g =ᵐ[normal] F.row 0 := by
  rw [← Midpoint.compose_score hf hh] at hc
  obtain ⟨S,_,heq⟩ := Rigidity.deterministic (Midpoint.joint hf hh he) hs ht hc
  have hi := inject_law hz
  have hp := combination_law he
  let g := S.row 0
  have hm : Measurable g := (S.payoff 0).meas
  have hv : (Midpoint.last F H ∘ inject) =ᵐ[normal.prod normal] g ∘ combination a b :=
    hi.quasiMeasurePreserving.ae_eq_comp heq
  have hout := ((Midpoint.last_law hf hh).comp hi).congr (hm.comp hp.measurable) hv
  refine ⟨g,S.payoff 0,⟨hm,?_⟩,?_⟩
  · rw [← hp.map_eq,Measure.map_map hm hp.measurable]
    exact hout.map_eq
  filter_upwards [Measure.ae_ae_of_ae_prod hv,
    (output hz hf).quasiMeasurePreserving.ae hh.mean] with x hx hx'
  refine Eq.trans (integral_congr_ae ?_) hx'
  filter_upwards [hx] with j hj
  exact hj.symm

structure Graphic (P : Columns.Path) (r : ℝ) (f : ℝ → ℝ) : Prop where
  law : MeasurePreserving f normal (P.state r).μ
  bound : ∀ x, ‖f x‖ ≤ 1
  optimum : Cov normal id f = mass P 0 r

theorem graphic_of_average (hz : (P.state 0).moment = 0)
    (hf : Midpoint.Link (P.state 0) (P.state r) F)
    (hc : score (P.state 0) F = mass P 0 r) (he : f =ᵐ[normal] F.row 0)
    (hp : Payoff f) : Graphic P r f := by
  refine ⟨(output hz hf).congr hp.meas he.symm,hp.bound,?_⟩
  rw [← hc,← evaluate hz]
  exact integral_congr_ae (EventuallyEq.rfl.mul he)

end RegularCapacity.Start
end
