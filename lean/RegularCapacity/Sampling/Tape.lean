import RegularCapacity.Sampling.UniformDraw
import RegularCapacity.Start.Origin

/-!
# Independence of a new Gaussian pair from both sampled histories
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}

def tag (i : Fin k) (s : Input k) : ℝ × ℝ := (s.1 i,s.2 i)

theorem tag_law (i : Fin k) : MeasurePreserving (tag i) (iid k) pairLaw :=
  (measurePreserving_eval (fun _ : Fin k => normal) i).prod
    (measurePreserving_eval (fun _ : Fin k => normal) i)

theorem tags (k : ℕ) : iIndepFun (@tag k) (iid k) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (tag_law i).measurable.aemeasurable]
  simp only [(tag_law _).map_eq]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
    (fun _ => normal) (fun _ => normal)).symm.map_eq

def tape (k i : ℕ) (s : Input k) : Input k :=
  (fun j => if j.val < i then s.1 j else 0,fun j => if j.val < i then s.2 j else 0)

theorem tape_meas (k i : ℕ) : Measurable (tape k i) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) (Measurable.of_eval fun j => ?_)
  · by_cases hj : j.val < i
    · simp only [hj,ite_true]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hj,ite_false]; exact measurable_const
  · by_cases hj : j.val < i
    · simp only [hj,ite_true]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [hj,ite_false]; exact measurable_const

theorem fresh (i : Fin k) : IndepFun (tape k i.val) (tag i) (iid k) := by
  let A := Finset.univ.filter (fun j : Fin k => j.val < i.val)
  let B := ({i} : Finset (Fin k))
  have hA (j : Fin k) : j ∈ A ↔ j.val < i.val := by simp [A]
  have hd : Disjoint A B := by simp [A,B]
  have h := (tags k).indepFun_finset A B hd (fun j => (tag_law j).measurable)
  let l (z : A → ℝ × ℝ) (j : Fin k) := if hj : j.val < i.val then z ⟨j,(hA j).mpr hj⟩ else 0
  let H (z : A → ℝ × ℝ) : Input k := (fun j => (l z j).1,fun j => (l z j).2)
  have hl (j : Fin k) : Measurable (fun z => l z j) := by
    by_cases hj : j.val < i.val
    · simp only [l,hj,dite_true]; exact measurable_pi_apply _
    · simp only [l,hj]; exact measurable_const
  have hm : Measurable H := (Measurable.of_eval fun j => (hl j).fst).prodMk
    (Measurable.of_eval fun j => (hl j).snd)
  have he : tape k i.val = H ∘ (fun s (j : A) => tag j.val s) := by
    ext s j <;> by_cases hj : j < i <;> simp [tape,H,l,hj,tag]
  rw [he]
  exact h.comp hm (measurable_pi_apply (⟨i,by simp [B]⟩ : B))

end RegularCapacity.Sampling
end

/-!
# The information at the start of a cell
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}

def Before (i : ℕ) (f : Input k → ℝ) := Measurable f ∧ f ∘ tape k i = f

theorem Before.mono (hf : Before i f) (h : i ≤ j) : Before j f := by
  have he : tape k i ∘ tape k j = tape k i := by
    ext s l <;> by_cases hl : l.val < i
    all_goals first
      | simp only [Function.comp_apply,tape,hl,ite_true,hl.trans_le h]
      | simp only [Function.comp_apply,tape,hl,ite_false]
  exact ⟨hf.1,calc
    _ = (f ∘ tape k i) ∘ tape k j := by rw [hf.2]
    _ = f := by rw [Function.comp_assoc,he,hf.2]⟩

theorem Before.reads (hf : Before i f) : Reads i f := by
  refine ⟨hf.1,fun s t hs he => ?_⟩
  have h : tape k i s = tape k i t := by
    refine Prod.ext (funext fun j => ?_) ?_
    · change (if j.val < i then s.1 j else 0) = _
      by_cases hj : j.val < i
      · simp only [tape,hj,ite_true,he j hj]
      · simp only [tape,hj,ite_false]
    simp only [tape,hs]
  rw [← hf.2,Function.comp_apply,h,Function.comp_apply]

theorem Before.known (hf : Before i f) : Measurable[Bridge.sees (tape k i)] f := by
  exact hf.2 ▸ (hf.1.comp (Bridge.sees_meas (tape k i)))

theorem Before.independent {i : Fin k} (hf : Before i.val f) :
    IndepFun f (tag i) (iid k) := by
  have he := (fresh i).comp hf.1 measurable_id
  rw [hf.2] at he
  exact he

theorem Before.input {i : Fin k} (hf : Before i.val f)
    (h : MeasurePreserving f (iid k) M.μ) :
    MeasurePreserving (fun s => (f s,tag i s)) (iid k) (M.μ.prod pairLaw) := by
  have ht := tag_law i
  refine ⟨hf.1.prodMk ht.measurable,?_⟩
  rw [hf.independent.map_prod_eq_prod_map_map hf.1.aemeasurable ht.measurable.aemeasurable,
    h.map_eq,ht.map_eq]

def shock (i : Fin k) (s : Input k) := s.1 i

theorem shock_before (i : Fin k) : Before (i.val+1) (shock i) := by
  refine ⟨(tag_law i).measurable.fst,?_⟩
  ext s
  simp [shock,tape]

theorem shock_law (i : Fin k) : MeasurePreserving (shock i) (iid k) normal :=
  measurePreserving_fst.comp (tag_law i)

end RegularCapacity.Sampling
end

/-!
# A martingale update on the full column history
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}

variable {l : Fin k}

def move (F : Update) (l : Fin k) (f : Input k → ℝ) (s : Input k) := F (f s,tag l s)

theorem Transition.before (h : Transition M N t F) (hf : Before l.val f) :
    Before (l.val+1) (move F l f) := by
  refine ⟨h.law.measurable.comp (hf.1.prodMk (tag_law l).measurable),?_⟩
  have he := (hf.mono (Nat.le_succ l.val)).2
  ext s
  have hs := congrFun he s
  rw [Function.comp_apply] at hs
  simp only [Function.comp_apply,move,hs]
  simp [tag,tape]

theorem Transition.next (h : Transition M N t F) (hf : Before l.val f)
    (hp : MeasurePreserving f (iid k) M.μ) :
    MeasurePreserving (move F l f) (iid k) N.μ :=
  h.law.comp (hf.input hp)

theorem Transition.past (h : Transition M N t F) (hf : Before l.val f)
    (hp : MeasurePreserving f (iid k) M.μ) :
    (iid k)[move F l f | Bridge.sees (tape k l.val)] =ᵐ[iid k] f := by
  let u (z : Input k × (ℝ × ℝ)) := F (f z.1,z.2)
  have hu : Measurable u := h.law.measurable.comp
    ((hf.1.comp measurable_fst).prodMk measurable_snd)
  have he : (fun s => u (tape k l.val s, tag l s)) = move F l f := by
    funext s
    exact congrArg (fun x => F (x,tag l s)) (congrFun hf.2 s)
  have hi := (Connector.bounded_law (h.next hf hp)).int
  have hc := Bridge.product_conditional (tape_meas k l.val) (tag_law l).measurable
    (fresh l) hu (by rw [he]; exact hi)
  rw [he,(tag_law l).map_eq] at hc
  refine hc.trans ?_
  filter_upwards [hp.quasiMeasurePreserving.ae h.mean] with s hs
  change (∫ z, F (f (tape k l.val s),z) ∂pairLaw) = f s
  rw [show f (tape k l.val s) = f s from congrFun hf.2 s]
  exact hs

theorem Transition.score (h : Transition M N t F) (hf : Before l.val f)
    (hp : MeasurePreserving f (iid k) M.μ) :
    (∫ s, shock l s * move F l f s ∂iid k) = t := by
  rw [← h.cov,← Polarization.pull (hf.input hp) (g := fun z => z.2.1*F z)
    (measurable_snd.fst.mul h.law.measurable).aestronglyMeasurable]
  rfl

end RegularCapacity.Sampling
end

/-!
# The column martingale on a fixed product of Gaussian spaces
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}
variable {c : Vec k} {X : ℕ → Input k → ℝ} {V : Fin k → Input k → ℝ}

def evolve (F : Fin k → Update) : ℕ → Input k → ℝ
  | 0 => fun _ => 0
  | i+1 => if hi : i < k then move (F ⟨i,hi⟩) ⟨i,hi⟩ (evolve F i) else evolve F i

theorem evolve_next (F : Fin k → Update) (l : Fin k) :
    evolve F (l.val+1) = move (F l) l (evolve F l.val) := by
  rw [evolve,dite_eq_left l.isLt]

structure Chain (P : Path) (δ : ℝ) (c : Vec k) (X : ℕ → Input k → ℝ) : Prop where
  start : X 0 = fun _ => 0
  before : ∀ i, i ≤ k → Before i (X i)
  law : ∀ i, i ≤ k → MeasurePreserving (X i) (iid k) (marginal P δ i).μ
  past : ∀ i, i < k → (iid k)[X (i+1) | Bridge.sees (tape k i)] =ᵐ[iid k] X i
  score : ∀ l : Fin k, (∫ s, shock l s * X (l.val+1) s ∂iid k) = c l

theorem chain (hp : Full P) (hd : Uniform δ k)
    (hc : ∀ l : Fin k, c l ∈ Icc 0 (√(cell P δ l.val))) :
    ∃ X, Chain P δ c X := by
  choose F hF using fun l : Fin k => update hp hd l.isLt (hc l)
  have he (i : ℕ) (hi : i ≤ k) : Before i (evolve F i) ∧
      MeasurePreserving (evolve F i) (iid k) (marginal P δ i).μ := by
    induction i with
    | zero =>
      simp only [evolve]
      refine ⟨⟨measurable_const,rfl⟩,measurable_const,?_⟩
      simp [marginal,tick,Start.dirac hp.2]
    | succ i ih =>
      obtain ⟨hm,hl⟩ := ih (Nat.le_of_lt hi)
      let l : Fin k := ⟨i,hi⟩
      rw [show evolve F (i+1) = _ from evolve_next F l]
      exact ⟨(hF l).before hm,(hF l).next hm hl⟩
  refine ⟨evolve F,⟨rfl,fun i hi => (he i hi).1,fun i hi => (he i hi).2,?_,?_⟩⟩
  · intro i hi
    let l : Fin k := ⟨i,hi⟩
    rw [show evolve F (i+1) = _ from evolve_next F l]
    exact (hF l).past (l := l) (he i hi.le).1 (he i hi.le).2
  intro l
  rw [evolve_next]
  exact (hF l).score (he l.val l.isLt.le).1 (he l.val l.isLt.le).2

end RegularCapacity.Sampling
end
