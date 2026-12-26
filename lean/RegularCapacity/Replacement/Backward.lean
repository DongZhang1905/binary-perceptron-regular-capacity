import RegularCapacity.Replacement.Resample

/-!
# Constructing the coupled Gaussian design in reverse order
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {m n k : ℕ} {u v : Vec n}
variable {Ω : Type*} [MeasurableSpace Ω]
open scoped ENNReal
variable {i j : ℕ} {l : Fin k}
variable {B : Type*} [MeasurableSpace B]
variable {g : Sample k m n → ℝ≥0∞} {H : Sample k m n → Rect m n}
  {x : Tape k m n → Vec m} {y : Tape k m n → Vec n}
variable {U : Fin k → Tape k m n → Vec m} {V : Fin k → Tape k m n → Vec n}

structure Adapted (U : Fin k → Tape k m n → Vec m)
    (V : Fin k → Tape k m n → Vec n) : Prop where
  row : ∀ l, Known l.val l.val (U l)
  col : ∀ l, Known l.val (l.val+1) (V l)

def install (U : Fin k → Tape k m n → Vec m)
    (V : Fin k → Tape k m n → Vec n) (l : Fin k) (H : Sample k m n → Rect m n) :=
  compose (withCol l (U l)) (compose (withRow l (V l)) H)

def build (U : Fin k → Tape k m n → Vec m)
    (V : Fin k → Tape k m n → Vec n) (i : ℕ) : Sample k m n → Rect m n :=
  if hi : i < k then install U V ⟨i,hi⟩ (build U V (i+1)) else Prod.snd
termination_by k-i

theorem build_next (l : Fin k) :
    build U V l.val = install U V l (build U V (l.val+1)) := by
  rw [build,dite_eq_left l.isLt]

theorem build_end : build U V k = Prod.snd := by rw [build,dite_eq_right (lt_irrefl _)]

theorem Adapted.fresh (h : Adapted U V) (hi : i ≤ k) : Fresh i i (build U V i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [build_end]
    exact ⟨measurable_snd,fun _ _ => rfl⟩
  | of_succ i hi ih =>
    let l : Fin k := ⟨i,hi⟩
    rw [show build U V i = _ from build_next l]
    exact (ih.row (l := l) (h.col l)).col (l := l) (h.row l)

theorem Adapted.law (h : Adapted U V) :
    MeasurePreserving (build U V 0) (source k m n) (matrixLaw m n) :=
  (h.fresh (Nat.zero_le _)).law

end RegularCapacity.Replacement
end

/-!
# Reading the scalar controls coordinate by coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {m n k : ℕ} {u v : Vec n}
variable {Ω : Type*} [MeasurableSpace Ω]
open scoped ENNReal
variable {i j : ℕ} {l : Fin k}
variable {a b δ : ℝ} {c : Vec k} {U V : Fin k → Input k → ℝ} {f : Input k → ℝ}

abbrev Deck (k m : ℕ) := Fin m → Input k
abbrev deckLaw (k m : ℕ) := Measure.pi fun _ : Fin m => iid k

def gather (X e : Rect k m) : Deck k m := fun j => (flip X j,flip e j)

theorem gather_law (k m : ℕ) :
    MeasurePreserving (fun p => gather p.1 p.2)
      ((matrixLaw k m).prod (matrixLaw k m)) (deckLaw k m) :=
  (measurePreserving_arrowProdEquivProdArrow (Vec k) (Vec k) (Fin m)
    (fun _ => gauss k) (fun _ => gauss k)).symm.comp
      ((transposed k m).prod (transposed k m))

theorem gather_meas {x e : Ω → Rect k m} (hx : Measurable x) (he : Measurable e) :
    Measurable (fun ω => gather (x ω) (e ω)) :=
  (gather_law k m).measurable.comp (hx.prodMk he)

def coord (f : Input k → ℝ) (x : Deck k m) : Vec m := fun i => f (x i)

theorem coord_meas (hf : Measurable f) (m : ℕ) : Measurable (coord f (m := m)) :=
  Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)

theorem ignore (hf : Reads i f) (hl : i ≤ l.val) (x e : Rect k m) (z : Vec m) :
    coord f (gather (Function.update x l z) e) = coord f (gather x e) := by
  ext q
  refine hf.2 _ _ rfl fun j hj => ?_
  exact congrFun (Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt (hj.trans_le hl))) z x) q

def rows (a : ℝ) (U : Fin k → Input k → ℝ) (e : Tape k m n) (l : Fin k)
    (t : Tape k m n) : Vec m := (√a)⁻¹ • coord (U l) (gather t.1 e.1)

def cols (V : Fin k → Input k → ℝ) (e : Tape k m n) (l : Fin k)
    (t : Tape k m n) : Vec n := coord (V l) (gather t.2 e.2)

theorem rows_meas {e x : Ω → Tape k m n} (hU : Measurable (U l))
    (he : Measurable e) (hx : Measurable x) (a : ℝ) :
    Measurable (fun ω => rows a U (e ω) l (x ω)) :=
  ((coord_meas hU _).comp (gather_meas hx.fst he.fst)).const_smul (√a)⁻¹

theorem cols_meas {e x : Ω → Tape k m n} (hV : Measurable (V l))
    (he : Measurable e) (hx : Measurable x) :
    Measurable (fun ω => cols V (e ω) l (x ω)) :=
  (coord_meas hV _).comp (gather_meas hx.snd he.snd)

theorem adapted (hu : Rows a b δ c U) (hv : Cols δ c V) (e : Tape k m n) :
    Adapted (rows a U e) (cols V e) := by
  constructor
  · intro l
    refine ⟨rows_meas (hu.measurable l) measurable_const measurable_id _,?_,fun _ _ _ _ => rfl⟩
    intro r hr t z
    exact congrArg ((√a)⁻¹ • ·) (ignore (hu.reads l) hr t.1 e.1 z)
  intro l
  refine ⟨cols_meas (hv.measurable l) measurable_const measurable_id,fun _ _ _ _ => rfl,?_⟩
  intro r hr t z
  exact ignore (hv.reads l).reads hr t.2 e.2 z

end RegularCapacity.Replacement
end

/-!
# A coupling of ideal scalar samples with one independent Gaussian design and seed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {m n k : ℕ} {u v : Vec n}
variable {Ω : Type*} [MeasurableSpace Ω]
open scoped ENNReal
variable {i j : ℕ} {l : Fin k}
variable {a b δ : ℝ} {c : Vec k} {U V : Fin k → Input k → ℝ} {f : Input k → ℝ}

abbrev Draw (k m n : ℕ) := Tape k m n × Sample k m n
abbrev drawLaw (k m n : ℕ) := (tapes k m n).prod (source k m n)

def rowDeck (p : Draw k m n) := gather p.2.1.1 p.1.1
def colDeck (p : Draw k m n) := gather p.2.1.2 p.1.2

theorem rowDeck_law (k m n : ℕ) :
    MeasurePreserving rowDeck (drawLaw k m n) (deckLaw k m) := by
  have h₁ : MeasurePreserving Prod.fst (tapes k m n) (matrixLaw k m) := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.fst (source k m n) (tapes k m n) := measurePreserving_fst
  exact (gather_law k m).comp (Measure.measurePreserving_swap.comp (h₁.prod (h₁.comp h₂)))

theorem colDeck_law (k m n : ℕ) :
    MeasurePreserving colDeck (drawLaw k m n) (deckLaw k n) := by
  have h₁ : MeasurePreserving Prod.snd (tapes k m n) (matrixLaw k n) := measurePreserving_snd
  have h₂ : MeasurePreserving Prod.fst (source k m n) (tapes k m n) := measurePreserving_fst
  exact (gather_law k n).comp (Measure.measurePreserving_swap.comp (h₁.prod (h₁.comp h₂)))

def design (a : ℝ) (U V : Fin k → Input k → ℝ) (i : ℕ) (p : Draw k m n) :=
  build (rows a U p.1) (cols V p.1) i p.2

def left (a : ℝ) (U : Fin k → Input k → ℝ) (l : Fin k) (p : Draw k m n) :=
  rows a U p.1 l p.2.1

def right (V : Fin k → Input k → ℝ) (l : Fin k) (p : Draw k m n) :=
  cols V p.1 l p.2.1

theorem next (a : ℝ) (U V : Fin k → Input k → ℝ) (l : Fin k) (p : Draw k m n) :
    design a U V l.val p =
      overwriteT (left a U l p) (overwrite (right V l p)
        (design a U V (l.val+1) p) (p.2.1.1 l)) (p.2.1.2 l) := by
  unfold design
  rw [build_next]
  rfl

theorem design_meas (hu : Rows a b δ c U) (hv : Cols δ c V) (hi : i ≤ k) (m n : ℕ) :
    Measurable (design (m := m) (n := n) a U V i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    unfold design
    simp only [build_end]
    exact measurable_snd.snd
  | of_succ i hi ih =>
    let l : Fin k := ⟨i,hi⟩
    rw [show design a U V i (m := m) (n := n) =
      (fun p => overwriteT (left a U l p) (overwrite (right V l p)
        (design a U V (i+1) p) (p.2.1.1 l)) (p.2.1.2 l)) from funext (next a U V l)]
    refine measT (rows_meas (hu.measurable l) measurable_fst measurable_snd.fst a)
      (meas (cols_meas (hv.measurable l) measurable_fst measurable_snd.fst) ih ?_) ?_
    · exact (measurable_pi_apply l).comp measurable_snd.fst.fst
    exact (measurable_pi_apply l).comp measurable_snd.fst.snd

theorem joint (hu : Rows a b δ c U) (hv : Cols δ c V) (m n : ℕ) (hi : i ≤ k) :
    MeasurePreserving (fun p => (p.1,design a U V i p))
      (drawLaw k m n) ((tapes k m n).prod (matrixLaw m n)) :=
  (MeasurePreserving.id _).skew_product
    (g := fun e s => build (rows a U e) (cols V e) i s)
    (design_meas hu hv hi m n)
    (Eventually.of_forall fun e => ((adapted hu hv e).fresh hi).law.map_eq)

theorem design_law (hu : Rows a b δ c U) (hv : Cols δ c V) (m n : ℕ) (hi : i ≤ k) :
    MeasurePreserving (design a U V i) (drawLaw k m n) (matrixLaw m n) :=
  measurePreserving_snd.comp (joint hu hv m n hi)

end RegularCapacity.Replacement
end
