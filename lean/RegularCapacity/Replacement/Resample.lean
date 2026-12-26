import RegularCapacity.Replacement.Normal

/-!
# Replacing one entry of the innovation history by an independent copy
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

def insert (l : Fin k) (p : Rect k m × Vec m) := Function.update p.1 l p.2

theorem insert_law (l : Fin k) (m : ℕ) :
    MeasurePreserving (insert l) ((matrixLaw k m).prod (gauss m)) (matrixLaw k m) := by
  have hm : Measurable (insert l (m := m)) := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = l
    · subst j
      simp only [insert,Function.update_self];exact measurable_snd
    simp only [insert,Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro S hS
  let I := Finset.univ.erase l
  have he : insert l ⁻¹' (univ.pi S) = (I : Set (Fin k)).pi S ×ˢ S l := by
    ext p
    constructor
    · intro hp
      refine ⟨fun j hj => ?_,?_⟩
      · have hn := (Finset.mem_erase.mp hj).1
        simpa only [insert,Function.update_of_ne hn] using (hp j (mem_univ j))
      simpa only [insert,Function.update_self] using (hp l (mem_univ l))
    rintro ⟨hp,hq⟩ j _
    by_cases hj : j = l
    · subst j;simpa only [insert,Function.update_self] using hq
    simpa only [insert,Function.update_of_ne hj] using hp j
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS),he,Measure.prod_prod,
    matrixLaw,Measure.pi_pi_finset,mul_comm]
  exact Finset.mul_prod_erase _ (fun j => gauss m (S j)) (Finset.mem_univ l)

abbrev Tape (k m n : ℕ) := Rect k m × Rect k n
abbrev tapes (k m n : ℕ) := (matrixLaw k m).prod (matrixLaw k n)

def writeRow (l : Fin k) (p : Tape k m n × Vec m) : Tape k m n :=
  (Function.update p.1.1 l p.2,p.1.2)

def writeCol (l : Fin k) (p : Tape k m n × Vec n) : Tape k m n :=
  (p.1.1,Function.update p.1.2 l p.2)

theorem col_law (l : Fin k) (m n : ℕ) :
    MeasurePreserving (writeCol l) ((tapes k m n).prod (gauss n)) (tapes k m n) :=
  ((MeasurePreserving.id (matrixLaw k m)).prod (insert_law l n)).comp
    (measurePreserving_prodAssoc _ _ _)

theorem row_law (l : Fin k) (m n : ℕ) :
    MeasurePreserving (writeRow l) ((tapes k m n).prod (gauss m)) (tapes k m n) :=
  Measure.measurePreserving_swap.comp ((col_law l n m).comp
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)))

end RegularCapacity.Replacement
end

/-!
# Eliminating one replacement in expectations of past-measurable tests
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

variable {T W Z : Type*} [MeasurableSpace T] [MeasurableSpace W] [MeasurableSpace Z]
variable {μ : Measure T} {ν : Measure W} {σ : Measure Z}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

theorem pull_one {write : T × Z → T} (hw : MeasurePreserving write (μ.prod σ) μ)
    {step : T × W → W} (hs : Measurable step)
    (hl : ∀ t, MeasurePreserving (fun p : Z × W => step (write (t,p.1),p.2)) (σ.prod ν) ν)
    {g : T × W → ℝ≥0∞} (hg : Measurable g)
    (he : ∀ t z w, g (write (t,z),w) = g (t,w)) :
    (∫⁻ p, g (p.1,step p) ∂μ.prod ν) = ∫⁻ p, g p ∂μ.prod ν := by
  let a := measurePreserving_prodAssoc μ σ ν
  have hp := (hw.prod (MeasurePreserving.id ν)).comp a.symm
  have h : Measurable (fun p : T × W => g (p.1,step p)) :=
    hg.comp (measurable_fst.prodMk hs)
  have h' := h.comp hp.measurable
  erw [← hp.lintegral_comp h,lintegral_prod _ h'.aemeasurable,lintegral_prod _ hg.aemeasurable]
  apply lintegral_congr
  intro t
  change (∫⁻ p, g (write (t,p.1),step (write (t,p.1),p.2)) ∂σ.prod ν) = _
  simp_rw [he]
  exact (hl t).lintegral_comp (hg.comp measurable_prodMk_left)

end RegularCapacity.Replacement
end

/-!
# The two observation times within one alternating step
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

abbrev Sample (k m n : ℕ) := Tape k m n × Rect m n
abbrev source (k m n : ℕ) := (tapes k m n).prod (matrixLaw m n)

structure Known (i j : ℕ) (f : Tape k m n → B) : Prop where
  measurable : Measurable f
  row : ∀ l : Fin k, i ≤ l.val → ∀ t z, f (writeRow l (t,z)) = f t
  col : ∀ l : Fin k, j ≤ l.val → ∀ t z, f (writeCol l (t,z)) = f t

structure Test (i j : ℕ) (g : Sample k m n → ℝ≥0∞) : Prop where
  measurable : Measurable g
  row : ∀ l : Fin k, i ≤ l.val → ∀ t z A, g (writeRow l (t,z),A) = g (t,A)
  col : ∀ l : Fin k, j ≤ l.val → ∀ t z A, g (writeCol l (t,z),A) = g (t,A)

def withRow (l : Fin k) (v : Tape k m n → Vec n) (p : Sample k m n) :=
  overwrite (v p.1) p.2 (p.1.1 l)

def withCol (l : Fin k) (u : Tape k m n → Vec m) (p : Sample k m n) :=
  overwriteT (u p.1) p.2 (p.1.2 l)

def pull (w : Sample k m n → Rect m n) (g : Sample k m n → ℝ≥0∞)
    (p : Sample k m n) := g (p.1,w p)

variable {g : Sample k m n → ℝ≥0∞} {H : Sample k m n → Rect m n}
  {x : Tape k m n → Vec m} {y : Tape k m n → Vec n}

theorem row_meas (l : Fin k) (hy : Measurable y) : Measurable (withRow l y) :=
  meas (hy.comp measurable_fst) measurable_snd
    ((measurable_pi_apply l).comp measurable_fst.fst)

theorem col_meas (l : Fin k) (hx : Measurable x) : Measurable (withCol l x) :=
  measT (hx.comp measurable_fst) measurable_snd
    ((measurable_pi_apply l).comp measurable_fst.snd)

theorem Test.pull_row (hg : Test l.val j g) (hy : Known l.val j y) :
    Test (l.val+1) j (pull (withRow l y) g) := by
  refine ⟨hg.measurable.comp (measurable_fst.prodMk (row_meas l hy.measurable)),?_,?_⟩
  · intro r hr t z A
    have hn : l ≠ r := Fin.ne_of_val_ne (Nat.ne_of_lt hr)
    unfold pull withRow
    rw [hg.row r (Nat.le_of_lt hr),hy.row r (Nat.le_of_lt hr)]
    simp only [writeRow,Function.update_of_ne hn]
  intro r hr t z A
  unfold pull withRow
  rw [hg.col r hr,hy.col r hr];rfl

theorem Test.pull_col (hg : Test i l.val g) (hx : Known i l.val x) :
    Test i (l.val+1) (pull (withCol l x) g) := by
  refine ⟨hg.measurable.comp (measurable_fst.prodMk (col_meas l hx.measurable)),?_,?_⟩
  · intro r hr t z A
    unfold pull withCol
    rw [hg.row r hr,hx.row r hr];rfl
  intro r hr t z A
  have hn : l ≠ r := Fin.ne_of_val_ne (Nat.ne_of_lt hr)
  unfold pull withCol
  rw [hg.col r (Nat.le_of_lt hr),hx.col r (Nat.le_of_lt hr)]
  simp only [writeCol,Function.update_of_ne hn]

end RegularCapacity.Replacement
end

/-!
# Conditional invariance as each row or column response is installed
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

theorem Test.row_eq (hg : Test l.val j g) (hy : Known l.val j y) :
    (∫⁻ p, pull (withRow l y) g p ∂source k m n) = ∫⁻ p, g p ∂source k m n := by
  refine pull_one (row_law l m n) (row_meas l hy.measurable) ?_ hg.measurable
    (hg.row l le_rfl)
  intro t
  have he : (fun p : Vec m × Rect m n => withRow l y (writeRow l (t,p.1),p.2)) =
      fun p => overwrite (y t) p.2 p.1 := by
    funext p
    rw [withRow,hy.row l le_rfl]
    simp only [writeRow,Function.update_self]
  rw [he]
  exact (overwrite_law _ _).comp Measure.measurePreserving_swap

theorem Test.col_eq (hg : Test i l.val g) (hx : Known i l.val x) :
    (∫⁻ p, pull (withCol l x) g p ∂source k m n) = ∫⁻ p, g p ∂source k m n := by
  refine pull_one (col_law l m n) (col_meas l hx.measurable) ?_ hg.measurable
    (hg.col l le_rfl)
  intro t
  have he : (fun p : Vec n × Rect m n => withCol l x (writeCol l (t,p.1),p.2)) =
      fun p => overwriteT (x t) p.2 p.1 := by
    funext p
    rw [withCol,hx.col l le_rfl]
    simp only [writeCol,Function.update_self]
  rw [he]
  exact (overwriteT_law _ _).comp Measure.measurePreserving_swap

structure Fresh (i j : ℕ) (H : Sample k m n → Rect m n) : Prop where
  measurable : Measurable H
  joint : ∀ g, Test i j g →
    (∫⁻ p, pull H g p ∂source k m n) = ∫⁻ p, g p ∂source k m n

def compose (w H : Sample k m n → Rect m n) (p : Sample k m n) := w (p.1,H p)

theorem Fresh.row (h : Fresh (l.val+1) j H) (hy : Known l.val j y) :
    Fresh l.val j (compose (withRow l y) H) := by
  refine ⟨(row_meas l hy.measurable).comp (measurable_fst.prodMk h.measurable),fun g hg => ?_⟩
  exact (h.joint _ (hg.pull_row hy)).trans (hg.row_eq hy)

theorem Fresh.col (h : Fresh i (l.val+1) H) (hx : Known i l.val x) :
    Fresh i l.val (compose (withCol l x) H) := by
  refine ⟨(col_meas l hx.measurable).comp (measurable_fst.prodMk h.measurable),fun g hg => ?_⟩
  exact (h.joint _ (hg.pull_col hx)).trans (hg.col_eq hx)

theorem Fresh.law (h : Fresh i j H) :
    MeasurePreserving H (source k m n) (matrixLaw m n) := by
  refine ⟨h.measurable,?_⟩
  ext S hS
  let g := S.indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable g := measurable_const.indicator hS
  have he : Test i j (fun p : Sample k m n => g p.2) :=
    ⟨hm.comp measurable_snd,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  have heq : (∫⁻ p, g (H p) ∂source k m n) = ∫⁻ A, g A ∂matrixLaw m n :=
    (h.joint _ he).trans (measurePreserving_snd.lintegral_comp hm)
  rw [← lintegral_map hm h.measurable] at heq
  simpa [g,lintegral_indicator hS] using heq

end RegularCapacity.Replacement
end
