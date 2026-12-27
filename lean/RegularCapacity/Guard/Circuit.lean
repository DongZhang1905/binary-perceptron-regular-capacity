import RegularCapacity.Variation.Quadratic

/-!
# Rational circuits with bounded matrix operands
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Guard

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Empirical Replacement Variation
open scoped Real
variable {p q k i : ℕ} {s : Side} {P Q : Code k s} {a b δ ε : ℝ}
  {U V : Fin k → Input k → ℝ} {c : Vec k} {f g : Input k → ℝ}
  {x y : Family (width k s)}

def hinge (x : ℝ) := max x 0

def Near (g : ℝ → ℝ) := ∀ t, |g t - hinge t| ≤ 1

def compute (g : ℝ → ℝ) (e : Tape k p q) (A : Mat p q) :
    {s : Side} → Code k s → Vec (dim p q s)
  | _,.one => fun _ => 1
  | s,.aux j => seed e s j
  | _,.add f h => compute g e A f + compute g e A h
  | _,.scale r f => (r:ℝ) • compute g e A f
  | _,.pos f => g ∘ compute g e A f
  | _,.mul f => A *ᵥ compute g e A f
  | _,.trans f => Aᵀ *ᵥ compute g e A f

theorem compute_hinge (e : Tape k p q) (A : Mat p q) (P : Code k s) :
    compute hinge e A P = Readout.eval e A P := by
  induction P <;> simp_all only [compute,Readout.eval] ; rfl

def Capped (P : Code k s) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (p q : ℕ) (e : Tape k p q) (A : Mat p q) (g : ℝ → ℝ),
    Near g → ∀ j, |compute g e A P j| ≤ B

inductive Safe (k : ℕ) : {s : Side} → Code k s → Prop
  | one {s : Side} : Safe k (s := s) .one
  | aux {s : Side} (j : Fin k) : Safe k (s := s) (.aux j)
  | add {s : Side} {P Q : Code k s} : Safe k P → Safe k Q → Safe k (.add P Q)
  | scale {s : Side} (r : ℚ) {P : Code k s} : Safe k P → Safe k (.scale r P)
  | pos {s : Side} {P : Code k s} : Safe k P → Safe k (.pos P)
  | mul {P : Code k .col} : Safe k P → Capped P → Safe k (.mul P)
  | trans {P : Code k .row} : Safe k P → Capped P → Safe k (.trans P)

def clip (d : ℕ) (P : Code k s) : Code k s :=
  .add (.add (.pos (.add P (.scale d .one)))
             (.scale (-1) (.pos (.add P (.scale (-(d:ℚ)) .one)))))
    (.scale (-(d:ℚ)) .one)

theorem Safe.clip (h : Safe k P) (d : ℕ) : Safe k (Guard.clip d P) :=
  .add (.add (.pos (.add h (.scale _ .one)))
    (.scale _ (.pos (.add h (.scale _ .one))))) (.scale _ .one)

def bound (d : ℕ) (t : ℝ) := min (max t (-(d:ℝ))) (d:ℝ)

theorem hinge_clip (d : ℕ) (x : ℝ) : hinge (x+d) - hinge (x-d) - d = bound d x := by
  unfold hinge bound
  rcases le_total x (-(d:ℝ)) with h|h
  · rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right h,
      min_eq_left (by linarith)]
    ring
  rcases le_total x (d:ℝ) with h'|h'
  · rw [max_eq_left (by linarith),max_eq_right (by linarith),max_eq_left h,min_eq_left h']
    ring
  rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left h,min_eq_right h']
  ring

theorem bound_abs (d : ℕ) (x : ℝ) : |bound d x| ≤ d :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

theorem compute_clip (d : ℕ) (e : Tape k p q) (A : Mat p q) (P : Code k s)
    (g : ℝ → ℝ) (i : Fin (dim p q s)) :
    compute g e A (clip d P) i =
      g (compute g e A P i + d) - g (compute g e A P i - d) - d := by
  simp [clip,compute,sub_eq_add_neg]

theorem capped_clip (d : ℕ) (P : Code k s) : Capped (clip d P) := by
  refine ⟨d+2,by positivity,fun p q e A g hg i => ?_⟩
  rw [compute_clip]
  let x := compute g e A P i
  have ht := abs_le.mp (bound_abs d x)
  rw [← hinge_clip] at ht
  have h₁ := abs_le.mp (hg (x+d))
  have h₂ := abs_le.mp (hg (x-d))
  change |g (x+d)-g (x-d)-d| ≤ _
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,h₁.1,h₁.2,h₂.1,h₂.2]

theorem eval_clip (d : ℕ) (e : Tape k p q) (A : Mat p q) (P : Code k s)
    (i : Fin (dim p q s)) :
    Readout.eval e A (clip d P) i = bound d (Readout.eval e A P i) := by
  rw [← compute_hinge,compute_clip,hinge_clip,compute_hinge]

end RegularCapacity.Guard
end
