import RegularCapacity.Readout.Lattice

/-!
# Fixed rational programs with no access to the latent innovations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}

inductive Side
  | row
  | col

def dim (p q : ℕ) : Side → ℕ
  | .row => p
  | .col => q

def seed (e : Tape k p q) : (s : Side) → Fin k → Vec (dim p q s)
  | .row => e.1
  | .col => e.2

def relu (x : Vec p) : Vec p := fun i => max (x i) 0

inductive Code (k : ℕ) : Side → Type
  | one {s} : Code k s
  | aux {s} (j : Fin k) : Code k s
  | add {s} : Code k s → Code k s → Code k s
  | scale {s} : ℚ → Code k s → Code k s
  | pos {s} : Code k s → Code k s
  | mul : Code k .col → Code k .row
  | trans : Code k .row → Code k .col

variable {s : Side}

def eval (e : Tape k p q) (A : Matrix (Fin p) (Fin q) ℝ) :
    {s : Side} → Code k s → Vec (dim p q s)
  | _,.one => fun _ => 1
  | s,.aux j => seed e s j
  | _,.add f g => eval e A f + eval e A g
  | _,.scale r f => (r:ℝ) • eval e A f
  | _,.pos f => relu (eval e A f)
  | _,.mul f => A *ᵥ eval e A f
  | _,.trans f => Aᵀ *ᵥ eval e A f

abbrev width (k : ℕ) (s : Side) (w : World k) := dim (m w) (n w) s

def run (a : ℝ) (U V : Fin k → Input k → ℝ) (P : Code k s) : Family (width k s) :=
  fun w => eval w.2.1 (scaled (size w) (initial a U V w)) P

def constant (k : ℕ) (s : Side) (t : ℝ) : Family (width k s) := fun _ _ => t
def aux (s : Side) (j : Fin k) : Family (width k s) := fun w => seed w.2.1 s j

structure Accessible (a : ℝ) (U V : Fin k → Input k → ℝ) {s : Side}
    (x : Family (width k s)) : Prop where
  bounded : Bdd a x
  approx : ∀ ε > 0, ∃ P : Code k s, ∀ᶠ w in atLoad k a, mag (run a U V P - x) w < ε

end RegularCapacity.Readout
end

/-!
# Approximability at fixed tolerance: stability and addition
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

theorem Accessible.exact (P : Code k s) (h : Bdd a (run a U V P)) :
    Accessible a U V (run a U V P) := by
  refine ⟨h,fun ε he => ⟨P,Eventually.of_forall fun w => ?_⟩⟩
  simpa [mag] using he

theorem Accessible.limit (hx : Bdd a x) (h : ∀ ε > 0, ∃ y : Family (width k s),
    Accessible a U V y ∧ ∀ᶠ w in atLoad k a, mag (y-x) w < ε) :
    Accessible a U V x := by
  refine ⟨hx,fun ε he => ?_⟩
  obtain ⟨y,hy,he'⟩ := h (ε/2) (half_pos he)
  obtain ⟨P,hP⟩ := hy.approx (ε/2) (half_pos he)
  refine ⟨P,?_⟩
  filter_upwards [hP,he'] with w hw hw'
  rw [show run a U V P-x = (run a U V P-y)+(y-x) by abel]
  exact (rms_add _ _ _).trans_lt ((add_lt_add hw hw').trans_eq (add_halves _))

theorem Accessible.close (hx : Accessible a U V x) (he : Close a y x) :
    Accessible a U V y := by
  have hh := he.symm
  unfold Close Empirical.Small at hh
  apply Accessible.limit (x := y) (s := s) (he.bdd hx.bounded)
  intro ε h
  refine ⟨x,hx,?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds h)] with w hw
  exact hw

theorem Accessible.add (hx : Accessible a U V x) (hy : Accessible a U V y) :
    Accessible a U V (x+y) := by
  refine ⟨hx.bounded.add hy.bounded,fun ε he => ?_⟩
  obtain ⟨P,hP⟩ := hx.approx _ (half_pos he)
  obtain ⟨Q,hQ⟩ := hy.approx _ (half_pos he)
  refine ⟨.add P Q,?_⟩
  filter_upwards [hP,hQ] with w hw hw'
  have heq : run a U V (.add P Q)-(x+y) = (run a U V P-x)+(run a U V Q-y) := by
    change run a U V P + run a U V Q - _ = _
    abel
  rw [heq]
  exact (rms_add _ _ _).trans_lt ((add_lt_add hw hw').trans_eq (add_halves _))

theorem budget {L t : ℝ} (hl : 0 ≤ L) (he : 0 < ε) (ht : t < ε/(L+1)) :
    L*t < ε := by
  have hv := mul_le_mul_of_nonneg_left ht.le hl
  refine hv.trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

end RegularCapacity.Readout
end

/-!
# Every real coefficient can be fixed to a rational at the requested tolerance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

theorem Accessible.scale (hx : Accessible a U V x) (r : ℚ) :
    Accessible a U V ((r:ℝ) • x) := by
  refine ⟨hx.bounded.smul (r:ℝ),fun ε he => ?_⟩
  obtain ⟨P,hP⟩ := hx.approx (ε/(|(r:ℝ)|+1)) (by positivity)
  refine ⟨.scale r P,?_⟩
  filter_upwards [hP] with w hw
  change mag ((r:ℝ) • run a U V P - (r:ℝ) • x) w < _
  rw [← smul_sub,mag,Pi.smul_apply,rms_smul]
  exact budget (abs_nonneg _) he hw

theorem Accessible.smul (hx : Accessible a U V x) (t : ℝ) :
    Accessible a U V (t • x) := by
  obtain ⟨C,hC,hx'⟩ := hx.bounded
  apply Accessible.limit (s := s) (x := t • x) (hx.bounded.smul t)
  intro ε he
  obtain ⟨r,hr,hl⟩ := exists_rat_btwn
    (show t < t+ε/(C+1) by exact lt_add_of_pos_right _ (by positivity))
  refine ⟨_,hx.scale r,?_⟩
  filter_upwards [hx'] with w hw
  rw [← sub_smul,mag,Pi.smul_apply,rms_smul,mul_comm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  exact budget hC he (by rw [abs_of_pos (sub_pos.mpr hr)];linarith)

theorem Accessible.sub (hx : Accessible a U V x) (hy : Accessible a U V y) :
    Accessible a U V (x-y) := by
  rw [sub_eq_add_neg]
  have hn := hy.smul (-1)
  rw [neg_one_smul] at hn
  exact hx.add hn

theorem Accessible.zero (hx : Accessible a U V x) : Accessible a U V (0 : Family (width k s)) := by
  have hz := hx.smul 0
  rw [zero_smul] at hz
  exact hz

end RegularCapacity.Readout
end

/-!
# Coordinatewise operations and the allowed matrix products
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

theorem rms_relu (N : ℝ) (x y : Vec p) :
    rms N (relu x-relu y) ≤ rms N (x-y) := by
  have he (z : Vec p) : Empirical.deficit 0 (-z) = relu z := by ext i;simp [Empirical.deficit,relu]
  have hh := deficit_lip 0 (-x) (-y) N
  rw [he,he,neg_sub_neg,← neg_sub x,rms_neg] at hh
  exact hh

def plus {d : World k → ℕ} (x : Family d) (w : World k) := relu (x w)

theorem Accessible.pos (hx : Accessible a U V x) :
    Accessible a U V (plus x) := by
  refine ⟨?_,fun ε he => ?_⟩
  · obtain ⟨C,hC,hx'⟩ := hx.bounded
    refine ⟨C,hC,hx'.mono fun w hw => ?_⟩
    have h := rms_relu (size w) (x w) 0
    rw [show relu (0 : Vec (width k s w)) = 0 by ext;simp [relu],sub_zero,sub_zero] at h
    exact h.trans hw
  obtain ⟨P,hP⟩ := hx.approx _ he
  refine ⟨.pos P,?_⟩
  filter_upwards [hP] with w hw
  exact (rms_relu (size w) (run a U V P w) (x w)).trans_lt hw

theorem Accessible.maximum (hx : Accessible a U V x) (hy : Accessible a U V y) :
    Accessible a U V (fun w j => max (x w j) (y w j)) := by
  have he : (fun w j => max (x w j) (y w j)) = plus (x-y) + y := by
    ext w j
    simp only [plus,relu,Pi.add_apply,Pi.sub_apply,← max_add_add_right,sub_add_cancel,zero_add]
  rw [he]
  exact (hx.sub hy).pos.add hy

theorem Accessible.minimum (hx : Accessible a U V x) (hy : Accessible a U V y) :
    Accessible a U V (fun w j => min (x w j) (y w j)) := by
  have he : (fun w j => min (x w j) (y w j)) = x - plus (x-y) := by
    ext w j
    simp only [plus,relu,Pi.sub_apply,← min_sub_sub_left,sub_sub_cancel,sub_zero,min_comm]
  rw [he]
  exact hx.sub (hx.sub hy).pos

theorem Accessible.action {x : Family (width k .col)}
    (hA : Limited a (initial a U V)) (hx : Accessible a U V (s := .col) x) :
    Accessible a U V (s := .row) (applyMat (initial a U V) x) := by
  refine ⟨hA.bdd hx.bounded,fun ε he => ?_⟩
  obtain ⟨K,hK,h⟩ := hA
  obtain ⟨P,hP⟩ := hx.approx (ε/(√K+1)) (by positivity)
  refine ⟨.mul P,?_⟩
  filter_upwards [h,hP] with w hw hp
  have hh := rms_act hw hK ((run a U V P - x) w)
  simp only [Replacement.act,Pi.sub_apply] at hh
  erw [mulVec_sub] at hh
  exact hh.trans_lt (budget (Real.sqrt_nonneg K) he hp)

theorem Accessible.transpose {x : Family (width k .row)}
    (hA : Limited a (initial a U V)) (hx : Accessible a U V (s := .row) x) :
    Accessible a U V (s := .col) (applyMat (adj (initial a U V)) x) := by
  refine ⟨hA.adj.bdd hx.bounded,fun ε he => ?_⟩
  obtain ⟨K,hK,h⟩ := hA.adj
  obtain ⟨P,hP⟩ := hx.approx (ε/(√K+1)) (by positivity)
  refine ⟨.trans P,?_⟩
  filter_upwards [h,hP] with w hw hp
  have hh := rms_act hw hK ((run a U V P - x) w)
  simp only [Replacement.act,Pi.sub_apply] at hh
  erw [mulVec_sub] at hh
  exact hh.trans_lt (budget (Real.sqrt_nonneg K) he hp)

end RegularCapacity.Readout
end
