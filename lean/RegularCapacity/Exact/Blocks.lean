import RegularCapacity.Register.Digit

/-!
# Finite rational arrays and their interpretations
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}

abbrev V (q : ℕ) := Fin q → ℚ
abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℚ
abbrev TapeQ (k p q : ℕ) := Mat k p × Mat k q

abbrev Block (q : ℕ) := Vector ℚ q
@[noinline] def fetch (s : Block q) : V q := fun i => s[i.val]

theorem fetch_ofFn (x : V q) : fetch (Vector.ofFn x) = x := by
  funext i;simp [fetch]

def settle {σ : Type} [DecidableEq σ] (f : σ → σ) : ℕ → σ → σ
  | 0,x => x
  | n+1,x =>
    let y := f x
    if y = x then x else settle f n y

theorem settle_eq {σ : Type} [DecidableEq σ] (f : σ → σ) (n : ℕ) (x : σ) :
    settle f n x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [settle]
    split
    next h => exact (Function.iterate_fixed h _).symm
    rw [ih,Function.iterate_succ_apply]

def repeatVec (f : V q → V q) (n : ℕ) (x : V q) :=
  fetch (settle (fun s => Vector.ofFn (f (fetch s))) n (Vector.ofFn x))

theorem repeatVec_eq (f : V q → V q) (n : ℕ) (x : V q) :
    repeatVec f n x = f^[n] x := by
  have hf : Function.Semiconj fetch (fun s => Vector.ofFn (f (fetch s))) f :=
    fun _ => fetch_ofFn _
  rw [repeatVec,settle_eq,hf.iterate_right n _,fetch_ofFn]

abbrev Rows (p q : ℕ) := Vector (Block q) p
def store (A : Mat p q) : Rows p q := Vector.ofFn fun i => Vector.ofFn (A i)
@[noinline] def load (s : Rows p q) : Mat p q := of fun i => fetch (s[i.val])

theorem load_store (A : Mat p q) : load (store A) = A := by
  ext i j;simp [load,store,fetch]

@[noinline] def save (x : V q) : V q := fetch (Vector.ofFn x)
@[noinline] def cache (A : Mat p q) : Mat p q := load (store A)

theorem save_eq (x : V q) : save x = x := fetch_ofFn _
theorem cache_eq (A : Mat p q) : cache A = A := load_store _

noncomputable def real (x : V q) : Vec q := fun i => (x i:ℝ)
noncomputable def matrix (A : Mat p q) : Extension.Mat p q := of fun i => real (A i)
noncomputable def tape (e : TapeQ k p q) : Tape k p q :=
  (fun i => real (e.1 i),fun i => real (e.2 i))

theorem real_apply (x : V q) (i : Fin q) : real x i = (x i:ℝ) := rfl

theorem matrix_apply (A : Mat p q) (i : Fin p) (j : Fin q) : matrix A i j = (A i j:ℝ) := rfl

theorem matrix_row (A : Mat p q) (i : Fin p) : matrix A i = real (A i) := rfl

theorem matrix_trans (A : Mat p q) : matrix Aᵀ = (matrix A)ᵀ := rfl

end RegularCapacity.Exact
end

/-!
# Compatibility of rational scalar and matrix arithmetic
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}

theorem real_one : real (1 : V q) = 1 := by funext i;simp [real]
theorem real_zero : real (0 : V q) = 0 := by funext i;simp [real]

theorem real_add (x y : V q) : real (x+y) = real x + real y := by
  funext i;simp [real]

theorem real_sub (x y : V q) : real (x-y) = real x - real y := by
  funext i;simp [real]

theorem real_neg (x : V q) : real (-x) = -real x := by
  funext i;simp [real]

theorem real_scale (a : ℚ) (x : V q) : real (a • x) = (a:ℝ) • real x := by
  funext i;simp [real]

theorem dot (x y : V q) : ((x ⬝ᵥ y:ℚ):ℝ) = real x ⬝ᵥ real y := by
  simp [dotProduct,real]

theorem mv (A : Mat p q) (x : V q) : real (A *ᵥ x) = matrix A *ᵥ real x :=
  funext fun i => dot (A i) x

def signs (x : V q) : V q := save (fun i => if 0 ≤ x i then 1 else -1)

theorem real_signs (x : V q) : real (signs x) = Readout.sign (real x) := by
  funext i
  by_cases h : 0 ≤ x i <;> simp [signs,save_eq,real,Readout.sign,h]

def positive (x : V q) : V q := save fun i => max (x i) 0

theorem real_pos (x : V q) : real (positive x) = relu (real x) := by
  funext i
  simp [positive,save_eq,real,relu]

def normSq (x : V q) := x ⬝ᵥ x
theorem normSq_eq (x : V q) : (normSq x:ℝ) = energy (real x) := by
  rw [energy_dot,normSq,dot]

end RegularCapacity.Exact
end

/-!
# Executable fixed vector programs
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}

def seedQ (e : TapeQ k p q) : (s : Side) → Fin k → V (dim p q s)
  | .row => fun i => e.1 i
  | .col => fun i => e.2 i

def code (e : TapeQ k p q) (A : Mat p q) : {s : Side} → Code k s → V (dim p q s)
  | _,.one => 1
  | _,.aux i => seedQ e _ i
  | _,.add a b => save (code e A a + code e A b)
  | _,.scale r a => save (r • code e A a)
  | _,.pos a => positive (code e A a)
  | _,.mul a => save (A *ᵥ code e A a)
  | _,.trans a => save (Aᵀ *ᵥ code e A a)

theorem code_eq (e : TapeQ k p q) (A : Mat p q) {s : Side} (P : Code k s) :
    real (code e A P) = eval (tape e) (matrix A) P := by
  induction P with
  | one => exact real_one
  | @aux s i => cases s <;> rfl
  | add a b ha hb => rw [code,save_eq,real_add,ha,hb];rfl
  | scale r a ha => rw [code,save_eq,real_scale,ha];rfl
  | pos a ha => rw [code,real_pos,ha];rfl
  | mul a ha => rw [code,save_eq];erw [mv,ha];rfl
  | trans a ha => rw [code,save_eq];erw [mv,ha];rfl

def fromAnswers (Y : Answers p q) : Mat p q :=
  let u := Nat.sqrt (q^13)
  cache (of fun i j => ((if |Y i j| ≤ (q:ℤ)^8+1 then Y i j else 0 : ℤ):ℚ)/u)

theorem from_eq (Y : Answers p q) : matrix (fromAnswers Y) = observed Y := by
  ext i j
  rw [fromAnswers,cache_eq,matrix_apply]
  by_cases h : |Y i j| ≤ (q:ℤ)^8+1 <;> simp [observed,clamp,denom,h]

def discretize (D : ℕ) (A : Mat p q) : Mat p q :=
  cache (of fun i j => (⌊A i j*D⌋:ℚ)/D)

theorem discretize_eq (D : ℕ) (A : Mat p q) :
    matrix (discretize D A) = Repair.rounded D (matrix A) := by
  ext i j
  rw [discretize,cache_eq,matrix_apply,of_apply,Repair.rounded,of_apply,Repair.roundDown,matrix_apply]
  rw [← Rat.cast_natCast (α := ℝ) D,← Rat.cast_mul,Rat.floor_cast]
  push_cast;rfl

end RegularCapacity.Exact
end

/-!
# Executable correction and descent tests
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}

def mix (θ : ℚ) (x y : V q) := save ((1-θ) • x + θ • y)

theorem mix_eq (θ : ℚ) (x y : V q) :
    real (mix θ x y) = Repair.mix θ (real x) (real y) := by
  simp only [mix,save_eq,real_add,real_scale,Rat.cast_sub,Rat.cast_one,Repair.mix]

def step (A : Mat p q) (v : V q) (b θ α δ : ℚ) (y : V q) : V q :=
  let u := save (A *ᵥ mix θ v y)
  let r := positive (fun i => b-u i)
  if normSq r < δ^2 then y else mix α y (signs (Aᵀ *ᵥ r))

theorem short_eq (b : ℚ) (A : Mat p q) (x : V q) :
    real (positive fun i => b - (A *ᵥ x) i) = Repair.short (matrix A) b (real x) := by
  rw [real_pos,Repair.short,← mv]
  funext i
  simp [relu,Empirical.deficit,real]

theorem step_eq (A : Mat p q) (v : V q) (b θ α δ : ℚ) (y : V q) :
    real (step A v b θ α δ y) =
      Repair.next (matrix A) (real v) b θ α δ (real y) := by
  let r := positive (fun i => b - (A *ᵥ mix θ v y) i)
  have he : real r = Repair.short (matrix A) b (Repair.mix θ (real v) (real y)) := by
    rw [← mix_eq];exact short_eq _ _ _
  have hh : normSq r < δ^2 ↔ Repair.objective (matrix A) (real v) b θ (real y) < (δ:ℝ)^2 := by
    rw [← Rat.cast_lt (K := ℝ),Rat.cast_pow,normSq_eq,he];rfl
  simp only [step,save_eq,Repair.next,← hh]
  by_cases h : normSq r < δ^2
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h,mix_eq,real_signs,mv,matrix_trans,he]
  rfl

def correct (A : Mat p q) (v : V q) (b θ α δ : ℚ) (n : ℕ) :=
  mix θ v (repeatVec (step A v b θ α δ) n v)

theorem repeat_eq (A : Mat p q) (v : V q) (b θ α δ : ℚ) (n : ℕ) :
    real ((step A v b θ α δ)^[n] v) =
      Repair.iterate (matrix A) (real v) b θ α δ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_eq,ih,Repair.iterate]

def shift (r H W J : ℕ) (A : Mat p q) (v : V q) :=
  correct A v (4/r) (1/H) (1/(W*q)) (1/r) (J*q^2)

theorem shift_eq (r H W J : ℕ) (A : Mat p q) (v : V q) :
    real (shift r H W J A v) = Precision.shift r H W J (matrix A) (real v) := by
  rw [shift,correct,mix_eq,repeatVec_eq,repeat_eq]
  push_cast
  rfl

end RegularCapacity.Exact
end
