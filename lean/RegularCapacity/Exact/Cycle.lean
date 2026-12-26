import RegularCapacity.Exact.Projection

/-!
# Exact updates with stored vector states and early stopping
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

abbrev State (p q : ℕ) := Block q × Block p

def start (z : V q) : State p q := (Vector.ofFn z,Vector.ofFn (fun _ => 1))
noncomputable def model (s : State p q) : Vec q × Vec p :=
  (real (fetch s.1),real (fetch s.2))

theorem start_eq (z : V q) : model (start (p := p) z) = (real z,1) := by
  simp only [start,model,fetch_ofFn]
  exact Prod.ext rfl real_one

def more (h K : ℚ) (s : State p q) : Bool :=
  decide (K/4 < ((active h (fetch s.1)).card:ℚ))

def move (A : Mat p q) (u z : V q) (h η β M D : ℚ) (s : State p q) : State p q :=
  let x := fetch s.1
  let w := fetch s.2
  let v := Vector.ofFn (choose A u (active h x) (protect A z x D) w η β M x)
  (Vector.ofFn (x + h • fetch v),Vector.ofFn (adjust A η h w (fetch v)))

theorem move_eq (A : Mat p q) (u z : V q) (h K η β M D : ℚ) (s : State p q) :
    model (if more h K s then move A u z h η β M D s else s) =
      Color.advance (matrix A) (real u) (real z) h K η β M D (model s) := by
  have hh : more h K s = true ↔ (K:ℝ)/4 <
      ((Color.active h (model s).1).card:ℝ) := by
    rw [more,decide_eq_true_eq,← Rat.cast_lt (K := ℝ),Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_natCast,active_eq];rfl
  rw [Color.advance]
  simp only [hh,apply_ite model]
  split
  · simp only [move,model,fetch_ofFn,real_add,real_scale,adjust_eq,choose_eq,active_eq,
      protect_eq,Color.tick]
  rfl

def untilDone {σ : Type} (go : σ → Bool) (update : σ → σ) : ℕ → σ → σ
  | 0,s => s
  | n+1,s => if go s then untilDone go update n (update s) else s

theorem untilDone_eq {σ : Type} (go : σ → Bool) (f : σ → σ) (n : ℕ) (s : σ) :
    untilDone go f n s = (fun v => if go v then f v else v)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [untilDone,Function.iterate_succ_apply]
    split
    · exact ih _
    next h =>
      exact (Function.iterate_fixed (f := fun v => if go v then f v else v) (show (if go s then f s else s) = s by
        rw [ite_eq_right h]) n).symm

end RegularCapacity.Exact
end

/-!
# Executable stages and their correspondence for every rational input
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

def inner (A : Mat p q) (u z : V q) (h K η β M D : ℚ) (n : ℕ) :=
  untilDone (more h K) (move A u z h η β M D) n (start z)

theorem inner_eq (A : Mat p q) (u z : V q) (h K η β M D : ℚ) (n : ℕ) :
    model (inner A u z h K η β M D n) =
      Color.run (matrix A) (real u) (real z) h K η β M D n := by
  have hr : Function.Semiconj model
      (fun s => if more h K s then move A u z h η β M D s else s)
      (Color.advance (matrix A) (real u) (real z) h K η β M D) := move_eq _ _ _ _ _ _ _ _ _
  rw [inner,untilDone_eq,hr.iterate_right n (start z),start_eq]
  rfl

def stage (A : Mat p q) (u : V q) (b c : ℚ) (d j : ℕ) (z : V q) : Block q :=
  let η := 2^max j d/c
  let β := 16*(j+1:ℚ)*4^max j d/q
  let D := (16+32*b+4)*(j+1:ℚ)/η
  (inner A u z (1/q) (q/4^j) η β (b*q) D (33*q^3)).1

theorem stage_eq (A : Mat p q) (u : V q) (b c : ℚ) (d j : ℕ) (z : V q) :
    real (fetch (stage A u b c d j z)) =
      Color.stage (matrix A) (real u) b c d j (real z) := by
  let η := (2:ℚ)^max j d/c
  let β := 16*(j+1:ℚ)*4^max j d/q
  let D := (16+32*b+4)*(j+1:ℚ)/η
  have he := congrArg Prod.fst (inner_eq A u z (1/q) (q/4^j) η β (b*q) D (33*q^3))
  dsimp only [D,η,β] at he
  push_cast at he
  exact he

def walk (A : Mat p q) (u : V q) (b c : ℚ) (d : ℕ) : ℕ → Block q
  | 0 => Vector.ofFn u
  | j+1 =>
    let z := walk A u b c d j
    if 32 ≤ (q:ℚ)/4^j then stage A u b c d j (fetch z) else z

theorem walk_eq (A : Mat p q) (u : V q) (b c : ℚ) (d j : ℕ) :
    real (fetch (walk A u b c d j)) = Color.walk (matrix A) (real u) b c d j := by
  induction j with
  | zero => rw [walk,fetch_ofFn];rfl
  | succ j ih =>
    have hh : 32 ≤ (q:ℚ)/4^j ↔ 32 ≤ Color.width q j := by
      rw [← Rat.cast_le (K := ℝ),Color.width]
      push_cast;rfl
    simp only [walk,Color.walk,hh]
    split
    · rw [stage_eq,ih]
    exact ih

end RegularCapacity.Exact
end

/-!
# A finite vector for the hard-coded rational table
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

def index : {m : ℕ} → Bits.Word m → Fin (2^m)
  | 0,_ => ⟨0,by norm_num⟩
  | m+1,w =>
    let j := index (fun i : Fin m => w i.succ)
    ⟨2*j.val + (if w 0 then 1 else 0),by
      rw [pow_succ]
      have hi := j.isLt
      split <;> omega⟩

theorem index_inj (m : ℕ) : Function.Injective (@index m) := by
  induction m with
  | zero => intro x y _;funext i;exact Fin.elim0 i
  | succ m ih =>
    intro x y he
    have h := congrArg Fin.val he
    simp only [index] at h
    let i := index (fun j : Fin m => x j.succ)
    let k := index (fun j : Fin m => y j.succ)
    change 2*i.val+(if x 0 then 1 else 0) = 2*k.val+(if y 0 then 1 else 0) at h
    have hm : x 0 = y 0 ∧ i.val = k.val := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at h ⊢ <;> omega
    have ht := ih (show index (fun j : Fin m => x j.succ) = index (fun j => y j.succ)
      from Fin.ext hm.2)
    funext j
    exact Fin.cases hm.1 (fun l => congrFun ht l) j

abbrev Table (m : ℕ) := Vector ℚ (2^m)
def read (t : Table m) (w : Bits.Word m) := t[(index w).val]

theorem freeze (T : Bits.Table m) :
    ∃ t : Table m, ∀ w, read t w = T (Bits.number m w) := by
  let f := Function.extend (@index m) (fun w => T (Bits.number m w)) (fun _ => 0)
  refine ⟨Vector.ofFn f,fun w => ?_⟩
  simp [read,f,(index_inj m).extend_apply]

def decode (t : Table m) (ω : Bits.Coins m k p q) : TapeQ k p q :=
  (cache (of fun i j => read t (ω.1 i j)),cache (of fun i j => read t (ω.2 i j)))

theorem decode_eq {T : Bits.Table m} {t : Table m}
    (ht : ∀ w, read t w = T (Bits.number m w)) (ω : Bits.Coins m k p q) :
    tape (decode t ω) = Bits.tape T ω := by
  simp only [decode,cache_eq,tape,ht,Bits.tape]
  rfl

end RegularCapacity.Exact
end

/-!
# Materializing the correction output before its next use
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

def mixBlock (θ : ℚ) (x y : V q) : Block q :=
  Vector.ofFn fun i => (1-θ)*x i + θ*y i

theorem mixBlock_eq (θ : ℚ) (x y : V q) : fetch (mixBlock θ x y) = mix θ x y := by
  rw [mixBlock,fetch_ofFn,mix,save_eq];rfl

def stepBlock (A : Mat p q) (v : V q) (b θ α δ : ℚ) (y : Block q) : Block q :=
  let z := mixBlock θ v (fetch y)
  let f := Vector.ofFn (A *ᵥ fetch z)
  let r := Vector.ofFn fun i => max (b-fetch f i) 0
  if normSq (fetch r) < δ^2 then y
  else
    let u := Vector.ofFn (Aᵀ *ᵥ fetch r)
    mixBlock α (fetch y) (fun j => if 0 ≤ fetch u j then 1 else -1)

theorem stepBlock_eq (A : Mat p q) (v : V q) (b θ α δ : ℚ) (y : Block q) :
    fetch (stepBlock A v b θ α δ y) = step A v b θ α δ (fetch y) := by
  simp only [stepBlock,fetch_ofFn,mixBlock_eq,step,save_eq,positive,signs,apply_ite fetch]

def shiftBlock (r H W J : ℕ) (A : Mat p q) (v : V q) : Block q :=
  let f := stepBlock A v (4/r) (1/H) (1/(W*q)) (1/r)
  let y := settle f (J*q^2) (Vector.ofFn v)
  mixBlock (1/H) v (fetch y)

theorem shiftBlock_eq (r H W J : ℕ) (A : Mat p q) (v : V q) :
    fetch (shiftBlock r H W J A v) = shift r H W J A v := by
  have hh : Function.Semiconj fetch (stepBlock A v (4/r) (1/H) (1/(W*q)) (1/r))
      (step A v (4/r) (1/H) (1/(W*q)) (1/r)) := stepBlock_eq _ _ _ _ _ _
  simp only [shiftBlock,mixBlock_eq,settle_eq,hh.iterate_right _ _,fetch_ofFn,
    shift,correct,repeatVec_eq]

end RegularCapacity.Exact
end

/-!
# An executable algorithm on finite integers and bits
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

def finish (A : Mat p q) (u : V q) (V U d : ℕ) : Block q :=
  let B := store (discretize (q^3) A)
  let y := walk (load B) u V (2*(U+1)) d q
  Vector.ofFn (signs (fetch y))

theorem finish_eq (A : Mat p q) (u : V q) (V U d : ℕ) :
    real (fetch (finish A u V U d)) =
      Color.complete V U d (matrix A) (real u) := by
  simp only [finish,load_store,fetch_ofFn,real_signs,walk_eq,discretize_eq]
  push_cast
  rfl

def compute (s : Routine k) (A : Mat p q) (e : TapeQ k p q) : Block q :=
  let v : Block q := Vector.ofFn (signs (show V q from code e A s.program))
  let x := shiftBlock s.r s.H s.W s.J A (fetch v)
  finish A (fetch x) s.V s.U s.d

theorem compute_eq (s : Routine k) (A : Mat p q) (e : TapeQ k p q) :
    real (fetch (compute s A e)) = s.compute (matrix A) (tape e) := by
  rw [compute]
  simp only [fetch_ofFn,finish_eq,shiftBlock_eq,shift_eq]
  erw [real_signs (q := q),code_eq e A s.program]
  rfl

def solve (s : Routine k) (t : Table m) (Y : Answers p q) (ω : Bits.Coins m k p q) : Block q :=
  let A := store (fromAnswers Y)
  compute s (load A) (decode t ω)

theorem solve_eq {T : Bits.Table m} {t : Table m} (ht : ∀ w, read t w = T (Bits.number m w))
    (s : Routine k) (Y : Answers p q) (ω : Bits.Coins m k p q) :
    real (fetch (solve s t Y ω)) = Bits.run T s ω Y := by
  rw [solve,load_store,compute_eq,decode_eq ht,from_eq];rfl

theorem always_signs (s : Routine k) (t : Table m) (Y : Answers p q) (ω : Bits.Coins m k p q)
    (i : Fin q) : fetch (solve s t Y ω) i = 1 ∨ fetch (solve s t Y ω) i = -1 := by
  simp only [solve,compute,finish,fetch_ofFn,signs,save_eq]
  split <;> simp

end RegularCapacity.Exact
end
