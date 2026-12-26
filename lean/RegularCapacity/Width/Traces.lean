import RegularCapacity.Width.Poly

/-!
# Height of every initializer call and every correction state
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}
variable {S : Finset (Fin q)} {R : Finset (Fin p)} {w : Vec p}
  {B C h η β M K : ℝ} {z : Vec q}
open Readout Precision
variable {e : Tape k p q} {s : Side} {r H W J V U : ℕ} {α δ θ : ℝ}

def Children (A : Extension.Mat p q) (e : Tape k p q) (t : ℕ) : {s : Side} → Code k s → Prop
  | _, .one => True
  | _, .aux _ => True
  | _, .add a b =>
    Sized t (eval e A a) ∧ Children A e t a ∧ Sized t (eval e A b) ∧ Children A e t b
  | _, .scale r a => Fits t (r:ℝ) ∧ Sized t (eval e A a) ∧ Children A e t a
  | _, .pos a => Sized t (eval e A a) ∧ Children A e t a
  | _, .mul a => Sized t (eval e A a) ∧ Children A e t a
  | _, .trans a => Sized t (eval e A a) ∧ Children A e t a

def Init (t : ℕ) (P : Code k s) (e : Tape k p q) (A : Extension.Mat p q) :=
  Sized t (eval e A P) ∧ Children A e t P

theorem init_height (ha : MatrixSize t A) (he : Seeds t e) (P : Code k s)
    (hu : program p q t P ≤ u) : Init u P e A := by
  induction P with
  | one => exact ⟨ones _ _,trivial⟩
  | aux j =>
    exact ⟨(he _ _).mono hu,trivial⟩
  | add a b h i =>
    rw [program] at hu
    exact ⟨(eval_size ha he (.add a b)).mono hu,(h (by omega)).1,(h (by omega)).2,i (by omega)⟩
  | scale r a h =>
    rw [program] at hu
    exact ⟨(eval_size ha he (.scale r a)).mono hu,(rat _).mono (by omega),h (by omega)⟩
  | pos a h => exact ⟨(eval_size ha he (.pos a)).mono hu,h hu⟩
  | mul a h =>
    rw [program] at hu
    exact ⟨(eval_size ha he (.mul a)).mono hu,h (by omega)⟩
  | trans a h =>
    rw [program] at hu
    exact ⟨(eval_size ha he (.trans a)).mono hu,h (by omega)⟩

def Correction (e : ℕ) (s : Routine k) (A : Extension.Mat p q) (v : Vec q) :=
  ∀ n ≤ s.J*q^2,
    let b := 4/(s.r:ℝ)
    let θ := 1/(s.H:ℝ)
    let y := Repair.iterate A v b θ (1/(s.W*(q:ℝ))) (1/s.r) n
    let z := mix θ v y
    Sized e y ∧ Sized e z ∧ Fits e (objective A v b θ y) ∧ Sized e (Aᵀ *ᵥ short A b z)

theorem repair_height (s : Routine k) (ha : MatrixSize (input q) A) (hv : Sized 0 v)
    (hu : repairBits s p q ≤ u) : Correction u s A v := by
  let t := repairBase s q
  have ht : input q ≤ t := by unfold t repairBase;omega
  have hb : Fits t (4/(s.r:ℝ)) := (four.div (nat s.r)).mono (by unfold t repairBase;omega)
  have hh : Fits t (1/(s.H:ℝ)) := (Width.one.div (nat s.H)).mono (by unfold t repairBase;omega)
  have hw : Fits t (1/(s.W*(q:ℝ))) :=
    (Width.one.div ((nat s.W).mul (nat q))).mono (by unfold t repairBase;omega)
  intro n hn
  have he := checks (A := A) (Sized.mono ha ht) hv hb hh hw (1/s.r) n
  have hi : 16*(t+n*(2*t+2)+p+q+1) ≤ u := by
    apply le_trans _ hu
    unfold repairBits
    dsimp only [t]
    gcongr
  exact ⟨he.1.mono hi,he.2.1.mono hi,he.2.2.1.mono hi,he.2.2.2.mono hi⟩

end RegularCapacity.Width
end

/-!
# A single worst-case height for the entire rounding execution
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}
variable {S : Finset (Fin q)} {R : Finset (Fin p)} {w : Vec p}
  {B C h η β M K : ℝ} {z : Vec q}
open Readout Precision
variable {e : Tape k p q} {s : Side} {r H W J V U : ℕ} {α δ θ : ℝ}

def Stages (e : ℕ) (A : Extension.Mat p q) (x : Vec q) (B C : ℝ) (d : ℕ) :=
  MatrixSize e A ∧ Sized e x ∧ Fits e B ∧ Fits e C ∧
  (∀ (S : Finset (Fin q)) (R : Finset (Fin p)) (l : ℕ),
    MatrixSize e (eliminate S ((tests A x R).drop l))) ∧
  ∀ j ≤ q, ∀ n ≤ steps q,
    let z := walk A x B C d j
    let η := coeff C j d
    let β := rate q j d
    let M := B*q
    let s := Color.run A x z (1/q) (Color.width q j) η β M (guardLevel B C j d) n
    Sized e z ∧ Sized e s.1 ∧ Sized e s.2 ∧
    Fits e (1/(q:ℝ)) ∧ Fits e (Color.width q j) ∧ Fits e η ∧ Fits e β ∧ Fits e M ∧
    Fits e (guardLevel B C j d) ∧
    ∀ (S : Finset (Fin q)) (R : Finset (Fin p)) (i : Fin q),
      let v := project A x S R (Color.unit i)
      Sized e (A *ᵥ (s.1-z)) ∧ Fits e (curve A s.2 η v) ∧
      Fits e (β*potential M s.2*(energy v-1/16)) ∧
      Fits e (-slope A s.2 η v) ∧ Fits e (2*β*potential M s.2*(s.1 ⬝ᵥ v))

theorem stage_height (ha : MatrixSize t A) (hx : Sized t x) (hb : Fits t B)
    (hc : Fits t C) (hu : testBits p q (work q t d) ≤ u) : Stages u A x B C d := by
  have ht : t ≤ u := by unfold testBits work at hu;omega
  have hi : bits q (t+t) ≤ u := by unfold testBits work at hu;omega
  have hh : Width.height q t d ≤ u := by unfold testBits work at hu;omega
  have hr : rateBits q t d ≤ u := by unfold testBits work at hu;omega
  refine ⟨Sized.mono ha ht,hx.mono ht,hb.mono ht,hc.mono ht,
    fun S R l => Sized.mono (pivot_size ha hx S R l) hi,fun j hj n hn => ?_⟩
  have hs := all_weights ha hx hc B d hj hn
  have hv := rates hb hc hj d
  have hz := walk_size ha hx hc B d hj
  have hw : t+j*Width.capacity q t d ≤ Width.height q t d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  refine ⟨hz.mono (hw.trans hh),hs.1.mono hh,hs.2.mono hh,hv.1.mono hr,hv.2.1.mono hr,
    hv.2.2.1.mono hr,hv.2.2.2.1.mono hr,hv.2.2.2.2.1.mono hr,hv.2.2.2.2.2.mono hr,?_⟩
  intro S R i
  have hm := tests_per_step ha hx hb hc hj hn d S R i
  exact ⟨hm.1.mono hu,hm.2.1.mono hu,hm.2.2.1.mono hu,hm.2.2.2.1.mono hu,hm.2.2.2.2.mono hu⟩

theorem stages (s : Routine k) (ha : MatrixSize (input q) A) (hv : Sized 0 v)
    (hu : testBits p q (work q (roundBase s q) s.d) ≤ u) :
    Stages u (rounded (q^3) A) (shift s.r s.H s.W s.J A v) s.V (2*(s.U+1)) s.d :=
  stage_height (t := roundBase s q)
    (Sized.mono (ha.round (nat _)) (by unfold roundBase;omega))
    ((shift_size hv A _ _ _ _).mono (by unfold roundBase;omega))
    ((nat _).mono (by unfold roundBase;omega))
    ((two.mul ((nat _).add Width.one)).mono (by unfold roundBase;omega)) hu

end RegularCapacity.Width
end

/-!
# Polynomial height of the main states for all integer queries and all bit strings
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}
variable {S : Finset (Fin q)} {R : Finset (Fin p)} {w : Vec p}
  {B C h η β M K : ℝ} {z : Vec q}
open Readout Precision
variable {e : Tape k p q} {s : Side} {r H W J V U : ℕ} {α δ θ : ℝ}

def Trace (t : ℕ) (s : Routine k) (T : Bits.Table m) (Y : Answers p q) (ω : Bits.Coins m k p q) :=
  let A := observed Y
  let e := Bits.tape T ω
  let v := roundedSigns s.program e A
  let x := shift s.r s.H s.W s.J A v
  MatrixSize t A ∧ Seeds t e ∧ Init t s.program e A ∧ Correction t s A v ∧
    Stages t (rounded (q^3) A) x s.V (2*(s.U+1)) s.d

def register (s : Routine k) (u p q : ℕ) :=
  input q + u + program p q (input q+u) s.program + repairBits s p q +
    testBits p q (work q (roundBase s q) s.d)

theorem register_poly (s : Routine k) (u : ℕ) : Poly (register s u) :=
  .add (.add (.add (.add input_poly (.const _))
    (program_poly (.add input_poly (.const _)) s.program)) (repair_poly s))
    ((round_poly s).rounding s.d)

theorem trace_height (s : Routine k) (T : Bits.Table m)
    (ht : ∀ k p q (ω : Bits.Coins m k p q), Seeds u (Bits.tape T ω))
    (Y : Answers p q) (ω : Bits.Coins m k p q) (he : register s u p q ≤ t) :
    Trace t s T Y ω := by
  have hh := observed_size Y
  have h₁ := ht _ _ _ ω
  have h₂ : Seeds (input q+u) (Bits.tape T ω) :=
    fun _ _ => (h₁ _ _).mono (Nat.le_add_left _ _)
  have h₃ : Sized 0 (roundedSigns s.program (Bits.tape T ω) (observed Y)) := Width.sign _
  unfold register at he
  exact ⟨Sized.mono hh (by omega),fun i j => (h₁ i j).mono (by omega),
    init_height (Sized.mono hh (Nat.le_add_right _ u)) h₂ _ (by omega),
    repair_height s hh h₃ (by omega),stages s hh h₃ (by omega)⟩

theorem polynomial (s : Routine k) (T : Bits.Table m) :
    ∃ c r : ℕ, ∀ p q (Y : Answers p q) (ω : Bits.Coins m k p q),
      Trace (c*(p+q+1)^r) s T Y ω := by
  obtain ⟨u,hu⟩ := seed_size T
  obtain ⟨c,r,hr⟩ := (register_poly s u).bound
  exact ⟨c,r,fun p q Y ω => trace_height s T hu Y ω (hr p q)⟩

end RegularCapacity.Width
end
