import RegularCapacity.Color.Face

/-!
# Closing the induction through a possible threshold crossing
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Color

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair
open scoped Real
variable {p q : ℕ} {A : Extension.Mat p q} {x y z v u : Vec q}
  {P : Vec q → Vec q} {S T : Finset (Fin q)} {R : Finset (Fin p)}
variable {h K k β η D M t : ℝ}
variable {w : Vec p}
variable {E : ℝ} {n : ℕ}

theorem margin_step (s : State A u z h η β M D n x w) (hr : 0 < η)
    (hg : ∀ i ∈ guard A z x D, A i ⬝ᵥ v = 0)
    (he : ∀ i, |h*(η*(A i ⬝ᵥ v))| ≤ 1) :
    ∀ i, -D-1/η ≤ A i ⬝ᵥ (tick h x v-z) := by
  intro i
  rw [tick,add_sub_right_comm,dotProduct_add,dotProduct_smul,smul_eq_mul]
  by_cases hi : i ∈ guard A z x D
  · rw [hg i hi,mul_zero,add_zero]
    exact s.margins i
  rw [guard_iff] at hi
  have hu : -(h*(A i ⬝ᵥ v)) ≤ 1/η := (le_div_iff₀ hr).mpr (by
    linarith only [(abs_le.mp (he i)).1])
  linarith only [hi,hu]

theorem State.next (s : State A u z h η β M D n x w) (g : Phase A u h k E η β M D)
    (hs : ((active h z).card:ℝ) ≤ k) (hu : u ⬝ᵥ z = energy u) (hz : InBox z)
    (ha : k/4 < (active h x).card) :
    let v := direction A u (active h x) (guard A z x D) w η β M x
    State A u z h η β M D (n+1) (tick h x v) (adjust A η h w v) := by
  obtain ⟨hm,hi,hp⟩ := (s.window g hs hu hz ha).step g.step.le g.size u x
  refine ⟨tick_box hm.size hm.support g.step.le s.box,s.face.tick_ok hm.support,
    (tick_initial hm.initial x h).trans s.orth,fun i => adjust_lower _ _ _ _ _ _ _ i
      (s.low i) (hi i),?_,margin_step s g.rate hm.guarded hi⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact exp_telescope s.high hp

def advance (A : Extension.Mat p q) (u z : Vec q) (h k η β M D : ℝ)
    (s : Vec q × Vec p) : Vec q × Vec p :=
  if k/4 < (active h s.1).card then
    let v := direction A u (active h s.1) (guard A z s.1 D) s.2 η β M s.1
    (tick h s.1 v,adjust A η h s.2 v)
  else s

def run (A : Extension.Mat p q) (u z : Vec q) (h k η β M D : ℝ) (n : ℕ) :=
  (advance A u z h k η β M D)^[n] (z,1)

end RegularCapacity.Color
end

/-!
# Finite termination and all conclusions of a single stage
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Color

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair
open scoped Real
variable {p q : ℕ} {A : Extension.Mat p q} {x y z v u : Vec q}
  {P : Vec q → Vec q} {S T : Finset (Fin q)} {R : Finset (Fin p)}
variable {h K k β η D M t : ℝ}
variable {w : Vec p}
variable {E : ℝ} {n : ℕ}

theorem Phase.iterate (g : Phase A u h k E η β M D) (hs : ((active h z).card:ℝ) ≤ k)
    (hu : u ⬝ᵥ z = energy u) (hz : InBox z) (n : ℕ) :
    let s := run A u z h k η β M D n
    ∃ m, State A u z h η β M D m s.1 s.2 ∧ (m = n ∨ ((active h s.1).card:ℝ) ≤ k/4) := by
  induction n with
  | zero => exact ⟨0,g.start hz hu,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨m,hm,ht⟩ := ih
    let s := run A u z h k η β M D n
    change State A u z h η β M D m s.1 s.2 at hm
    change m = n ∨ ((active h s.1).card:ℝ) ≤ k/4 at ht
    have he : run A u z h k η β M D (n+1) = advance A u z h k η β M D s :=
      Function.iterate_succ_apply' _ _ _
    rw [he,advance]
    split
    next ha =>
      have he := ht.resolve_right (not_le.mpr ha)
      exact ⟨m+1,hm.next g hs hu hz ha,Or.inl (congrArg Nat.succ he)⟩
    next ha => exact ⟨m,hm,Or.inr (not_lt.mp ha)⟩

theorem Phase.end_stage (g : Phase A u h k E η β M D) (hs : ((active h z).card:ℝ) ≤ k)
    (hu : u ⬝ᵥ z = energy u) (hz : InBox z) (ht : q + 1/β < n*(h^2/16)) :
    let x := (run A u z h k η β M D n).1
    InBox x ∧ Agrees (active h z) x z ∧ u ⬝ᵥ x = energy u ∧
      ((active h x).card:ℝ) ≤ k/4 ∧ ∀ i, -D-1/η ≤ A i ⬝ᵥ (x-z) := by
  obtain ⟨m,hm,hd⟩ := g.iterate hs hu hz n
  have hh : m ≠ n := by
    intro he
    subst m
    exact not_lt.mpr (hm.time g) ht
  exact ⟨hm.box,hm.face,hm.orth,hd.resolve_left hh,hm.margins⟩

end RegularCapacity.Color
end
