import RegularCapacity.Color.Select

/-!
# Freezing coordinates and bounding the energy budget of a stage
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

def active (h : ℝ) (x : Vec q) := Finset.univ.filter fun i => |x i| < 1-h

theorem active_iff (h : ℝ) (x : Vec q) (i : Fin q) : i ∈ active h x ↔ |x i| < 1-h := by
  simp [active]

def Agrees (S : Finset (Fin q)) (x z : Vec q) := ∀ j ∉ S, x j = z j

theorem Agrees.subset (ha : Agrees (active h z) x z) : active h x ⊆ active h z := by
  intro j hj
  by_contra hn
  rw [active_iff,ha j hn] at hj
  exact hn ((active_iff _ _ _).mpr hj)

theorem Agrees.gain (ha : Agrees S x z) (hx : InBox x) :
    energy x - energy z ≤ S.card := by
  unfold energy
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ S, ((x i)^2 - (z i)^2) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [ha i hi,sub_self]
    _ ≤ ∑ _ ∈ S, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have he : (x i)^2 ≤ 1^2 := sq_le_sq.mpr (by rw [abs_one];exact hx i)
      linarith [sq_nonneg (z i)]
    _ = _ := by simp

theorem tick_fixed (hs : Supported (active h x) v) :
    Agrees (active h x) (tick h x v) x := by
  intro j hj
  simp [tick,hs j hj]

theorem Agrees.tick_ok (ha : Agrees (active h z) x z) (hs : Supported (active h x) v) :
    Agrees (active h z) (tick h x v) z := fun j hj =>
  (tick_fixed hs j (fun hi => hj (ha.subset hi))).trans (ha j hj)

theorem tick_box (hv : energy v ≤ 1) (hs : Supported (active h x) v)
    (hh : 0 ≤ h) (hx : InBox x) : InBox (tick h x v) := by
  intro j
  by_cases hj : j ∈ active h x
  · have hu : |v j| ≤ 1 := (coord_bound v j).trans
      ((Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one)
    rw [tick,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hh]
    linarith only [(active_iff _ _ _).mp hj,mul_le_of_le_one_right hh hu]
  rw [tick_fixed hs j hj]
  exact hx j

theorem tick_initial (he : u ⬝ᵥ v = 0) (x : Vec q) (h : ℝ) :
    u ⬝ᵥ tick h x v = u ⬝ᵥ x := by
  simp [tick,dotProduct_add,dotProduct_smul,he]

theorem energy_sandwich (hx : InBox x) (hu : u ⬝ᵥ x = energy u) :
    energy u ≤ energy x ∧ energy x ≤ q ∧ energy (x-u) = energy x - energy u := by
  have he : energy (x-u) = energy x - energy u := by
    rw [energy_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm x u,hu,
      ← energy_dot,← energy_dot]
    ring
  have hh := pow_le_pow_left₀ (length_nonneg _) hx.length_le 2
  rw [length_sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  exact ⟨sub_nonneg.mp (he ▸ energy_nonneg (x-u)),hh,he⟩

end RegularCapacity.Color
end

/-!
# The invariant within a single partial coloring stage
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

def guard (A : Extension.Mat p q) (z x : Vec q) (D : ℝ) :=
  Finset.univ.filter fun i => A i ⬝ᵥ (x-z) ≤ -D

theorem guard_iff (A : Extension.Mat p q) (z x : Vec q) (D : ℝ) (i : Fin p) :
    i ∈ guard A z x D ↔ A i ⬝ᵥ (x-z) ≤ -D := by simp [guard]

structure Phase (A : Extension.Mat p q) (u : Vec q) (h k E η β M D : ℝ) : Prop where
  step : 0 < h
  count : 32 ≤ k
  rate : 0 < η
  beta : 0 < β
  base : 0 < M
  scale : 0 ≤ D
  dimension : (p:ℝ) ≤ M
  size : h^2*(β*k/16) ≤ 1
  rows : ∀ S : Finset (Fin q), (S.card:ℝ) ≤ k →
    ∀ i, η^2*energy (mask S (A i)) ≤ β*k/16
  residual : (q:ℝ)-energy u ≤ E
  threshold : 2*M*Real.exp (β*min k E) ≤ k/16*Real.exp (η*D)

structure State (A : Extension.Mat p q) (u z : Vec q) (h η β M D : ℝ)
    (n : ℕ) (x : Vec q) (w : Vec p) : Prop where
  box : InBox x
  face : Agrees (active h z) x z
  orth : u ⬝ᵥ x = energy u
  low : ∀ i, Real.exp (-η*(A i ⬝ᵥ (x-z))) ≤ w i
  high : potential M w ≤ 2*M*Real.exp (β*(energy x-energy z-n*(h^2/16)))
  margins : ∀ i, -D-1/η ≤ A i ⬝ᵥ (x-z)

theorem State.weights (s : State A u z h η β M D n x w) : 0 ≤ w :=
  fun i => (Real.exp_pos _).le.trans (s.low i)

theorem Phase.start (g : Phase A u h k E η β M D) (hz : InBox z)
    (hu : u ⬝ᵥ z = energy u) : State A u z h η β M D 0 z 1 := by
  refine ⟨hz,fun _ _ => rfl,hu,?_,?_,?_⟩
  · intro i;simp
  · simp [potential];linarith only [g.dimension]
  intro i
  simp only [sub_self,dotProduct_zero]
  have hr := g.rate
  exact sub_nonpos.mpr ((neg_nonpos.mpr g.scale).trans (by positivity))

theorem State.potential_le (s : State A u z h η β M D n x w) (g : Phase A u h k E η β M D)
    (hs : ((active h z).card:ℝ) ≤ k) (hu : u ⬝ᵥ z = energy u) (hz : InBox z) :
    potential M w ≤ 2*M*Real.exp (β*min k E) := by
  have hl := (s.face.gain s.box).trans hs
  have hn := (energy_sandwich hz hu).1
  have hm := (energy_sandwich s.box s.orth).2.1
  apply s.high.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) g.base.le)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ g.beta.le
  exact (sub_le_self _ (by positivity)).trans (le_min hl
    ((sub_le_sub hm hn).trans g.residual))

end RegularCapacity.Color
end

/-!
# Counting protected rows and ruling out long runs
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

theorem State.few (s : State A u z h η β M D n x w) (g : Phase A u h k E η β M D)
    (hs : ((active h z).card:ℝ) ≤ k) (hu : u ⬝ᵥ z = energy u) (hz : InBox z) :
    ((guard A z x D).card:ℝ) ≤ k/16 := by
  let R := guard A z x D
  apply le_of_mul_le_mul_right _ (Real.exp_pos (η*D))
  calc
    _ = ∑ _ ∈ R, Real.exp (η*D) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ R, w i := by
      refine Finset.sum_le_sum fun i hi => le_trans (Real.exp_le_exp.mpr ?_) (s.low i)
      have hh := (guard_iff _ _ _ _ _).mp hi
      linarith only [mul_le_mul_of_nonneg_left hh g.rate.le]
    _ ≤ ∑ i, w i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => s.weights i
    _ ≤ potential M w := le_add_of_nonneg_left g.base.le
    _ ≤ _ := (s.potential_le g hs hu hz).trans g.threshold

theorem State.window (s : State A u z h η β M D n x w) (g : Phase A u h k E η β M D)
    (hs : ((active h z).card:ℝ) ≤ k) (hu : u ⬝ᵥ z = energy u) (hz : InBox z)
    (ha : k/4 < (active h x).card) :
    Window A (active h x) (guard A z x D) w k η β M := by
  have he := (Nat.cast_le.mpr (Finset.card_le_card s.face.subset)).trans hs
  exact ⟨g.beta.le,g.base.le,s.weights,g.count,ha,he,s.few g hs hu hz,g.rows _ he⟩

theorem State.time (s : State A u z h η β M D n x w) (g : Phase A u h k E η β M D) :
    (n:ℝ)*(h^2/16) ≤ q + 1/β := by
  let y := (n:ℝ)*(h^2/16) - (energy x-energy z)
  have he : M ≤ 2*M*Real.exp (-(β*y)) := by
    refine ((base_le s.weights _).trans s.high).trans_eq ?_
    unfold y
    congr 2
    ring
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm 2] at he
  have hd := le_of_mul_le_mul_left he g.base
  have hy : y ≤ 1/β := (le_div_iff₀' g.beta).mpr (by
    linarith only [Real.add_one_le_exp (β*y),hd])
  unfold y at hy
  linarith only [hy,(energy_sandwich s.box s.orth).2.1,energy_nonneg z]

end RegularCapacity.Color
end
