import RegularCapacity.Color.Frame

/-!
# A deterministic low-curvature projected coordinate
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

def potential (M : ℝ) (w : Vec p) := M + ∑ i, w i

theorem base_le (hw : 0 ≤ w) (M : ℝ) : M ≤ potential M w :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hw i)

def candidates (P : Vec q → Vec q) (A : Extension.Mat p q) (S : Finset (Fin q))
    (w : Vec p) (η β M : ℝ) := S.filter fun j =>
  curve A w η (P (unit j)) ≤ β * potential M w * (energy (P (unit j)) - 1/16)

def pick (P : Vec q → Vec q) (A : Extension.Mat p q) (S : Finset (Fin q))
    (w : Vec p) (η β M : ℝ) : Vec q :=
  let F := candidates P A S w η β M
  if hf : F.Nonempty then P (unit (F.min' hf)) else 0

structure Window (A : Extension.Mat p q) (S : Finset (Fin q)) (R : Finset (Fin p))
    (w : Vec p) (k η β M : ℝ) : Prop where
  positive : 0 ≤ β
  baseline : 0 ≤ M
  weights : 0 ≤ w
  many : 32 ≤ k
  active : k/4 < S.card
  cap : (S.card:ℝ) ≤ k
  few : (R.card:ℝ) ≤ k/16
  rows : ∀ i, η^2*energy (mask S (A i)) ≤ β*k/16

theorem Window.candidates_ne (h : Window A S R w k η β M) (u : Vec q) :
    (candidates (project A u S R) A S w η β M).Nonempty := by
  let P := project A u S R
  have hf : Frame P := reduced S _
  have hp : k/16 ≤ (∑ j ∈ S, (energy (P (unit j)) - 1/16)) := by
    rw [Finset.sum_sub_distrib,← hf.mass_eq,Finset.sum_const,nsmul_eq_mul]
    have hm : (S.card:ℝ) - (R.card+1:ℝ) ≤ mass P S := project_mass _ _ _ _
    linarith only [h.many,h.active,h.cap,h.few,hm]
  have hs : S.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < S.card by linarith only [h.many,h.active]))
  have hc : (∑ j ∈ S, curve A w η (P (unit j))) ≤
      ∑ j ∈ S, β*potential M w*(energy (P (unit j))-1/16) := by
    rw [← Finset.mul_sum]
    apply (hf.curve_bound (reduced_support _ _) h.weights h.rows).trans
    have hm := h.baseline.trans (base_le h.weights M)
    have hk : 0 ≤ k := by linarith only [h.many]
    calc
      _ ≤ potential M w * (β*k/16) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left h.baseline) (div_nonneg (mul_nonneg h.positive hk) (by norm_num))
      _ = β*potential M w*(k/16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg h.positive hm)
  exact Finset.filter_nonempty_iff.mpr (Finset.exists_le_of_sum_le hs hc)

end RegularCapacity.Color
end

/-!
# Choosing an orientation from a linear inequality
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

structure Move (A : Extension.Mat p q) (u : Vec q) (S : Finset (Fin q))
    (R : Finset (Fin p)) (w : Vec p) (η β M : ℝ) (v : Vec q) : Prop where
  support : Supported S v
  initial : u ⬝ᵥ v = 0
  guarded : ∀ i ∈ R, A i ⬝ᵥ v = 0
  size : energy v ≤ 1
  bound : curve A w η v ≤ β*potential M w*(energy v-1/16)

theorem Window.selected (h : Window A S R w k η β M) (u : Vec q) :
    Move A u S R w η β M (pick (project A u S R) A S w η β M) := by
  have hn := h.candidates_ne u
  simp only [pick,dite_eq_left hn]
  exact ⟨reduced_support _ _ _,project_initial _ _ _ _ _,fun _ hi => project_row _ _ _ _ _ hi _,
    (reduced _ _).column _,(Finset.mem_filter.mp (Finset.min'_mem _ hn)).2⟩

theorem Move.neg (h : Move A u S R w η β M v) : Move A u S R w η β M (-v) := by
  have he : energy (-v) = energy v := by simp [energy]
  have hc : curve A w η (-v) = curve A w η v := by simp [curve,dotProduct_neg]
  refine ⟨fun j hj => by simp [h.support _ hj],by rw [dotProduct_neg,h.initial,neg_zero],
    fun i hi => by rw [dotProduct_neg,h.guarded i hi,neg_zero],he.le.trans h.size,?_⟩
  rw [hc,he];exact h.bound

def slope (A : Extension.Mat p q) (w : Vec p) (η : ℝ) (v : Vec q) :=
  ∑ i, w i * (η*(A i ⬝ᵥ v))

def orient (A : Extension.Mat p q) (w : Vec p) (η β M : ℝ) (x v : Vec q) :=
  if -slope A w η v ≤ 2*β*potential M w*(x ⬝ᵥ v) then v else -v

theorem Move.orient_ok (h : Move A u S R w η β M v) (x : Vec q) :
    Move A u S R w η β M (orient A w η β M x v) := by
  unfold orient;split
  · exact h
  exact h.neg

theorem orient_slope (A : Extension.Mat p q) (w : Vec p) (η β M : ℝ) (x v : Vec q) :
    -slope A w η (orient A w η β M x v) ≤ 2*β*potential M w*(x ⬝ᵥ orient A w η β M x v) := by
  unfold orient
  split
  · assumption
  next h =>
    have he : slope A w η (-v) = -slope A w η v := by simp [slope,dotProduct_neg]
    rw [he,dotProduct_neg,mul_neg]
    linarith only [h]

end RegularCapacity.Color
end

/-!
# Rational weight updates and their exponential lower bound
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

def tick (h : ℝ) (x v : Vec q) := x + h • v

def penalty (t : ℝ) : ℝ := 1-t+t^2

def adjust (A : Extension.Mat p q) (η h : ℝ) (w : Vec p) (v : Vec q) : Vec p :=
  fun i => w i * penalty (h*(η*(A i ⬝ᵥ v)))

theorem penalty_lower (ht : |t| ≤ 1) : Real.exp (-t) ≤ penalty t := by
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-t| ≤ 1 by rwa [abs_neg]))).2
  rw [neg_sq] at hh
  unfold penalty
  linarith

theorem adjust_lower (A : Extension.Mat p q) (η h : ℝ) (w : Vec p) (x v z : Vec q)
    (i : Fin p) (hw : Real.exp (-η*(A i ⬝ᵥ (x-z))) ≤ w i) (ht : |h*(η*(A i ⬝ᵥ v))| ≤ 1) :
    Real.exp (-η*(A i ⬝ᵥ (tick h x v-z))) ≤ adjust A η h w v i := by
  rw [tick,add_sub_right_comm,dotProduct_add,dotProduct_smul,smul_eq_mul,
    show -η*(A i ⬝ᵥ (x-z)+h*(A i ⬝ᵥ v)) =
      -η*(A i ⬝ᵥ (x-z)) + -(h*(η*(A i ⬝ᵥ v))) by ring,Real.exp_add]
  exact mul_le_mul hw (penalty_lower ht) (Real.exp_pos _).le ((Real.exp_pos _).le.trans hw)

theorem adjust_eq (A : Extension.Mat p q) (η h M : ℝ) (w : Vec p) (v : Vec q) :
    potential M (adjust A η h w v) =
      potential M w - h*slope A w η v + h^2*curve A w η v := by
  have he (i : Fin p) : adjust A η h w v i = w i - h*(w i*(η*(A i ⬝ᵥ v))) +
      h^2*(w i*(η*(A i ⬝ᵥ v))^2) := by rw [adjust,penalty];ring
  simp only [potential,he,slope,curve,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem tick_energy (x v : Vec q) (h : ℝ) :
    energy (tick h x v) = energy x + 2*h*(x ⬝ᵥ v) + h^2*energy v := by
  rw [energy_dot,tick,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_comm v x,energy_dot,energy_dot]
  simp only [smul_eq_mul]
  ring

end RegularCapacity.Color
end

/-!
# A one-step inequality with a strict time decrement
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

theorem adjust_upper (hn : 0 ≤ h) (hw : 0 ≤ potential M w)
    (hc : curve A w η v ≤ β*potential M w*(energy v-1/16))
    (hs : -slope A w η v ≤ 2*β*potential M w*(x ⬝ᵥ v)) :
    potential M (adjust A η h w v) ≤
      potential M w * Real.exp (β*(energy (tick h x v)-energy x-h^2/16)) := by
  rw [adjust_eq,tick_energy]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hw)
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg h),mul_le_mul_of_nonneg_left hs hn]

def direction (A : Extension.Mat p q) (u : Vec q) (S : Finset (Fin q))
    (R : Finset (Fin p)) (w : Vec p) (η β M : ℝ) (x : Vec q) :=
  orient A w η β M x (pick (project A u S R) A S w η β M)

theorem Window.step (h₀ : Window A S R w k η β M) (hn : 0 ≤ h)
    (he : h^2*(β*k/16) ≤ 1) (u x : Vec q) :
    let v := direction A u S R w η β M x
    Move A u S R w η β M v ∧
    (∀ i, |h*(η*(A i ⬝ᵥ v))| ≤ 1) ∧
    potential M (adjust A η h w v) ≤
      potential M w*Real.exp (β*(energy (tick h x v)-energy x-h^2/16)) := by
  have hm := (h₀.selected u).orient_ok x
  refine ⟨hm,fun i => ?_,adjust_upper hn (h₀.baseline.trans (base_le h₀.weights _))
    hm.bound (orient_slope _ _ _ _ _ _ _)⟩
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,mul_pow,one_pow]
  exact (mul_le_mul_of_nonneg_left
    ((hm.support.row_change hm.size (A i)).trans (h₀.rows i)) (sq_nonneg h)).trans he

theorem exp_telescope (h₁ : t ≤ K*Real.exp (β*(energy x-energy z-D)))
    (h₂ : M ≤ t*Real.exp (β*(energy y-energy x-h^2/16))) :
    M ≤ K*Real.exp (β*(energy y-energy z-(D+h^2/16))) := by
  refine (h₂.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end RegularCapacity.Color
end
