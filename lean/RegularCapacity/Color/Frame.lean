import RegularCapacity.SmallBall.Settings

/-!
# Rank-one elimination on a coordinate face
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

def Frame (P : Vec q → Vec q) : Prop :=
  ∀ x y, P x ⬝ᵥ P y = x ⬝ᵥ P y

def unit (i : Fin q) : Vec q := Pi.single i 1

theorem dot_unit (i : Fin q) (x : Vec q) : x ⬝ᵥ unit i = x i := by
  simp [unit,dotProduct,Pi.single_apply]

theorem unit_dot (i : Fin q) (x : Vec q) : unit i ⬝ᵥ x = x i := by
  rw [dotProduct_comm,dot_unit]

theorem Frame.symm (h : Frame P) (x y : Vec q) : P x ⬝ᵥ y = x ⬝ᵥ P y := by
  rw [← h x y,dotProduct_comm (P x) (P y),h,dotProduct_comm]

theorem Frame.energy_eq (h : Frame P) (x : Vec q) : energy (P x) = x ⬝ᵥ P x :=
  (energy_dot _).trans (h x x)

theorem Frame.contract (h : Frame P) (x : Vec q) : energy (P x) ≤ energy x := by
  have ht := sq_dot_le x (P x)
  rw [← h.energy_eq] at ht
  rcases (energy_nonneg (P x)).eq_or_lt with hz|hp
  · rw [← hz];exact energy_nonneg _
  rw [sq] at ht
  exact le_of_mul_le_mul_right ht hp

def kill (P : Vec q → Vec q) (u x : Vec q) : Vec q :=
  P x - (x ⬝ᵥ P u / energy (P u)) • P u

theorem killed (h : Frame P) (u x : Vec q) : u ⬝ᵥ kill P u x = 0 := by
  rw [kill,dotProduct_sub,dotProduct_smul,smul_eq_mul,← h.energy_eq,← h.symm,dotProduct_comm (P u)]
  by_cases hu : P u = 0
  · simp [hu]
  rw [div_mul_cancel₀ _ (energy_pos hu).ne',sub_self]

theorem Frame.kill_mem (h : Frame P) (u : Vec q) : Frame (kill P u) := by
  intro x y
  have he : P x ⬝ᵥ kill P u y = x ⬝ᵥ kill P u y := by
    rw [kill,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,h,h]
  have hz : P u ⬝ᵥ kill P u y = 0 := by
    rw [← killed h u y]
    rw [kill,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,h,h]
  unfold kill at *
  rw [sub_dotProduct,smul_dotProduct,hz,smul_zero,sub_zero,he]

end RegularCapacity.Color
end

/-!
# A protected row costs at most one unit of trace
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

def mass (P : Vec q → Vec q) (S : Finset (Fin q)) : ℝ := ∑ j ∈ S, P (unit j) j

theorem diag_kill (u : Vec q) (P : Vec q → Vec q) (i : Fin q) :
    kill P u (unit i) i = P (unit i) i - (P u i)^2/energy (P u) := by
  rw [kill,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unit_dot,div_mul_eq_mul_div,sq]

theorem sum_energy_le (x : Vec q) (S : Finset (Fin q)) :
    (∑ j ∈ S, (x j)^2) ≤ energy x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

theorem mass_kill (P : Vec q → Vec q) (u : Vec q) (S : Finset (Fin q)) :
    mass P S - 1 ≤ mass (kill P u) S := by
  simp only [mass,diag_kill,Finset.sum_sub_distrib,← Finset.sum_div]
  apply sub_le_sub_left
  rcases (energy_nonneg (P u)).eq_or_lt with hz|hp
  · rw [← hz,div_zero];exact zero_le_one
  exact (div_le_one hp).mpr (sum_energy_le _ _)

theorem Frame.mass_eq (hP : Frame P) (S : Finset (Fin q)) :
    mass P S = ∑ j ∈ S, energy (P (unit j)) := by
  simp only [mass,hP.energy_eq,unit_dot]

def mask (S : Finset (Fin q)) (x : Vec q) : Vec q := fun i => if i ∈ S then x i else 0

theorem mask_frame (S : Finset (Fin q)) : Frame (mask S) := by
  intro x y
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [mask,h]

theorem mask_mass (S : Finset (Fin q)) : mass (mask S) S = S.card := by
  rw [mass,Finset.sum_congr rfl (g := fun _ => (1:ℝ)) ?_]
  · simp
  intro j hj
  simp [mask,unit,hj]

theorem mask_energy (S : Finset (Fin q)) (x : Vec q) :
    energy (mask S x) = ∑ j ∈ S, x j ^ 2 := by
  simp [mask,energy,ite_pow]

end RegularCapacity.Color
end

/-!
# Projecting the coordinate face away from all protected rows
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

def reduce (S : Finset (Fin q)) : List (Vec q) → Vec q → Vec q
  | [] => mask S
  | a :: l => kill (reduce S l) a

theorem reduced (S : Finset (Fin q)) (l : List (Vec q)) : Frame (reduce S l) := by
  induction l with
  | nil => exact mask_frame S
  | cons a l ih => exact ih.kill_mem a

theorem reduced_mass (S : Finset (Fin q)) (l : List (Vec q)) :
    (S.card:ℝ) - l.length ≤ mass (reduce S l) S := by
  induction l with
  | nil => simp [reduce,mask_mass]
  | cons a l ih =>
    rw [reduce,List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub]
    exact (sub_le_sub_right ih _).trans (mass_kill _ _ _)

def Supported (S : Finset (Fin q)) (x : Vec q) : Prop := ∀ i ∉ S, x i = 0

theorem reduced_support (S : Finset (Fin q)) (l : List (Vec q)) (x : Vec q) :
    Supported S (reduce S l x) := by
  induction l generalizing x with
  | nil => intro i hi;simp [reduce,mask,hi]
  | cons a l ih =>
    intro i hi
    simp only [reduce,kill,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih x i hi,ih a i hi,mul_zero,sub_zero]

theorem reduced_null (S : Finset (Fin q)) (l : List (Vec q)) (hu : u ∈ l) (x : Vec q) :
    u ⬝ᵥ reduce S l x = 0 := by
  induction l generalizing x with
  | nil => simp at hu
  | cons a l ih =>
    rcases List.mem_cons.mp hu with rfl|hu
    · exact killed (reduced S l) _ _
    rw [reduce,kill,dotProduct_sub,dotProduct_smul,ih hu,ih hu,smul_zero,sub_zero]

def tests (A : Extension.Mat p q) (x : Vec q) (R : Finset (Fin p)) : List (Vec q) :=
  x :: (R.sort (· ≤ ·)).map (fun i => A i)

def project (A : Extension.Mat p q) (x : Vec q) (S : Finset (Fin q)) (R : Finset (Fin p)) :=
  reduce S (tests A x R)

theorem project_mass (A : Extension.Mat p q) (x : Vec q) (S : Finset (Fin q)) (R : Finset (Fin p)) :
    (S.card:ℝ) - (R.card+1:ℝ) ≤ mass (project A x S R) S := by
  simpa only [project,tests,List.length_cons,List.length_map,Finset.length_sort,
    Nat.cast_add,Nat.cast_one] using reduced_mass S (tests A x R)

theorem project_row (A : Extension.Mat p q) (x : Vec q) (S : Finset (Fin q))
    (R : Finset (Fin p)) (i : Fin p) (hi : i ∈ R) (v : Vec q) :
    A i ⬝ᵥ project A x S R v = 0 := by
  exact reduced_null S (tests A x R)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,(Finset.mem_sort _).mpr hi,rfl⟩)) v

theorem project_initial (A : Extension.Mat p q) (x : Vec q) (S : Finset (Fin q))
    (R : Finset (Fin p)) (v : Vec q) : x ⬝ᵥ project A x S R v = 0 :=
  reduced_null S (tests A x R) List.mem_cons_self v

end RegularCapacity.Color
end

/-!
# Averaging the curvature over projected coordinate moves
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

theorem Supported.same (h : Supported S x) (v : Vec q) : v ⬝ᵥ x = mask S v ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · simp [mask,hj]
  simp [h j hj]

theorem Frame.column (hp : Frame P) (i : Fin q) : energy (P (unit i)) ≤ 1 := by
  exact (hp.contract _).trans_eq (by simp [energy_dot,unit])

theorem Frame.total (hp : Frame P) (hs : ∀ x, Supported S (P x)) (a : Vec q) :
    (∑ j ∈ S, (a ⬝ᵥ P (unit j))^2) ≤ energy (mask S a) := by
  have h (j : Fin q) : a ⬝ᵥ P (unit j) = P (mask S a) j := by
    rw [(hs _).same,← hp.symm,dot_unit]
  simp only [h]
  exact (sum_energy_le _ _).trans (hp.contract _)

def curve (A : Extension.Mat p q) (w : Vec p) (η : ℝ) (v : Vec q) :=
  ∑ i, w i * (η*(A i ⬝ᵥ v))^2

theorem curve_nonneg {w : Vec p} (hw : 0 ≤ w) (A : Extension.Mat p q) (η : ℝ) (v : Vec q) :
    0 ≤ curve A w η v := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem Frame.curve_bound (hp : Frame P) (hs : ∀ x, Supported S (P x))
    {w : Vec p} (hw : 0 ≤ w) (ha : ∀ i, η^2*energy (mask S (A i)) ≤ K) :
    (∑ j ∈ S, curve A w η (P (unit j))) ≤ (∑ i, w i)*K := by
  rw [Finset.sum_mul]
  unfold curve
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (hp.total hs (A i)) (sq_nonneg η)).trans (ha i)) (hw i)

theorem Supported.row_change (hs : Supported S v) (hv : energy v ≤ 1) (a : Vec q) :
    (η*(a ⬝ᵥ v))^2 ≤ η^2*energy (mask S a) := by
  rw [mul_pow,hs.same]
  exact mul_le_mul_of_nonneg_left ((sq_dot_le _ _).trans
    (mul_le_of_le_one_right (energy_nonneg _) hv)) (sq_nonneg _)

end RegularCapacity.Color
end
