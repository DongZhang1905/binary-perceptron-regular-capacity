import RegularCapacity.Minor.Integer

/-!
# The integer numerator for every projected column
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}
variable [DecidableEq ι] {V : Matrix ι (Fin q) ℝ}

def numerator (S : Finset (Fin q)) (V : Matrix ι (Fin q) ℝ) (x : Vec q) :=
  let G := V * Vᵀ
  G.det • mask S x - Vᵀ *ᵥ (G.cramer (V *ᵥ mask S x))

theorem numerator_null (S : Finset (Fin q)) (V : Matrix ι (Fin q) ℝ) (x : Vec q) :
    V *ᵥ numerator S V x = 0 := by
  simp only [numerator,mulVec_sub,mulVec_smul,mulVec_mulVec,mulVec_cramer,sub_self]

theorem System.supported (h : System S l V) (x : Vec q) : Supported S (numerator S V x) := by
  intro j hj
  have he : Vᵀ j = 0 := funext fun i => h.support i j hj
  simp only [numerator,Pi.sub_apply,Pi.smul_apply,mulVec,he,zero_dotProduct,mask,
    ite_eq_right hj,smul_zero,sub_zero]

theorem System.formula (h : System S l V) (x : Vec q) :
    numerator S V x = (V * Vᵀ).det • reduce S l x := by
  have hf := fixed (h.supported x)
    ((h.kernel _ (h.supported x)).mp (numerator_null _ _ _))
  have ht (y : Vec q) : V *ᵥ reduce S l y = 0 :=
    (h.kernel _ (reduced_support S l y)).mpr fun _ hu => reduced_null S l hu y
  funext j
  rw [Pi.smul_apply,← dot_unit j (numerator S V x),← hf,
    (reduced S l).symm,← dot_unit j (reduce S l x),(reduced S l).symm]
  unfold numerator
  dsimp only
  rw [sub_dotProduct,smul_dotProduct,← (reduced_support S l _).same,
    mulVec_transpose,← dotProduct_mulVec,ht,dotProduct_zero,sub_zero]

omit [DecidableEq ι] [Fintype ι] in
theorem whole_gram (hV : ∀ i j, Whole (V i j)) (i j : ι) :
    Whole ((V * Vᵀ) i j) := whole_dot (hV i) (hV j)

theorem whole_numerator (hV : ∀ i j, Whole (V i j)) (hx : ∀ i, Whole (x i))
    (S : Finset (Fin q)) (j : Fin q) : Whole (numerator S V x j) := by
  have hm (i : Fin q) : Whole (mask S x i) := by
    rw [mask]
    split
    · exact hx i
    exact zero
  have hg := whole_gram hV
  have hc (i : ι) : Whole ((V * Vᵀ).cramer (V *ᵥ mask S x) i) := by
    rw [cramer_apply]
    apply whole_det
    intro a b
    rw [updateCol_apply]
    split
    · exact whole_mulVec hV hm _
    exact hg a b
  exact ((whole_det hg).mul (hm j)).sub (whole_dot (fun i => hV i j) hc)

end RegularCapacity.Minor
end

/-!
# One denominator controls the entire projection matrix
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}
variable [DecidableEq ι] {V : Matrix ι (Fin q) ℝ}

def OnGrid (D H : ℕ) (x : Vec q) :=
  Grid D x ∧ ∀ i, |x i * (D:ℝ)| ≤ H

def Projected (B : ℕ) (P : Vec q → Vec q) :=
  ∃ e : ℕ, 0 < e ∧ e ≤ B ∧ ∀ i, Grid e (P (Color.unit i))

theorem whole_unit (i j : Fin q) : Whole (Color.unit i j) := by
  by_cases h : j = i
  · simpa [Color.unit,h] using one
  simpa [Color.unit,Pi.single_apply,h] using zero

theorem System.projected (hs : System S l V) (hi : LinearIndependent ℝ V.row)
    (hZ : ∀ i j, Whole (V i j)) (hB : ∀ i j, |V i j| ≤ (H:ℝ)) :
    Projected (bound q H) (reduce S l) := by
  obtain ⟨z,hz⟩ := whole_det (whole_gram hZ)
  have hp := gram_ne hi
  have hb := gram_size hi hB
  rw [hz] at hp hb
  have he : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  refine ⟨z.natAbs,Int.natAbs_pos.mpr (by exact_mod_cast hp),?_,fun i j => ?_⟩
  · rw [← he] at hb
    exact_mod_cast hb
  have hw := whole_numerator hZ (whole_unit i) S j
  rw [hs.formula,Pi.smul_apply,smul_eq_mul,hz] at hw
  change Whole _
  rw [mul_comm,he]
  rcases le_total 0 (z:ℝ) with h|h
  · rw [abs_of_nonneg h]
    exact hw
  rw [abs_of_nonpos h,neg_mul]
  exact hw.neg

theorem constraint_grid (hh : ∀ u ∈ l, OnGrid D H u) (hv : v ∈ constraints S l D) :
    Supported S v ∧ (∀ i, Whole (v i)) ∧ ∀ i, |v i| ≤ H := by
  obtain ⟨u,hu,rfl⟩ := hv
  dsimp only
  have hi := hh u hu
  refine ⟨fun i e => by simp [mask,e],fun i => ?_,fun i => ?_⟩
  · by_cases e : i ∈ S
    · rw [Pi.smul_apply,smul_eq_mul,mul_comm,mask,ite_eq_left e]
      exact hi.1 i
    simpa [mask,e] using zero
  by_cases e : i ∈ S
  · rw [Pi.smul_apply,smul_eq_mul,mul_comm,mask,ite_eq_left e]
    exact hi.2 i
  simp [mask,e]

theorem reduced_grid (S : Finset (Fin q)) (hD : 0 < D) (hh : ∀ u ∈ l, OnGrid D H u) :
    Projected (bound q H) (reduce S l) := by
  classical
  obtain ⟨J,hj,hs,hi⟩ := exists_linearIndependent ℝ (constraints S l D)
  let _ : Fintype J := ((constraints_finite S l D).subset hj).fintype
  exact (system hD hj hs).projected hi
    (fun i => (constraint_grid hh (hj i.property)).2.1)
    (fun i => (constraint_grid hh (hj i.property)).2.2)

end RegularCapacity.Minor
end
