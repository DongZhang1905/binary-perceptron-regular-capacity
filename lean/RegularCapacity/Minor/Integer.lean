import RegularCapacity.Bits.Coins

/-!
# Integer-valued entries and their determinants
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}

def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

theorem zero : Whole 0 := ⟨0,by simp⟩
theorem one : Whole 1 := ⟨1,by simp⟩

theorem Whole.neg (h : Whole a) : Whole (-a) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨-z,by simp⟩

theorem Whole.sub (h : Whole a) (h' : Whole b) : Whole (a-b) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := h'
  exact ⟨z-w,by simp⟩

theorem Whole.mul (h : Whole a) (h' : Whole b) : Whole (a*b) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := h'
  exact ⟨z*w,by simp⟩

theorem whole_sum {f : ι → ℝ} (hf : ∀ i, Whole (f i)) : Whole (∑ i, f i) := by
  choose g hg using hf
  exact ⟨∑ i, g i,by simp [hg]⟩

theorem whole_dot {f g : ι → ℝ} (hf : ∀ i, Whole (f i)) (hg : ∀ i, Whole (g i)) :
    Whole (f ⬝ᵥ g) := whole_sum fun i => (hf i).mul (hg i)

omit [Fintype ι] in
theorem whole_mulVec {B : Matrix ι (Fin q) ℝ} (hB : ∀ i j, Whole (B i j))
    (hx : ∀ i, Whole (x i)) (i : ι) : Whole ((B *ᵥ x) i) :=
  whole_dot (hB i) hx

variable [DecidableEq ι]

theorem whole_det {B : Matrix ι ι ℝ} (hB : ∀ i j, Whole (B i j)) : Whole B.det := by
  choose C hC using hB
  have he : B = (Int.castRingHom ℝ).mapMatrix (of C) := by
    ext i j
    exact hC i j
  rw [he,← RingHom.map_det]
  exact ⟨_,rfl⟩

end RegularCapacity.Minor
end

/-!
# Size and nonvanishing of the Gram determinant
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}

variable [DecidableEq ι] {B : Matrix ι ι ℝ} {V : Matrix ι (Fin q) ℝ}

theorem det_bound (ha : 0 ≤ a) (hB : ∀ i j, |B i j| ≤ a) :
    |B.det| ≤ ((Fintype.card ι:ℝ) * a) ^ Fintype.card ι := by
  rw [det_apply',mul_pow]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hs (σ : Equiv.Perm ι) :
      |((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i, B (σ i) i| ≤ a^Fintype.card ι := by
    have he : |((Equiv.Perm.sign σ:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [abs_mul,he,one_mul,Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg (B (σ i) i))
      (fun i _ => hB (σ i) i)
  refine (Finset.sum_le_sum (fun σ _ => hs σ)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (Fintype.card ι))
    (pow_nonneg ha _)

theorem gram_ne (hv : LinearIndependent ℝ V.row) : (V * Vᵀ).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  have hi : Function.Injective Vᵀ.mulVec := mulVec_injective_iff.mpr hv
  intro x y he
  have hz : (V * Vᵀ) *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
  rw [← mulVec_mulVec] at hz
  have hh := congrArg (fun z => (x-y) ⬝ᵥ z) hz
  change (x-y) ⬝ᵥ V *ᵥ Vᵀ *ᵥ (x-y) = (x-y) ⬝ᵥ 0 at hh
  rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_zero] at hh
  exact sub_eq_zero.mp (hi ((dotProduct_self_eq_zero.mp hh).trans
    (mulVec_zero Vᵀ).symm))

def bound (q H : ℕ) : ℕ := ((q+1)^2*(H+1)^2)^q

theorem gram_size (hv : LinearIndependent ℝ V.row) (he : ∀ i j, |V i j| ≤ (H:ℝ)) :
    |(V * Vᵀ).det| ≤ bound q H := by
  have hr : Fintype.card ι ≤ q := by
    simpa using hv.fintype_card_le_finrank
  have ht (i j : ι) : |(V * Vᵀ) i j| ≤ (q:ℝ) * H^2 := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (k : Fin q) : |V i k * Vᵀ k j| ≤ (H:ℝ)^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (he i k) (he j k) (abs_nonneg _) (by positivity)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hb k)
  refine (det_bound (by positivity) ht).trans ?_
  unfold bound
  have hl : Fintype.card ι * (q*H^2) ≤ (q+1)^2*(H+1)^2 := by
    rw [← mul_assoc,sq (q+1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) 2)
  exact_mod_cast (Nat.pow_le_pow_left hl _).trans
    (Nat.pow_le_pow_right (by positivity) hr)

end RegularCapacity.Minor
end

/-!
# Eliminating redundant constraints without changing the coordinate face
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}

def Test (l : List (Vec q)) (x : Vec q) := ∀ u ∈ l, u ⬝ᵥ x = 0

theorem fixed (hx : Supported S x) (hh : Test l x) : reduce S l x = x := by
  induction l with
  | nil =>
    funext i
    by_cases hi : i ∈ S <;> simp [mask,reduce,hi]
    exact (hx _ hi).symm
  | cons a l ih =>
    have hi := ih (fun _ hu => hh _ (List.mem_cons_of_mem _ hu))
    rw [reduce,kill,← (reduced S l).symm,hi,dotProduct_comm,hh a List.mem_cons_self,
      zero_div,zero_smul,sub_zero]

def constraints (S : Finset (Fin q)) (l : List (Vec q)) (D : ℕ) : Set (Vec q) :=
  (fun u => (D:ℝ) • mask S u) '' {u | u ∈ l}

theorem constraints_finite (S : Finset (Fin q)) (l : List (Vec q)) (D : ℕ) :
    (constraints S l D).Finite := l.finite_toSet.image _

theorem span_null {J : Set (Vec q)} (h : ∀ u ∈ J, u ⬝ᵥ x = 0)
    (hv : v ∈ Submodule.span ℝ J) : v ⬝ᵥ x = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => exact zero_dotProduct _
  | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
  | smul t a _ ha => rw [smul_dotProduct,ha,smul_zero]

structure System (S : Finset (Fin q)) (l : List (Vec q)) (V : Matrix ι (Fin q) ℝ) : Prop where
  support : ∀ i, Supported S (V i)
  kernel : ∀ x, Supported S x → (V *ᵥ x = 0 ↔ Test l x)

theorem system {J : Set (Vec q)} (hD : 0 < D) (hj : J ⊆ constraints S l D)
    (hs : Submodule.span ℝ J = Submodule.span ℝ (constraints S l D))
    [Fintype J] : System S l (of (fun i : J => i.val)) := by
  constructor
  · intro i j hj'
    obtain ⟨u,_,hu⟩ := hj i.property
    simp [of_apply,← hu,mask,hj']
  intro x hx
  constructor
  · intro hv u hu
    have he : ∀ v ∈ J, v ⬝ᵥ x = 0 := fun v hv' => congrFun hv ⟨v,hv'⟩
    have hm : (D:ℝ) • mask S u ∈ Submodule.span ℝ J := by
      rw [hs]
      exact Submodule.subset_span ⟨u,hu,rfl⟩
    have hd := span_null he hm
    rw [smul_dotProduct,smul_eq_mul,← hx.same] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by positivity)
  intro ht
  funext i
  obtain ⟨u,hu,he⟩ := hj i.property
  change i.val ⬝ᵥ x = 0
  rw [← he,smul_dotProduct,← hx.same,ht _ hu,smul_zero]

end RegularCapacity.Minor
end
