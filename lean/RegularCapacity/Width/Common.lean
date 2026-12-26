import RegularCapacity.Minor.Eliminate

/-!
# Bit heights with one positive denominator for the whole array
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}

def Sized (t : ℕ) (f : ι → ℝ) :=
  ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ 2^t ∧
    ∀ i, Whole (f i * D) ∧ |f i * D| ≤ 2^t

def Fits (t : ℕ) (a : ℝ) := Sized t (fun _ : Unit => a)
def MatrixSize (t : ℕ) (A : Extension.Mat p q) := Sized t (fun ij : Fin p × Fin q => A ij.1 ij.2)

theorem exp_mono (h : t ≤ u) : (2:ℝ)^t ≤ 2^u := pow_le_pow_right₀ (by norm_num) h
theorem one_pow (t : ℕ) : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)

theorem Sized.mono (hf : Sized t f) (h : t ≤ u) : Sized u f := by
  obtain ⟨D,hD,hd,he⟩ := hf
  exact ⟨D,hD,hd.trans (exp_mono h),fun i => ⟨(he i).1,(he i).2.trans (exp_mono h)⟩⟩

theorem Sized.index (hf : Sized t f) (r : κ → ι) : Sized t (fun j => f (r j)) := by
  obtain ⟨D,hD,hd,he⟩ := hf
  exact ⟨D,hD,hd,fun j => he (r j)⟩

theorem Sized.get (hf : Sized t f) (i : ι) : Fits t (f i) :=
  hf.index (fun _ => i)

theorem Fits.repeat (ha : Fits t a) (ι : Type) : Sized t (fun _ : ι => a) :=
  Sized.index ha (fun _ => ())

theorem Fits.mono (ha : Fits t a) (h : t ≤ u) : Fits u a := Sized.mono ha h

theorem Sized.integral (h : ∀ i, Whole (f i) ∧ |f i| ≤ 2^t) : Sized t f :=
  ⟨1,one_pos,by simpa only [Nat.cast_one] using one_pow t,fun i => by simpa using h i⟩

theorem zeros (ι : Type) (t : ℕ) : Sized t (fun _ : ι => 0) :=
  Sized.integral fun _ => ⟨Minor.zero,by simp⟩

theorem ones (ι : Type) (t : ℕ) : Sized t (fun _ : ι => 1) :=
  Sized.integral fun _ => ⟨Minor.one,by rw [abs_one];exact one_pow t⟩

theorem nat (n : ℕ) : Fits n (n:ℝ) := by
  apply Sized.integral
  intro _
  rw [Nat.abs_cast]
  exact ⟨⟨n,by simp⟩,by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le⟩

end RegularCapacity.Width
end

/-!
# Products and common denominators
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}

def Scale (D t : ℕ) (f : ι → ℝ) :=
  ∀ i, Whole (f i * D) ∧ |f i * D| ≤ 2^t

theorem Scale.extend {E : ℕ} (hf : Scale D t f) (he : (E:ℝ) ≤ 2^u) :
    Scale (D*E) (t+u) f := by
  intro i
  rw [Nat.cast_mul,← mul_assoc,pow_add]
  exact ⟨(hf i).1.mul ⟨E,by simp⟩,by
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul (hf i).2 he (by positivity) (by positivity)⟩

theorem joint (hf : Sized t f) {r : κ → ℝ} (hr : Sized u r) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ 2^(t+u) ∧ Scale D (t+u) f ∧ Scale D (t+u) r := by
  obtain ⟨D,hD,hd,h⟩ := hf
  obtain ⟨E,hE,he,h'⟩ := hr
  refine ⟨D*E,Nat.mul_pos hD hE,?_,Scale.extend h he,?_⟩
  · rw [Nat.cast_mul,pow_add];exact mul_le_mul hd he (by positivity) (by positivity)
  rw [Nat.mul_comm D,Nat.add_comm t]
  exact Scale.extend h' hd

theorem Sized.mul (hf : Sized t f) (hg : Sized u g) : Sized (t+u) (fun i => f i*g i) := by
  obtain ⟨D,hD,hd,h⟩ := hf
  obtain ⟨E,hE,he,h'⟩ := hg
  refine ⟨D*E,Nat.mul_pos hD hE,?_,fun i => ?_⟩
  · rw [Nat.cast_mul,pow_add];exact mul_le_mul hd he (by positivity) (by positivity)
  rw [Nat.cast_mul,mul_mul_mul_comm,pow_add]
  exact ⟨(h i).1.mul (h' i).1,by
    rw [abs_mul];exact mul_le_mul (h i).2 (h' i).2 (abs_nonneg _) (by positivity)⟩

theorem Sized.scale (hf : Sized t f) (ha : Fits u a) : Sized (u+t) (a • f) :=
  (ha.repeat _).mul hf

theorem Fits.mul (ha : Fits t a) (hb : Fits u b) : Fits (t+u) (a*b) := Sized.mul ha hb

theorem Sized.neg (hf : Sized t f) : Sized t (-f) := by
  obtain ⟨D,hD,hd,h⟩ := hf
  refine ⟨D,hD,hd,fun i => ?_⟩
  rw [Pi.neg_apply,neg_mul,abs_neg]
  exact ⟨(h i).1.neg,(h i).2⟩

end RegularCapacity.Width
end

/-!
# Sums and partial sums with bounded height
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Width

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {ι κ ρ : Type} {q p t u n m k d j D : ℕ} {a b : ℝ} {f g : ι → ℝ}
  {x y v : Vec q} {A : Extension.Mat p q}

theorem Sized.sub (hf : Sized t f) (hg : Sized u g) : Sized (t+u+1) (f-g) := by
  obtain ⟨D,hD,hd,h,h'⟩ := joint hf hg
  refine ⟨D,hD,hd.trans (exp_mono (Nat.le_succ _)),fun i => ?_⟩
  rw [Pi.sub_apply,sub_mul,pow_succ,mul_two]
  exact ⟨(h i).1.sub (h' i).1,(abs_sub _ _).trans (add_le_add (h i).2 (h' i).2)⟩

theorem Sized.add (hf : Sized t f) (hg : Sized u g) : Sized (t+u+1) (f+g) := by
  simpa only [sub_neg_eq_add] using hf.sub hg.neg

theorem Fits.add (ha : Fits t a) (hb : Fits u b) : Fits (t+u+1) (a+b) := Sized.add ha hb
theorem Fits.sub (ha : Fits t a) (hb : Fits u b) : Fits (t+u+1) (a-b) := Sized.sub ha hb
theorem Fits.neg (ha : Fits t a) : Fits t (-a) := Sized.neg ha

theorem Sized.keep (hf : Sized t f) (h : ∀ i, g i = f i ∨ g i = 0) : Sized t g := by
  obtain ⟨D,hD,hd,he⟩ := hf
  refine ⟨D,hD,hd,fun i => ?_⟩
  rcases h i with h|h
  · rw [h];exact he i
  rw [h,zero_mul]
  exact ⟨Minor.zero,by simp⟩

theorem Sized.sum [Fintype κ] (hf : Sized t f) (r : ρ → κ → ι) :
    Sized (t+Fintype.card κ) (fun i => ∑ j, f (r i j)) := by
  obtain ⟨D,hD,hd,he⟩ := hf
  refine ⟨D,hD,hd.trans (exp_mono (Nat.le_add_right _ _)),fun i => ?_⟩
  rw [Finset.sum_mul,pow_add]
  refine ⟨whole_sum fun j => (he (r i j)).1,?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j _ => (he (r i j)).2)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card κ)).le) (by positivity)

theorem Sized.total [Fintype ι] (hf : Sized t f) :
    Fits (t+Fintype.card ι) (∑ i, f i) := hf.sum (fun _ i => i)

theorem Sized.dot [Fintype ι] (hf : Sized t f) (hg : Sized u g) :
    Fits (t+u+Fintype.card ι) (f ⬝ᵥ g) := (hf.mul hg).total

theorem Sized.partial [Fintype ι] (hf : Sized t f) (I : Finset ι) :
    Fits (t+Fintype.card ι) (∑ i ∈ I, f i) := by
  classical
  have hh : Sized t (fun i => if i ∈ I then f i else 0) := hf.keep fun i => by split <;> simp
  simpa using hh.total

end RegularCapacity.Width
end
