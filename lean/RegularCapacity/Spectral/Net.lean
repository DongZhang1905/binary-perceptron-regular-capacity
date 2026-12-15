import RegularCapacity.Spectral.WeightChange
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Covering the admissible pairs by admissible centers

One representative is chosen in every occupied cell of a scalar
quantization. Rounding the coordinates themselves would not in
general preserve the coupled second moment inequality.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {n η δ M : ℝ}

def levels (η δ : ℝ) := ⌊(1/η^2)/δ⌋₊ + 1

def bucket (η δ x : ℝ) : Fin (levels η δ) :=
  ⟨min ⌊x/δ⌋₊ ⌊(1/η^2)/δ⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem bucket_val {x : ℝ} (hd : 0 < δ) (hx : x ≤ 1/η^2) :
    (bucket η δ x).val = ⌊x/δ⌋₊ := by
  exact min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right hx hd.le))

theorem bucket_near {x y : ℝ} (hd : 0 < δ)
    (hx : x ∈ Set.Icc (0 : ℝ) (1/η^2)) (hy : y ∈ Set.Icc (0 : ℝ) (1/η^2))
    (he : bucket η δ x = bucket η δ y) : |x-y| ≤ δ := by
  have hv := congrArg Fin.val he
  rw [bucket_val hd hx.2,bucket_val hd hy.2] at hv
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx.1 hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/δ))
  have hl' := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hy.1 hd.le))
  have hu' := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (y/δ))
  rw [hv] at hl hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure WeightNet (n η δ : ℝ) (s : Finset ((κ → ℝ) × (ι → ℝ))) : Prop where
  centers : ∀ p ∈ s, Admissible n η p.1 p.2
  cover : ∀ (B : κ → ℝ) (r : ι → ℝ), Admissible n η B r → ∃ p ∈ s, Near B p.1 δ ∧ Near r p.2 δ
  size : s.card ≤ levels η δ ^ (Fintype.card κ + Fintype.card ι)


theorem weight_net (n : ℝ) (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) (hd : 0 < δ) :
    ∃ s : Finset ((κ → ℝ) × (ι → ℝ)), WeightNet n η δ s := by
  classical
  let P := {p : (κ → ℝ) × (ι → ℝ) // Admissible n η p.1 p.2}
  let C := (κ → Fin (levels η δ)) × (ι → Fin (levels η δ))
  let key : P → C := fun p => (bucket η δ ∘ p.val.1,bucket η δ ∘ p.val.2)
  let pick : Set.range key → P := fun c => Classical.choose c.property
  have pick_eq : ∀ c : Set.range key, key (pick c) = c.val :=
    fun c => Classical.choose_spec c.property
  let s := Finset.univ.image (fun c : Set.range key => (pick c).val)
  have hη := hp.1
  have hk : 1 ≤ 1/η^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith [hp.2])
  have hB : ∀ (p : P) j, p.val.1 j ∈ Set.Icc (0 : ℝ) (1/η^2) :=
    fun p j => ⟨(p.property.column_pos hη j).le,p.property.high j⟩
  have hr : ∀ (p : P) i, p.val.2 i ∈ Set.Icc (0 : ℝ) (1/η^2) :=
    fun p i => ⟨(p.property.rows i).1,(p.property.rows i).2.trans (by linarith)⟩
  refine ⟨s,?_,?_,?_⟩
  · intro p h
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    exact (pick c).property
  · intro B r had
    let p : P := ⟨(B,r),had⟩
    let c : Set.range key := ⟨key p,p,rfl⟩
    have he : key p = key (pick c) := (pick_eq c).symm
    exact ⟨(pick c).val,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,
      fun j => bucket_near hd (hB p j) (hB (pick c) j) (congrFun (congrArg Prod.fst he) j),
      fun i => bucket_near hd (hr p i) (hr (pick c) i) (congrFun (congrArg Prod.snd he) i)⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    apply (Fintype.card_le_of_injective (Subtype.val : Set.range key → C)
      Subtype.val_injective).trans
    simp [C,pow_add]

def entropyRate (η δ M : ℝ) := (1+M)*(levels η δ : ℝ)

theorem WeightNet.card_bound {s : Finset ((κ → ℝ) × (ι → ℝ))}
    (hs : WeightNet n η δ s) (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) :
    (s.card : ℝ) ≤ Real.exp (entropyRate η δ M*n) := by
  let a := (levels η δ : ℝ)
  let k := Fintype.card κ + Fintype.card ι
  have h₁ : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have h₂ : (k:ℝ) ≤ (1+M)*n := by
    unfold k
    rw [Nat.cast_add,hc]
    linarith [(div_le_iff₀ hn).mp hm]
  calc
    _ ≤ a^k := by unfold a k; exact_mod_cast hs.size
    _ ≤ (Real.exp a)^k := pow_le_pow_left₀ (by unfold a; positivity) h₁ k
    _ = Real.exp (k*a) := (Real.exp_nat_mul a k).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [entropyRate,mul_right_comm]
      exact mul_le_mul_of_nonneg_right h₂ (by unfold a; positivity)

end RegularCapacity.Spectral
end
