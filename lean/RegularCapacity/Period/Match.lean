import RegularCapacity.Hybrids.Risk

/-!
# Matching a long periodic block to a nearly uniform empirical distribution
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}

def slots (s : Fin n → Fin w) (j : Fin w) := Finset.univ.filter fun i => s i = j

def cyclic (hw : 0 < w) (i : Fin n) : Fin w := ⟨i.val % w,Nat.mod_lt _ hw⟩

theorem reserve (s : Fin n → Fin w) (h : ∀ j, l ≤ (slots s j).card) :
    ∃ f : Fin l × Fin w → Fin n, Function.Injective f ∧ ∀ i, s (f i) = i.2 := by
  have hh (j : Fin w) : Nonempty (Fin l ↪ (slots s j)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h j)
  let u := fun j => Classical.choice (hh j)
  let f : Fin l × Fin w → Fin n := fun i => (u i.2 i.1).val
  have he (i : Fin l × Fin w) : s (f i) = i.2 :=
    (Finset.mem_filter.mp (u i.2 i.1).property).2
  refine ⟨f,?_,he⟩
  rintro ⟨i,j⟩ ⟨k,r⟩ hij
  have hj : j = r := (he _).symm.trans ((congrArg s hij).trans (he _))
  subst r
  exact Prod.ext ((u j).injective (Subtype.ext hij)) rfl

theorem rotate (hw : 0 < w) (s : Fin n → Fin w)
    (h : ∀ j, l ≤ (slots s j).card) :
    ∃ σ : Equiv.Perm (Fin n), l*w ≤ (Finset.univ.filter fun i => s (σ i) = cyclic hw i).card := by
  obtain ⟨f,hf,hs⟩ := reserve s h
  have hle : l*w ≤ n := by simpa using Fintype.card_le_of_injective f hf
  let g : Fin l × Fin w → Fin n := fun i => Fin.castLE hle (finProdFinEquiv i)
  have hg : Function.Injective g := by
    intro i j he
    exact finProdFinEquiv.injective (Fin.ext (congrArg (fun x : Fin n => x.val) he))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair g f hg hf
  let S := Finset.univ.filter fun i => s (σ i) = cyclic hw i
  have hm (i : Fin l × Fin w) : g i ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hσ,hs]
    apply Fin.ext
    change i.2.val = (i.2.val+w*i.1.val)%w
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.2.isLt]
  let u : Fin l × Fin w → S := fun i => ⟨g i,hm i⟩
  have hu : Function.Injective u := fun _ _ he => hg (congrArg Subtype.val he)
  exact ⟨σ,by simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective u hu⟩

def clashes (hw : 0 < w) (s : Fin n → Fin w) (σ : Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun i => s (σ i) ≠ cyclic hw i

theorem matching (hw : 0 < w) (hn : 0 < n) (s : Fin n → Fin w)
    (h : ∀ j, (1-δ)/w < ((slots s j).card:ℝ)/n) :
    ∃ σ : Equiv.Perm (Fin n), ((clashes hw s σ).card:ℝ) ≤ δ*n := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => (slots s j).card)
    (show (Finset.univ : Finset (Fin w)).Nonempty from ⟨⟨0,hw⟩,Finset.mem_univ _⟩)
  obtain ⟨σ,hs⟩ := rotate hw s (l := (slots s j).card) (fun i => hj i (Finset.mem_univ _))
  have h₁ : (slots s j).card*w + (clashes hw s σ).card ≤ n := by
    refine (Nat.add_le_add_right hs _).trans_eq ?_
    unfold clashes
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
  have h₂ : ((slots s j).card:ℝ)*w + (clashes hw s σ).card ≤ n := by exact_mod_cast h₁
  have h₃ := (div_lt_div_iff₀ (by positivity : 0 < (w:ℝ)) (by positivity : 0 < (n:ℝ))).mp (h j)
  exact ⟨σ,by linarith only [h₂,h₃]⟩

end RegularCapacity.Period
end

/-!
# Uniform frequencies of the joint seed labels
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Bits (Word Table)
abbrev Alphabet (k m : ℕ) := Fin k → Word m
abbrev alphaLaw (k m : ℕ) := Measure.pi fun _ : Fin k => Bits.toss m

variable {T : Table m} (u : Fin w ≃ Alphabet k m)

include u in
theorem alphabet_card : w = (Bits.count m)^k := by
  simpa [Alphabet,Word,Bits.count,Fintype.card_fun] using Fintype.card_congr u

theorem mass (j : Fin w) :
    (alphaLaw k m).real {u j} = 1/(w:ℝ) := by
  rw [measureReal_def,alphaLaw,Measure.pi_singleton,ENNReal.toReal_prod]
  have hh (l : Fin k) : (Bits.toss m {u j l}).toReal = 1/(Bits.count m:ℝ) :=
    Bits.toss_mass _
  simp only [hh,Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,one_pow]
  rw [alphabet_card u,Nat.cast_pow]

def observe (m : ℕ) (z : Raw k p q) : (s : Side) → Fin (dim p q s) → Alphabet k m
  | .row => Bits.block m (Replacement.flip z.1.1)
  | .col => Bits.block m (Replacement.flip z.1.2)

theorem observe_law (p q m k : ℕ) (s : Side) :
    MeasurePreserving (fun z : Raw k p q => observe m z s) (experiment k p q)
      (Measure.pi (fun _ : Fin (dim p q s) => alphaLaw k m)) := by
  cases s
  · exact (Bits.block_law m p k).comp ((transposed k p).comp
      (measurePreserving_fst.comp measurePreserving_fst))
  exact (Bits.block_law m q k).comp ((transposed k q).comp
    (measurePreserving_snd.comp measurePreserving_fst))

def labels (z : Raw k p q) (s : Side) (i : Fin (dim p q s)) : Fin w :=
  u.symm (observe m z s i)

def check (j : Fin w) := ({u j} : Set (Alphabet k m)).indicator (fun _ => (1:ℝ))

theorem check_value (j : Fin w) (z : Raw k p q) (s : Side) :
    Empirical.avg (check u j) (observe m z s) =
      ((slots (labels u z s) j).card:ℝ)/dim p q s := by
  simp only [Empirical.avg,check,Set.indicator,mem_singleton_iff,slots,labels,
    Equiv.symm_apply_eq,Finset.sum_boole]

theorem frequency (ha : 0 < a) (hw : 0 < w) (hd : 0 < δ) (s : Side) (j : Fin w) :
    ∀ᶠ z in typical k a, (1-δ)/w <
      ((slots (labels u z.2 s) j).card:ℝ)/dim z.1.1 z.1.2 s := by
  let r (d : ℕ × ℕ) := dim d.1 d.2 s
  have ht : Tendsto r (regime a) atTop := by
    cases s
    · exact m_top ha
    exact n_top a
  have hc := measurableSet_singleton (u j)
  have hm : Measurable (check u j) := measurable_const.indicator hc
  have hi : Integrable (check u j) (alphaLaw k m) := (integrable_const _).indicator hc
  have he : (∫ x, check u j x ∂alphaLaw k m) = 1/(w:ℝ) := by
    rw [check,integral_indicator hc,setIntegral_const,smul_eq_mul,mul_one,mass]
  have hl := sample_mean (μ := fun d => experiment k d.1 d.2)
    (X := fun d z => observe m z s) ht (fun d => observe_law d.1 d.2 m k s) hm hi
  rw [he] at hl
  have h : (1-δ)/w < 1/(w:ℝ) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  filter_upwards [hl.eventually (lt_mem_nhds h)] with z hz
  rwa [← check_value u j]

end RegularCapacity.Period
end

/-!
# Periodic tapes and a uniform bound for the mismatch cost
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Bits (Word Table)
variable {T : Table m} (u : Fin w ≃ Alphabet k m)
  (hw : 0 < w) {s : Side} {z : Raw k p q}

def block (n : ℕ) : Bits.Block m k n := fun j i => u (cyclic hw i) j

def fixed (p q : ℕ) : Bits.Coins m k p q := (block u hw p,block u hw q)

def tape (T : Table m) (p q : ℕ) := Bits.tape T (fixed u hw p q)

def decode (T : Table m) (x : Alphabet k m) (j : Fin k) : ℝ :=
  T (Bits.number m (x j))

def Bounds (T : Table m) (c : ℝ) := 0 < c ∧ ∀ i, |(T i : ℝ)| ≤ c

theorem bounded (T : Table m) : ∃ c, Bounds T c := by
  let C := ∑ j, |(T j:ℝ)|
  have hn : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by linarith,fun j => ?_⟩
  exact (Finset.single_le_sum (f := fun j => |(T j:ℝ)|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)

theorem fixed_eq (T : Table m) (p q : ℕ) (s : Side) (j : Fin k) (i : Fin (dim p q s)) :
    seed (tape u hw T p q) s j i = decode T (u (cyclic hw i)) j := by
  cases s <;> rfl

theorem random_eq (T : Table m) (z : Raw k p q) (s : Side) (j : Fin k)
    (i : Fin (dim p q s)) :
    seed (Bits.tape T (Bits.coins m z.1)) s j i = decode T (u (labels u z s i)) j := by
  rw [labels,Equiv.apply_symm_apply]
  cases s <;> rfl

theorem mismatch (hc : Bounds T c) (z : Raw k p q) (s : Side)
    (σ : Equiv.Perm (Fin (dim p q s))) (j : Fin k) :
    energy (seed (tape u hw T p q) s j -
      (seed (Bits.tape T (Bits.coins m z.1)) s j ∘ σ)) ≤
      ((clashes hw (labels u z s) σ).card:ℝ) * (2*c)^2 := by
  let D := clashes hw (labels u z s) σ
  have hh (x : Alphabet k m) : |decode T x j| ≤ c := hc.2 _
  calc
    _ ≤ ∑ i, if i ∈ D then (2*c)^2 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Pi.sub_apply,Function.comp_apply,fixed_eq u hw,random_eq u T]
      split
      · apply sq_le_sq.mpr
        exact (abs_sub _ _).trans ((add_le_add (hh _) (hh _)).trans
          (by rw [← two_mul];exact le_abs_self _))
      next hn =>
        have he : labels u z s (σ i) = cyclic hw i := by
          by_contra hn'
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩)
        rw [he,sub_self]
        simp
    _ = _ := by rw [← Finset.sum_filter];simp [D]

def order (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    (s : Side) → Equiv.Perm (Fin (dim p q s))
  | .row => σ
  | .col => τ

def shuffle (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) (e : Tape k p q) :
    Tape k p q := (fun j => e.1 j ∘ σ,fun j => e.2 j ∘ τ)

theorem shuffle_eq (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) (e : Tape k p q)
    (s : Side) (j : Fin k) : seed (shuffle σ τ e) s j = seed e s j ∘ order σ τ s := by
  cases s <;> rfl

theorem length_perm (σ : Equiv.Perm (Fin n)) (x : Vec n) : length (x ∘ σ) = length x := by
  have ht := Equiv.sum_comp σ (fun i => (x i)^2)
  exact congrArg Real.sqrt ht

theorem gap_perm (σ : Equiv.Perm (Fin n)) (x y : Vec n) :
    gap (x ∘ σ) (y ∘ σ) = gap x y := length_perm σ (x-y)

end RegularCapacity.Period
end

/-!
# After permutation the deterministic tape is near a Gaussian tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Bits (Word Table)
variable {T : Table m} (u : Fin w ≃ Alphabet k m)
  (hw : 0 < w) {s : Side} {z : Raw k p q}

theorem enough (ha : 0 < a) (hd : 0 < δ) (s : Side) :
    ∀ᶠ z in typical k a, ∃ σ : Equiv.Perm (Fin (dim z.1.1 z.1.2 s)),
      ((clashes hw (labels u z.2 s) σ).card:ℝ) ≤ δ*dim z.1.1 z.1.2 s := by
  have ht : Tendsto (fun z : Space k => dim z.1.1 z.1.2 s) (typical k a) atTop := by
    cases s
    · exact (m_top ha).comp high_dim
    exact (n_top a).comp high_dim
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    eventually_all.mpr (frequency u ha hw hd s)] with z hn hz
  exact matching hw hn _ hz

theorem choose_perm (ha : 0 < a) (hc : Bounds T c) (hd : 0 < δ) (s : Side) :
    ∀ᶠ z in typical k a, ∃ σ : Equiv.Perm (Fin (dim z.1.1 z.1.2 s)), ∀ j : Fin k,
      gap (seed (tape u hw T z.1.1 z.1.2) s j)
        (seed (Bits.tape T (Bits.coins m z.2.1)) s j ∘ σ) ≤ δ*√(z.1.2:ℝ) := by
  let B := |a|+1
  have hb : 0 < B := by unfold B;positivity
  have hcp := hc.1
  let t := δ^2/(B*(2*c)^2)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [enough u hw ha ht s,high_dim.eventually (SmallBall.aspect_bound a)]
    with z hz hp
  obtain ⟨σ,hσ⟩ := hz
  refine ⟨σ,fun j => ?_⟩
  have hn : (dim z.1.1 z.1.2 s:ℝ) ≤ B*z.1.2 := by
    cases s
    · exact hp.2
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by unfold B; linarith [abs_nonneg a])
  have he := (mismatch u hw hc z.2 s σ j).trans (mul_le_mul_of_nonneg_right
    (hσ.trans (mul_le_mul_of_nonneg_left hn ht.le)) (sq_nonneg _))
  rw [show t*(B*z.1.2)*(2*c)^2 = δ^2*z.1.2 by unfold t; field_simp] at he
  have h := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le] at h
  exact h

theorem couple (ha : 0 < a) (hd : 0 < δ)
    (hT : Bits.Good T ((δ/2)^2/(|a|+1))) :
    ∀ᶠ z in typical k a, ∃ (σ : Equiv.Perm (Fin z.1.1)) (τ : Equiv.Perm (Fin z.1.2)),
      AccurateSeed δ (shuffle σ τ z.2.1) (tape u hw T z.1.1 z.1.2) := by
  obtain ⟨c,hc⟩ := bounded T
  filter_upwards [choose_perm u hw ha hc (half_pos hd) .row,
    choose_perm u hw ha hc (half_pos hd) .col,Bits.high_tape ha (half_pos hd) hT k]
    with z hσ hτ he
  obtain ⟨σ,hσ⟩ := hσ
  obtain ⟨τ,hτ⟩ := hτ
  change Equiv.Perm (Fin z.1.1) at σ
  change Equiv.Perm (Fin z.1.2) at τ
  refine ⟨σ,τ,fun s j => ?_⟩
  let f := Bits.tape T (Bits.coins m z.2.1)
  rw [shuffle_eq]
  apply (triangle _ (seed f s j ∘ order σ τ s) _).trans
  rw [gap_perm,gap_comm (seed f s j ∘ order σ τ s)]
  have ht : gap (seed (tape u hw T z.1.1 z.1.2) s j)
      (seed f s j ∘ order σ τ s) ≤ δ/2*√(z.1.2:ℝ) := by
    cases s
    · exact hσ j
    exact hτ j
  exact (add_le_add (he s j) ht).trans_eq (by ring)

end RegularCapacity.Period
end
