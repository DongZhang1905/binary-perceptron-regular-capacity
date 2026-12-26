import RegularCapacity.Extension.Nearest

/-!
# Dimension-free estimates on one matrix call
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}

structure Region (K M : ℝ) (e : Tape k p q) (A : Mat p q) : Prop where
  aspect : √(p:ℝ) ≤ M*√(q:ℝ)
  op : Bound A K
  seed_bound : ∀ s j, length (seed e s j) ≤ M*√(q:ℝ)

structure Change (e f : Tape k p q) (A B : Mat p q) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  design : normF (A-B)*√(q:ℝ) ≤ t
  aux : ∀ s j, gap (seed e s j) (seed f s j) ≤ t

theorem normF_adj (A B : Mat p q) : normF (Aᵀ-Bᵀ) = normF (A-B) := by
  rw [← transpose_sub,normF,frobSq_transpose];rfl

theorem gap_relu (x y : Vec q) : gap (relu x) (relu y) ≤ gap x y := by
  simpa only [rms,Real.sqrt_one,div_one,gap] using rms_relu 1 x y

theorem length_relu (x : Vec q) : length (relu x) ≤ length x := by
  have h := gap_relu x 0
  rw [show relu (0 : Vec q) = 0 by ext;simp [relu],gap,gap,sub_zero,sub_zero] at h
  exact h

theorem length_scale (r : ℝ) (x : Vec q) : length (r • x) = |r| * length x := by
  simpa only [rms,Real.sqrt_one,div_one] using rms_smul 1 r x

theorem gap_scale (r : ℝ) (x y : Vec q) : gap (r • x) (r • y) = |r| * gap x y := by
  rw [gap,gap,← smul_sub,length_scale]

theorem gap_sum (x x' y y' : Vec q) : gap (x+y) (x'+y') ≤ gap x x'+gap y y' := by
  rw [gap,gap,gap,show x+y-(x'+y') = x-x'+(y-y') by abel]
  exact energy_triangle _ _

theorem gap_mat (hK : 0 ≤ K) (hJ : 0 ≤ J) (ha : Bound A K) {x y : Vec q}
    (hy : length y ≤ J*√N) (hd : normF (A-B)*√N ≤ t) (hl : gap x y ≤ L*t) :
    gap (A *ᵥ x) (B *ᵥ y) ≤ (√K*L+J)*t := by
  rw [gap,show A *ᵥ x - B *ᵥ y = A *ᵥ (x-y)+(A-B) *ᵥ y by
    rw [mulVec_sub,sub_mulVec];abel,add_mul,mul_assoc]
  refine (energy_triangle _ _).trans (add_le_add ?_ ?_)
  · exact (bounded ha hK _).trans (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))
  refine (Obstruction.action _ _).trans ?_
  have he := mul_le_mul_of_nonneg_left hy (show 0 ≤ normF (A-B) from Real.sqrt_nonneg _)
  rw [mul_left_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left hd hJ)

theorem length_mat (hK : 0 ≤ K) (ha : Bound A K) {x : Vec q} (hx : length x ≤ J*√N) :
    length (A *ᵥ x) ≤ (√K*J)*√N := by
  rw [mul_assoc]
  exact (bounded ha hK _).trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))

theorem one_length (q : ℕ) : length (fun _ : Fin q => (1:ℝ)) = √(q:ℝ) := by
  simp [length,energy]

end RegularCapacity.Extension
end

/-!
# Local estimates for the whole initializer
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}

structure Estimate (P : Code k s) (K M J L : ℝ) : Prop where
  size_nonneg : 0 ≤ J
  lip_nonneg : 0 ≤ L
  size : ∀ {p q} {e : Tape k p q} {A : Mat p q}, Region K M e A →
    length (eval e A P) ≤ J*√(q:ℝ)
  lip : ∀ {p q} {e f : Tape k p q} {A B : Mat p q} {t}, Region K M e A →
    Region K M f B → Change e f A B t → gap (eval e A P) (eval f B P) ≤ L*t

theorem estimate (hK : 0 ≤ K) (hM : 1 ≤ M) (P : Code k s) :
    ∃ J L, Estimate P K M J L := by
  have h0 : 0 ≤ M := zero_le_one.trans hM
  induction P with
  | @one s =>
    refine ⟨M,0,h0,le_rfl,?_,?_⟩
    · intro p q e A h
      rw [eval,one_length]
      cases s
      · exact h.aspect
      · exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hM
    · intros;simp [eval,gap,length,energy]
  | @aux s j =>
    refine ⟨M,1,h0,zero_le_one,?_,?_⟩
    · intro p q e A h;exact h.seed_bound s j
    · intro p q e f A B t _ _ h;rw [one_mul];exact h.aux s j
  | add _ _ hx hy =>
    obtain ⟨J,L,h⟩ := hx
    obtain ⟨J',L',h'⟩ := hy
    refine ⟨J+J',L+L',add_nonneg h.size_nonneg h'.size_nonneg,
      add_nonneg h.lip_nonneg h'.lip_nonneg,?_,?_⟩
    · intro p q e A ha
      rw [add_mul,eval]
      exact (energy_triangle _ _).trans (add_le_add (h.size ha) (h'.size ha))
    · intro p q e f A B t ha hb hd
      rw [add_mul,eval,eval]
      exact (gap_sum _ _ _ _).trans (add_le_add (h.lip ha hb hd) (h'.lip ha hb hd))
  | scale r _ hx =>
    obtain ⟨J,L,h⟩ := hx
    refine ⟨|(r:ℝ)| *J,|(r:ℝ)| *L,mul_nonneg (abs_nonneg _) h.size_nonneg,
      mul_nonneg (abs_nonneg _) h.lip_nonneg,?_,?_⟩
    · intro p q e A ha
      rw [eval,length_scale,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.size ha) (abs_nonneg _)
    · intro p q e f A B t ha hb hd
      rw [eval,eval,gap_scale,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.lip ha hb hd) (abs_nonneg _)
  | pos _ hx =>
    obtain ⟨J,L,h⟩ := hx
    refine ⟨J,L,h.size_nonneg,h.lip_nonneg,?_,?_⟩
    · intro p q e A ha
      exact (length_relu _).trans (h.size ha)
    · intro p q e f A B t ha hb hd
      exact (gap_relu _ _).trans (h.lip ha hb hd)
  | mul _ hx =>
    obtain ⟨J,L,h⟩ := hx
    refine ⟨√K*J,√K*L+J,mul_nonneg (Real.sqrt_nonneg _) h.size_nonneg,
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h.lip_nonneg) h.size_nonneg,?_,?_⟩
    · intro p q e A ha
      exact length_mat hK ha.op (h.size ha)
    · intro p q e f A B t ha hb hd
      exact gap_mat hK h.size_nonneg ha.op (h.size hb) hd.design (h.lip ha hb hd)
  | trans _ hx =>
    obtain ⟨J,L,h⟩ := hx
    refine ⟨√K*J,√K*L+J,mul_nonneg (Real.sqrt_nonneg _) h.size_nonneg,
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h.lip_nonneg) h.size_nonneg,?_,?_⟩
    · intro p q e A ha
      exact length_mat hK (ha.op.transpose hK) (h.size ha)
    · intro p q e f A B t ha hb hd
      exact gap_mat hK h.size_nonneg (ha.op.transpose hK) (h.size hb)
        (by erw [normF_adj A B];exact hd.design) (h.lip ha hb hd)

end RegularCapacity.Extension
end

/-!
# A global extension on the joint space of seeds and matrices
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}
variable {s : Side} {r M J N : ℝ} {A B : Mat p q} {e f : Tape k p q}

def trim (M : ℝ) (e : Tape k p q) : Tape k p q :=
  (fun j => clipBall p (M*√(q:ℝ)) (e.1 j),fun j => clipBall q (M*√(q:ℝ)) (e.2 j))

theorem seed_trim (M : ℝ) (e : Tape k p q) (s : Side) (j : Fin k) :
    seed (trim M e) s j = clipBall _ (M*√(q:ℝ)) (seed e s j) := by
  cases s <;> rfl

theorem trim_fixed (hM : 0 ≤ M) (ha : Region K M e A) : trim M e = e := by
  have h (s : Side) (j : Fin k) : seed (trim M e) s j = seed e s j := by
    rw [seed_trim]
    exact (ball_spec _ (by positivity)).fixed _ (ha.seed_bound s j)
  exact Prod.ext (funext (h .row)) (funext (h .col))

theorem trimmed (hK : 0 ≤ K) (hM : 0 ≤ M) (e : Tape k p q) (A : Mat p q)
    (ha : √(p:ℝ) ≤ M*√(q:ℝ)) : Region K M (trim M e) (clipOp K A) := by
  refine ⟨ha,(cap_spec p q hK).range _,fun s j => ?_⟩
  rw [seed_trim]
  exact (ball_spec _ (by positivity)).range _

theorem Change.trimmed (h : Change e f A B t) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    Change (trim M e) (trim M f) (clipOp K A) (clipOp K B) t := by
  refine ⟨h.nonneg,(mul_le_mul_of_nonneg_right ((cap_spec p q hK).lip _ _)
    (Real.sqrt_nonneg _)).trans h.design,fun s j => ?_⟩
  rw [seed_trim,seed_trim]
  exact ((ball_spec _ (by positivity)).lip _ _).trans (h.aux s j)

def extend (K M : ℝ) (P : Code k s) (e : Tape k p q) (A : Mat p q) : Vec (dim p q s) :=
  if √(p:ℝ) ≤ M*√(q:ℝ) then eval (trim M e) (clipOp K A) P else 0

theorem unchanged (hK : 0 ≤ K) (hM : 0 ≤ M) (ha : Region K M e A) (P : Code k s) :
    extend K M P e A = eval e A P := by
  rw [extend,ite_eq_left ha.aspect,trim_fixed hM ha,(cap_spec p q hK).fixed _ ha.op]

theorem Estimate.global {P : Code k s} (h : Estimate P K M J L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hd : Change e f A B t) : gap (extend K M P e A) (extend K M P f B) ≤ L*t := by
  unfold extend
  split
  · rename_i ha
    exact h.lip (trimmed hK hM _ _ ha) (trimmed hK hM _ _ ha) (hd.trimmed hK hM)
  · simpa [gap,length,energy] using mul_nonneg h.lip_nonneg hd.nonneg

end RegularCapacity.Extension
end
