import RegularCapacity.RationalGame.Mesh
import RegularCapacity.Width.Walk

/-!
# Common denominators of the two projections
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeightGame

open MeasureTheory Filter Topology Set
open GridGame ScaleGame Regret Width
open Minor (Whole)
variable {n j k t u : ℕ} {ε D δ b h : ℝ} {x y z p : Fin n → ℝ}

theorem choice (hx : Sized t x) (hy : Sized u y) (hz : ∀ i, z i = x i ∨ z i = y i) :
    Sized (t+u) z := by
  obtain ⟨d,hd,hD,hx',hy'⟩ := joint hx hy
  refine ⟨d,hd,hD,fun i => ?_⟩
  rcases hz i with hi|hi
  · rw [hi];exact hx' i
  rw [hi];exact hy' i

theorem clip_height (hx : Sized t x) (he : Fits u ε) (hd : Fits u D) :
    Sized (t+u+u) (Regret.clip ε D x) := by
  have h : Sized (t+u) (fun i => max ε (x i)) :=
    choice hx (he.repeat _) fun i => by rcases le_total ε (x i) with h|h <;> simp [h]
  exact choice h (hd.repeat _) fun i => by
    rcases le_total D (max ε (x i)) with h|h <;> simp [Regret.clip,h]

theorem whole_partial {d : ℕ} (hw : ∀ i, Whole (x i*d)) (s : Finset (Fin n)) :
    Whole ((∑ i ∈ s, x i)*d) := by
  rw [Finset.sum_mul]
  rw [← Finset.sum_attach]
  exact Minor.whole_sum (ι := ↥s) (fun i => hw i)

theorem water_height (hn : 0 < n) (hx : Sized t x) : Sized (t+n) (water x) := by
  obtain ⟨d,hd,hD,hx⟩ := hx
  let k := (active x).card
  have hk : 0 < k := Finset.card_pos.mpr (correct_level hn x).1
  have hk' : k ≤ n := by simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_le_univ (active x))
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hq : (↑(d*k) : ℝ) ≤ 2^(t+n) := by
    rw [pow_add,Nat.cast_mul]
    apply mul_le_mul hD _ (by positivity) (by positivity)
    exact_mod_cast hk'.trans (Nat.lt_two_pow_self (n := n)).le
  refine ⟨d*k,Nat.mul_pos hd hk,hq,fun i => ⟨?_,?_⟩⟩
  · have ho : Whole (offset x*(d*k:ℕ)) := by
      rw [offset,Nat.cast_mul,show (active x).card = k from rfl,
        div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ hp.ne',sub_mul,one_mul]
      exact (whole_partial (fun i => (hx i).1) (active x)).sub ⟨d,by simp⟩
    have hu : Whole (x i*(d*k:ℕ)) := by
      rw [Nat.cast_mul,← mul_assoc]
      exact (hx i).1.mul ⟨k,by simp⟩
    rw [water]
    rcases le_total (x i - offset x) 0 with he|he
    · rw [max_eq_right he,zero_mul];exact Minor.zero
    rw [max_eq_left he,sub_mul]
    exact hu.sub ho
  have hw := simplex_bound (water_projects hn x).1 i
  rw [abs_mul,Nat.abs_cast,abs_of_nonneg hw.1]
  exact (mul_le_of_le_one_left (by positivity) hw.2).trans hq

end RegularCapacity.HeightGame
end

/-!
# Rounding resets the denominator of each new direction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeightGame

open MeasureTheory Filter Topology Set
open GridGame ScaleGame Regret Width
open Minor (Whole)
variable {n j k t u : ℕ} {ε D δ b h : ℝ} {x y z p : Fin n → ℝ}

theorem quant_uses (hδ : Fits t δ) (hp : ∀ i, |quant δ p i| ≤ 2^u) :
    Sized (u+t) (quant δ p) := by
  obtain ⟨d,hd,hD,hδ⟩ := hδ
  refine ⟨d,hd,hD.trans (exp_mono (Nat.le_add_left _ _)),fun i => ⟨?_,?_⟩⟩
  · rw [quant,mul_assoc]
    exact (show Whole (⌊p i/δ⌋ : ℝ) from ⟨_,rfl⟩).mul (hδ ()).1
  rw [abs_mul,Nat.abs_cast,pow_add]
  exact mul_le_mul (hp i) hD (by positivity) (by positivity)

structure Budget (n t : ℕ) (ε D : ℝ) : Prop where
  rate : Fits t (Regret.rate n ε D)
  tick : Fits t (Regret.tick n ε D)
  size : 10*majorant ε D ≤ 2^t
  lower : Fits t ε
  upper : Fits t D

theorem quantized (hn : 0 < n) (hs : Setting ε D h) (hb : Budget n t ε D)
    (hg : ∀ i, |p i| ≤ 4*majorant ε D) :
    Sized (t+t) (quant (tick n ε D) p) := by
  apply quant_uses hb.tick
  intro i
  have he := (Regret.mesh hs hn).1
  have hm := (quant_error he.1 p i).trans he.2
  have hu := abs_sub (p i) (p i-quant (tick n ε D) p i)
  rw [sub_sub_cancel] at hu
  linarith only [hu,hm,hg i,hb.size,hs.large.trans (basic hs)]

theorem shift (hn : 0 < n) (hs : Setting ε D h) (hb : Budget n t ε D)
    (hg : ∀ i, |p i| ≤ 4*majorant ε D) (hx : Sized u x) :
    Sized (u+(t+(t+t))+1) (x-rate n ε D • quant (tick n ε D) p) :=
  hx.sub ((quantized hn hs hb hg).scale hb.rate)

end RegularCapacity.HeightGame
end
