import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Retiming the finite game

C(t) is cumulative column variance still available, and B i is the
total row cost after grid point i. The first interval may absorb surplus.
Last level times allow plateaus of C, including a terminal plateau at zero.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open Set

variable {C : ℝ → ℝ} {B t τ : ℕ → ℝ} {n : ℕ}

structure Clock (C : ℝ → ℝ) : Prop where
  continuous : ContinuousOn C (Icc 0 1)
  decreasing : AntitoneOn C (Icc 0 1)
  terminal : C 1 = 0

structure Grid (B t : ℕ → ℝ) (n : ℕ) : Prop where
  positive : 0 < n
  start : t 0 = 0
  finish : t n = 1
  ordered : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j
  costs : ∀ i j, i ≤ j → j ≤ n → B j ≤ B i
  terminal : B n = 0

structure Schedule (C : ℝ → ℝ) (B t τ : ℕ → ℝ) (n : ℕ) : Prop where
  start : τ 0 = 0
  finish : τ n = 1
  ordered : ∀ i j, i ≤ j → j ≤ n → τ i ≤ τ j
  early : ∀ i ≤ n, t i ≤ τ i
  drops : ∀ i < n, B i - B (i+1) ≤ C (τ i) - C (τ (i+1))

theorem Grid.range (h : Grid B t n) {i : ℕ} (hi : i ≤ n) : t i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · simpa only [h.start] using h.ordered 0 i (Nat.zero_le i) hi
  · simpa only [h.finish] using h.ordered i n hi le_rfl

theorem Clock.last_time (h : Clock C) {r s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : 0 ≤ r) (hcap : r ≤ C s) :
    ∃ q, IsGreatest {x | x ∈ Icc (0 : ℝ) 1 ∧ C x = r} q ∧ s ≤ q := by
  have hc := h.continuous.mono (Icc_subset_Icc hs.1 le_rfl)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hs.2 hc
    (show r ∈ Icc (C 1) (C s) from ⟨by rw [h.terminal];exact hr,hcap⟩)
  have hm : u ∈ {x | x ∈ Icc (0 : ℝ) 1 ∧ C x = r} := ⟨⟨hs.1.trans hu.1,hu.2⟩,he⟩
  have hcomp : IsCompact {x | x ∈ Icc (0 : ℝ) 1 ∧ C x = r} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq h.continuous
      (continuousOn_const (c := r))) fun _ hx => hx.1
  obtain ⟨q,hq⟩ := hcomp.exists_isGreatest ⟨u,hm⟩
  exact ⟨q,hq,hu.1.trans (hq.2 hm)⟩

theorem Clock.retime (h : Clock C) (g : Grid B t n)
    (hf : ∀ i ≤ n, B i ≤ C (t i)) :
    ∃ τ, Schedule C B t τ n ∧ (∀ i, 0 < i → i ≤ n → C (τ i) = B i) := by
  have hex : ∀ i : ℕ, ∃ q, i ≤ n →
      IsGreatest {x | x ∈ Icc (0 : ℝ) 1 ∧ C x = B i} q ∧ t i ≤ q := by
    intro i
    by_cases hi : i ≤ n
    · have hb : 0 ≤ B i := g.terminal ▸ g.costs i n hi le_rfl
      obtain ⟨q,hq⟩ := h.last_time (g.range hi) hb (hf i hi)
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun h' => (hi h').elim⟩
  choose q hq using hex
  let τ := fun i : ℕ => if i = 0 then (0 : ℝ) else q i
  have ht : ∀ i, 0 < i → τ i = q i := fun _ hi => ite_eq_right hi.ne'
  have tight : ∀ i, 0 < i → i ≤ n → C (τ i) = B i := by
    intro i hi hn
    rw [ht i hi]
    exact (hq i hn).1.1.2
  have h0 : τ 0 = 0 := by simp [τ]
  have early : ∀ i ≤ n, t i ≤ τ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl|hp
    · rw [h0,g.start]
    · rw [ht i hp]; exact (hq i hi).2
  have ordered : ∀ i j, i ≤ j → j ≤ n → τ i ≤ τ j := by
    intro i j hij hj
    rcases Nat.eq_zero_or_pos i with rfl|hp
    · rw [h0]; exact (g.range hj).1.trans (early j hj)
    rw [ht i hp,ht j (hp.trans_le hij)]
    have hi := hij.trans hj
    obtain ⟨⟨hri,hei⟩,_⟩ := (hq i hi).1
    obtain ⟨⟨hrj,hej⟩,hmax⟩ := (hq j hj).1
    by_contra! hlt
    have hle := h.decreasing hrj hri hlt.le
    have he : C (q i) = B j := le_antisymm (hle.trans hej.le) ((g.costs i j hij hj).trans hei.ge)
    exact hlt.not_ge (hmax (show q i ∈ {x | x ∈ Icc (0 : ℝ) 1 ∧ C x = B j} from ⟨hri,he⟩))
  refine ⟨τ,⟨h0,?_,ordered,early,?_⟩,tight⟩
  · have hn := early n le_rfl
    rw [g.finish] at hn
    apply le_antisymm _ hn
    rw [ht n g.positive]
    exact (hq n le_rfl).1.1.1.2
  · intro i hi
    rw [tight (i+1) (Nat.succ_pos _) hi]
    rcases Nat.eq_zero_or_pos i with rfl|hp
    · have hb := hf 0 (Nat.zero_le n)
      rw [g.start] at hb
      rw [h0]
      exact sub_le_sub hb le_rfl
    · rw [tight i hp hi.le]


theorem Schedule.feasible (s : Schedule C B t τ n) (h : Clock C) (g : Grid B t n) :
    ∀ i ≤ n, B i ≤ C (t i) := by
  have tail : ∀ i ≤ n, B i ≤ C (τ i) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => rw [s.finish,g.terminal,h.terminal]
    | of_succ k hk ih => linarith [s.drops k hk]
  intro i hi
  have hr : τ i ∈ Icc (0 : ℝ) 1 := by
    have he := s.ordered i n hi le_rfl
    rw [s.finish] at he
    exact ⟨(g.range hi).1.trans (s.early i hi),he⟩
  exact (tail i hi).trans (h.decreasing (g.range hi) hr (s.early i hi))

theorem tail_iff_cellwise (h : Clock C) (g : Grid B t n) :
    (∀ i ≤ n, B i ≤ C (t i)) ↔ ∃ τ, Schedule C B t τ n := by
  constructor
  · intro hc
    obtain ⟨τ,s,_⟩ := h.retime g hc
    exact ⟨τ,s⟩
  · rintro ⟨τ,s⟩
    exact s.feasible h g

/-- Apply the covariance lower bound on the resampled intervals. -/
theorem Schedule.norm_bound (s : Schedule C B t τ n) {a : ℝ} (ha : 0 ≤ a)
    {u g : ℕ → ℝ} (hu : ∀ i < n, B i - B (i+1) = a * (u i)^2)
    (hg : ∀ i < n, Real.sqrt (C (τ i) - C (τ (i+1))) ≤ g i) :
    ∀ i < n, Real.sqrt a * u i ≤ g i := by
  intro i hi
  apply le_trans _ (hg i hi)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt ha,← hu i hi]
  exact s.drops i hi

end RegularCapacity.Retiming
end
