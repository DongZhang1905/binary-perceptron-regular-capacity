import RegularCapacity.Canonical.Invariance
import RegularCapacity.GaussianPath.Upper
import RegularCapacity.Action.Observed

/-!
# A single backward interval suffices at every change of price
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Columns Canonical ProbabilityTheory Brownian
open scoped Real
variable {u v w c a C M : ℝ} {T : Test}
open GaussianPath LimitClock
variable {i : Checkpoint} {s : Finset Checkpoint} {l : Checkpoint → ℝ}
variable {G J U S : Test} {R R' B K d x y δ : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}

def Backward (a : ℝ) (p t : ℝ → ℝ) (D : RowData p) (P : Path) :=
  ∀ {x y w R : ℝ} {T S : Test}, 0 ≤ x → x ≤ y → y ≤ 2 → 0 < w →
    0 ≤ R → R ≤ radius w → Ready T R → (∃ C, Growth S C) → Major S T (p y*R) →
      ∃ G J U : Test, Ready G (radius w) ∧ (∃ C, Growth J C) ∧
        Lower J T (radius w-R) ∧ G.f = evolve J.f (qtime p t y-qtime p t x) ∧
        (∃ C, Growth U C) ∧ Major U G (p x*radius w) ∧
        a*meanRow D U.f x ≤ a*meanRow D S.f y + w*(∫ z in Ioc x y, funds P t z)

def price (P : Path) (t : ℝ → ℝ) (x w : ℝ) (s : Finset Checkpoint) (l : Checkpoint → ℝ) :=
  w*remaining P t x + ∑ i ∈ s, l i*capacityAt P.h i

theorem price_shift (he : Evolution a p t D P B)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2)
    (h : qtime p t y = i) (hi : i ∉ s) (hl : 0 ≤ l i) :
    price P t y (w+l i) s l + w*(∫ z in Ioc x y, funds P t z) ≤
      price P t x w (insert i s) l := by
  have hb := remaining_q he (hx.trans hxy)
  rw [h] at hb
  rw [price,price,Finset.sum_insert hi,remaining_add he hx hxy hy]
  linarith only [mul_le_mul_of_nonneg_left hb hl]

theorem strategy (he : Evolution a p t D P B) (hb : Backward a p t D P)
    (ht : FinalCost T M δ) (hx : x ∈ Icc (0:ℝ) 2) (hw : 0 < w)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hs : ∀ i ∈ s, qtime p t x ≤ i) :
    ∃ G U : Test, Ready G (radius w) ∧ (∃ C, Growth U C) ∧ Major U G (p x*radius w) ∧
      Policy s l M w (qtime p t x) G ∧ a*meanRow D U.f x ≤ a*δ + price P t x w s l := by
  induction s using Finset.induction_on_min generalizing x w with
  | empty =>
    have hma : Major T T (p 2*0) := by intro y z; simp
    obtain ⟨G,J,U,hG,⟨_,hJ⟩,hj,hg,hU,hm,he'⟩ :=
      hb hx.1 hx.2 le_rfl hw le_rfl (radius_pos hw).le ht.1 ht.1.growth hma
    rw [sub_zero] at hj
    rw [show qtime p t 2 = 1 from he.clocks.q_shape.endval] at hg
    have hq := he.clocks.q_shape.mem x
    refine ⟨G,U,hG,hU,hm,ht.policy hw hq.1 hq.2 hJ hj hg,?_⟩
    obtain ⟨_,hT⟩ := ht.1.growth
    have hM : meanRow D T.f 2 ≤ δ := by
      apply le_trans (integral_mono_ae (growth_int he hT 2) (integrable_const δ)
        (he.terminal.mono ht.2.2))
      simp
    simpa only [price,remaining,Finset.sum_empty,add_zero] using
      he'.trans (add_le_add (mul_le_mul_of_nonneg_left hM he.pos.le) le_rfl)
  | insert i s hmin ih =>
    have hi : i ∉ s := fun h => (hmin i h).false
    have hli := hl i (Finset.mem_insert_self _ _)
    have hxi := hs i (Finset.mem_insert_self _ _)
    obtain ⟨y,hy,hy'⟩ := hit he hx.2 i.property.2 hxi
    obtain ⟨T',S,hT,hS,hM,hY,hp⟩ := ih (x := y) (w := w+l i)
      ⟨hx.1.trans hy.1,hy.2⟩ (by positivity)
      (fun j hj => hl j (Finset.mem_insert_of_mem hj))
      (fun j hj => hy'.le.trans (hmin j hj).le)
    obtain ⟨G,J,U,hG,⟨_,hJ⟩,hj,hg,hU,hm,he'⟩ :=
      hb hx.1 hy.1 hy.2 hw (radius_pos (by positivity : 0 < w+l i)).le
        (radius_mono hw (le_add_of_nonneg_right hli)) hT hS hM
    rw [hy'] at hY hg
    have ht' := Policy.extend (s := s) hi (fun j hj => (hmin j hj).le) hw hli
      (he.clocks.q_shape.mem x).1 hxi hT hJ hj hg hY
    refine ⟨G,U,hG,hU,hm,ht',?_⟩
    linarith only [he',hp,price_shift (w := w) he hx.1 hy.1 hy.2 hy' hi hli]

end RegularCapacity.Action
end

/-!
# From the backward comparisons to a single feasible Brownian correction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Columns Canonical ProbabilityTheory Brownian
open scoped Real
variable {u v w c a C M : ℝ} {T : Test}
open GaussianPath LimitClock
variable {i : Checkpoint} {s : Finset Checkpoint} {l : Checkpoint → ℝ}
variable {G J U S : Test} {R R' B K d x y δ : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}

theorem weighted (he : Evolution a p t D P B) (hb : Backward a p t D P)
    (hf : ∀ M : ℝ, 0 ≤ M → ∀ δ : ℝ, 0 < δ → ∃ T, FinalCost T M δ) :
    Weighted prior Z a (capacityAt P.h 0) (capacityAt P.h) := by
  intro s l hl w hw M hM δ hδ
  obtain ⟨T,hT⟩ := hf M hM _ (div_pos hδ he.pos)
  have hq : qtime p t 0 = 0 := by rw [qtime,he.clocks.start,zero_mul]
  obtain ⟨G,U,_,_,hm,hp,hb'⟩ := strategy he hb hT (x := 0) ⟨le_rfl,by norm_num⟩ hw hl
    (fun i _ => hq.le.trans i.property.1)
  rw [hq] at hp
  obtain ⟨X,hX⟩ := hp 0 (Submodule.zero_mem _)
  have hmean : mean G.f 0 = G.f 0 := by
    unfold mean
    rw [integral_congr_ae (show (fun ω => G.f ((0:L2) ω)) =ᵐ[Canonical.law] (fun _ => G.f 0) from by
      filter_upwards [Lp.coeFn_zero ℝ 2 Canonical.law] with ω hω; exact congrArg G.f hω)]
    simp
  rw [pin_zero,zero_add,hmean,add_zero] at hX
  have hu : G.f 0 ≤ U.f 0 := by simpa using (hm 0 0)
  rw [meanRow,he.start,integral_dirac,mul_div_cancel₀ _ he.pos.ne',price] at hb'
  have hr := remaining_q he (x := 0) le_rfl
  rw [hq] at hr
  refine ⟨X,?_⟩
  change a*(expense prior w s l X+M*Projection.deficit (Z+X)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (hX.trans hu) he.pos.le,
    hb',mul_le_mul_of_nonneg_left hr hw.le]

end RegularCapacity.Action
end
