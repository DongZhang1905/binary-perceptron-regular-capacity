import RegularCapacity.RowTail.Excess

/-!
# From positive-part sums to every coordinate subset
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}

def Large (σ : NNReal) (C : ℝ) := slack+16 ≤ theta σ*C^2

theorem large (σ : NNReal) : ∃ C : ℕ, 0 < C ∧ Large σ C := by
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.sqrt ((slack+16)/theta σ))
  have hc := lt_of_le_of_lt (Real.sqrt_nonneg _) hC
  exact ⟨C,by exact_mod_cast hc,(div_le_iff₀' (theta_pos _)).mp (Real.sqrt_le_iff.mp hC.le).2⟩

theorem partial_bound (hc : Large σ C) {x : Vec q} {S : Finset (Fin q)}
    (hs : (S.card:ℝ) ≤ width q j) (ht : total σ j x ≤ threshold q j) :
    (∑ l ∈ S, (x l)^2) ≤ C^2*height j*width q j := by
  have hh : theta σ * (∑ l ∈ S, (x l)^2) ≤ 4*j*S.card + total σ j x := by
    have he : (∑ l ∈ S, (theta σ*(x l)^2-4*j)) ≤ total σ j x := by
      refine (Finset.sum_le_sum (g := fun l => excess σ j (x l)) fun l _ => le_max_left _ _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at he
    linarith only [he]
  apply le_of_mul_le_mul_left _ (theta_pos σ)
  apply hh.trans
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg (height_pos j).le (width_positive q j))
  unfold threshold at ht
  unfold height at *
  linarith only [hm,ht,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) j),width_positive q j]

end RegularCapacity.RowTail
end

/-!
# From the row event to the scaled matrix
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}

theorem Event.rows {A : Extension.Mat p q} (he : Event σ A)
    (hc : Large σ C) (hq : 0 < q) : Rows (SmallBall.scale A) C := by
  intro j S hs i
  rw [mask_energy]
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.sum_empty]
    unfold height;positivity
  have hs' : 1 ≤ width q j := (show (1:ℝ) ≤ S.card by exact_mod_cast (Finset.card_pos.mpr h)).trans hs
  have hp := partial_bound hc hs (he i j hs')
  simp only [SmallBall.scale,Matrix.smul_apply,smul_eq_mul,mul_pow,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg q),← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (q:ℝ)⁻¹)).trans_eq
  unfold width;field_simp

theorem rows_risk [IsProbabilityMeasure μ] (h : SmallBall.Design μ A σ)
    (hc : Large σ C) (hq : 0 < q) (hp : (p:ℝ) ≤ B*q) :
    risk μ (fun ω => Rows (SmallBall.scale (A ω)) C) ≤ B/q :=
  risk_transfer (finite h hq hp) (fun _ he => he.rows hc hq)

theorem rows_high {E : ℕ × ℕ → Type*} [∀ d, MeasurableSpace (E d)]
    {ν : ∀ d, Measure (E d)} [∀ d, IsProbabilityMeasure (ν d)]
    {G : ∀ d : ℕ × ℕ, E d → Extension.Mat d.1 d.2}
    (hg : ∀ d, SmallBall.Design (ν d) (G d) σ) (hc : Large σ C) (a : ℝ) :
    ∀ᶠ w in high (regime a) ν, Rows (SmallBall.scale (G w.1 w.2)) C := by
  apply high_iff.mpr
  have hn : Tendsto (fun d : ℕ × ℕ => (d.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  have ht : Tendsto (fun d : ℕ × ℕ => (|a|+1)/(d.2:ℝ)) (regime a) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => risk_nonneg) ?_
  filter_upwards [SmallBall.aspect_bound a] with d hd
  exact rows_risk (hg _) hc hd.1 hd.2

theorem gaussian (hc : Large 1 C) (k : ℕ) (a : ℝ) :
    ∀ᶠ w in Readout.typical k a, Rows (scaled w.1.2 w.2.2) C := by
  have hg (d : ℕ × ℕ) : SmallBall.Design (Readout.experiment k d.1 d.2) (fun z => of z.2) 1 :=
    SmallBall.gaussian (G := Prod.snd) measurePreserving_snd
  exact rows_high hg hc a

end RegularCapacity.RowTail
end

/-!
# Keeping the rounded output close to a prescribed map
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}
open Readout
variable {k d r H J : ℕ} {a b ε : ℝ} {x v y z : Vec q}

def accuracy (ε : ℝ) (d : ℕ) := min (ε/2) (1/(4:ℝ)^d)

theorem accuracy_pos (he : 0 < ε) (d : ℕ) : 0 < accuracy ε d := by
  unfold accuracy;positivity

theorem residual {A : Extension.Mat p q} (hx : SmallBall.Good A b (accuracy ε d) v x) :
    (q:ℝ) - energy x ≤ Color.width q d := by
  apply hx.energy_le.trans
  have ht : accuracy ε d / 2 ≤ 1/(4:ℝ)^d := by
    unfold accuracy
    linarith only [min_le_right (ε/2) (1/(4:ℝ)^d),show 0 ≤ 1/(4:ℝ)^d by positivity]
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg q)).trans_eq (by unfold Color.width;ring)

theorem near {A : Extension.Mat p q} (_he : 0 < ε) (hq : 7 ≤ (ε/4)*√(q:ℝ))
    (hd : 1/(4:ℝ)^d ≤ ε^2/16) (hx : SmallBall.Good A b (accuracy ε d) v x)
    (hy : Rounded A x y t) (hz : gap z x < accuracy ε d * √(q:ℝ)) :
    gap z y < ε*√(q:ℝ) := by
  have hs : √((q:ℝ)-energy x) ≤ (ε/4)*√(q:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,(residual hx).trans ?_⟩
    rw [Color.width,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [show (q:ℝ)/4^d = (1/(4:ℝ)^d)*q by ring]
    exact mul_le_mul_of_nonneg_right (hd.trans_eq (by ring)) (Nat.cast_nonneg q)
  apply (triangle z x y).trans_lt
  rw [gap_comm x y]
  apply (add_lt_add_of_lt_of_le hz hy.dist).trans_le
  have hh : accuracy ε d ≤ ε/2 := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (q:ℝ)),hs,hq]

theorem large_q (d : ℕ) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (4:ℝ)^d ≤ q ∧ 7 ≤ (ε/4)*√(q:ℝ) := by
  have ht : Tendsto (fun q : ℕ => √(q:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((4:ℝ)^d)),
    ht.eventually (eventually_ge_atTop (7/(ε/4)))] with q hh hn
  exact ⟨hh,(div_le_iff₀' (by positivity)).mp hn⟩

theorem aspect_nat (a : ℝ) : ∃ B : ℕ, 1 ≤ (B:ℝ) ∧
    ∀ᶠ d in regime a, (d.1:ℝ) ≤ B*d.2 := by
  obtain ⟨B,hB⟩ := exists_nat_gt (|a|+1)
  refine ⟨B,by linarith [abs_nonneg a],?_⟩
  filter_upwards [SmallBall.aspect_bound a] with n hn
  exact hn.2.trans (mul_le_mul_of_nonneg_right hB.le (Nat.cast_nonneg _))

end RegularCapacity.RowTail
end

/-!
# A fixed Gaussian algorithm with simultaneous positive margins
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RowTail

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Color
variable {j : ℕ} {C : ℝ}
open Readout
variable {k d r H J : ℕ} {a b ε : ℝ} {x v y z : Vec q}

/-- All parameters and the readout syntax are fixed across dimensions. -/
structure Solver (k : ℕ) where
  code : Code k .col
  B : ℕ
  C : ℕ
  d : ℕ
  r : ℕ
  H : ℕ
  F : ℕ
  J : ℕ

def Solver.eval (s : Solver k) (z : Raw k p q) :=
  Color.complete s.B s.C s.d (scaled q z.2) (SmallBall.corrected s.r s.H s.F s.J s.code z)

theorem Solver.signs (s : Solver k) (z : Raw k p q) (i : Fin q) : |s.eval z i| = 1 :=
  Readout.sign_abs _ _

def Succeeds (b ε : ℝ) (s : Solver k) (F : Extension.Inputs k) (z : Raw k p q) :=
  (∀ i, b ≤ (scaled q z.2 *ᵥ s.eval z) i) ∧ gap (F p q z) (s.eval z) < ε*√(q:ℝ)

theorem gaussian_signs (ha : 0 < a) (h : a < Canonical.value) :
    ∃ r : ℕ, 0 < r ∧ ∀ ε > 0, ∃ k : ℕ, ∃ s : Solver k, ∃ L : ℝ, ∃ F : Extension.Inputs k,
      Extension.Regular L F ∧ ∀ᶠ w in typical k a, Succeeds (1/r) ε s F w.2 := by
  obtain ⟨r,hr,hi⟩ := SmallBall.gaussian_cube ha h
  obtain ⟨B,hB,hp⟩ := aspect_nat a
  obtain ⟨C,hC,hc⟩ := large 1
  have hc' : 0 < (C:ℝ) := by positivity
  refine ⟨r,hr,fun ε he => ?_⟩
  obtain ⟨d,hd,ht⟩ := choose_scale B hc' (by positivity : 0 < 1/(r:ℝ))
    (by positivity : 0 < ε^2/16)
  obtain ⟨k,H,W,J,P,L,F,hF,hP⟩ := hi _ (accuracy_pos he d)
  let s : Solver k := ⟨P,B,C,d,r,H,W,J⟩
  refine ⟨k,s,L,F,hF,?_⟩
  have hf : Tendsto Sigma.fst (typical k a) (regime a) := high_dim
  have hn := (n_top a).comp hf
  filter_upwards [hP,gaussian hc k a,hf.eventually hp,hn.eventually ht,
    hn.eventually (large_q d he)] with w hw hs hdim hround hq
  obtain ⟨hx,_,hg⟩ := hw
  have hdata : Data (scaled w.1.2 w.2.2) (SmallBall.corrected r H W J P w.2) B C d :=
    ⟨hdim,hB,hc',hx.box,hs,residual hx,hq.1⟩
  have hy := hround _ _ _ hdata
  refine ⟨fun i => ?_,near he hq.2 hd hx hy hg⟩
  exact (show 1/(r:ℝ) = 2/r-1/r by ring).trans_le (hy.recover hx.floor i)

end RegularCapacity.RowTail
end
