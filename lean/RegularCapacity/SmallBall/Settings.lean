import RegularCapacity.SmallBall.Uniform

/-!
# Rational floors and mixture fractions independent of dimension
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Readout
variable {k : ℕ} {a b ε : ℝ}

theorem floor_choice (hb : 0 < b) :
    ∃ r : ℕ, 0 < r ∧ 4/(r:ℝ) ≤ b/2 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (8/b)
  have hp : 0 < (r:ℝ) := lt_trans (by positivity) hr
  refine ⟨r,by exact_mod_cast hp,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [(div_lt_iff₀ hb).mp hr]

theorem fraction (he : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ 1/(H:ℝ) ≤ 1/4 ∧ 1/(H:ℝ) < ε/16 := by
  obtain ⟨H,hH⟩ := exists_nat_gt (max 4 (16/ε))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hH
  have hp : 0 < (H:ℝ) := by linarith
  exact ⟨H,by exact_mod_cast hp,one_div_le_one_div_of_le (by norm_num) ha.le,
    (div_lt_iff₀ hp).mpr (by linarith only [(div_lt_iff₀ he).mp hb])⟩

theorem set_budget (hκ : 0 < κ) (hc : 0 < c) (hb : 0 < b)
    {d θ : ℝ} (hd : d ≤ b/2) (ht : 0 < θ) (hu : θ ≤ 1/4) :
    ∃ γ > 0, Budget κ c b d θ γ := by
  obtain ⟨γ,hg,h⟩ := Repair.choose hκ hc hb ht hu
  have he : (1-θ)*b-b/2 ≤ (1-θ)*b-d := sub_le_sub_left hd _
  exact ⟨γ,hg,h.nonneg,h.upper,h.pos,h.slack.trans he,h.dense.trans
    (mul_le_mul_of_nonneg_right he hκ.le),h.sparse⟩

structure Settings (a κ b ε c K : ℝ) (r H C J : ℕ) (γ : ℝ) : Prop where
  floor : 0 < r
  mix : 0 < H
  small : 1/(H:ℝ) < ε/16
  budget : Budget κ c b (4/r) (1/H) γ
  steps : Plan (|a|+1) K (4/r) (1/r) C J

theorem settings {r : ℕ} (hr : 0 < r) (hd : 4/(r:ℝ) ≤ b/2)
    (hκ : 0 < κ) (hc : 0 < c) (hb : 0 < b) (he : 0 < ε) (a K : ℝ) :
    ∃ H C J γ, Settings a κ b ε c K r H C J γ := by
  obtain ⟨H,hH,hu,hs⟩ := fraction he
  obtain ⟨γ,_,hg⟩ := set_budget hκ hc hb hd (by positivity : 0 < 1/(H:ℝ)) hu
  obtain ⟨C,J,hp⟩ := plan (|a|+1) K (4/r) (by positivity : 0 < 1/(r:ℝ))
  exact ⟨H,C,J,γ,hr,hH,hs,hg,hp⟩

end RegularCapacity.SmallBall
end

/-!
# A uniform near-vertex correction on arrays
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Readout
variable {k : ℕ} {a b ε : ℝ}
variable {r H C J : ℕ} {γ : ℝ}

def patch (r H C J : ℕ) (A : Extension.Mat p q) (v : Vec q) :=
  correctionPoint C J (q^3) (4/r) (1/H) (1/r) A v

def denominator (H C J q : ℕ) := q^3*(C*q)^(J*q^2)*H

structure Good (A : Extension.Mat p q) (c ε : ℝ) (v x : Vec q) : Prop where
  box : InBox x
  floor : ∀ i, c ≤ (A *ᵥ x) i
  near : gap x v ≤ ε/4*√(q:ℝ)
  energy_le : (q:ℝ)-energy x ≤ ε/2*q

theorem Settings.patch_ok (h : Settings a κ b ε c K r H C J γ)
    (he : 0 < ε) (hk : 0 ≤ K) :
    ∀ᶠ d in regime a, ∀ A : Extension.Mat d.1 d.2, Bound A K → Repair.SmallBall A κ c →
      ∀ v : Vec d.2, (∀ j, |v j| = 1) → rms d.2 (Empirical.deficit b (A *ᵥ v)) < γ →
        Good A (2/r) ε v (patch r H C J A v) ∧ Grid (denominator H C J d.2) (patch r H C J A v) := by
  have hr := h.floor
  have hn : Tendsto (fun d : ℕ × ℕ => (d.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  filter_upwards [aspect_bound a,(n_top a).eventually
    (fine_eventually (|a|+1) K h.budget.pos (by positivity : 0 < 1/(r:ℝ))),
    hn.eventually (eventually_gt_atTop (16/ε))] with d hd hf hg
  intro A hA hs v hv ht
  have hq := hd.1
  have hi : 1/((d.2^3:ℕ):ℝ) ≤ ε/16 := by
    push_cast
    apply (one_div_le_one_div_of_le (by positivity : 0 < (d.2:ℝ))
      (show (d.2:ℝ) ≤ (d.2:ℝ)^3 from
        (pow_one _).ge.trans (pow_le_pow_right₀ (by exact_mod_cast hq) (by decide : 1 ≤ 3)))).trans
    rw [div_le_iff₀ (by positivity)];linarith only [(div_lt_iff₀ he).mp hg]
  obtain ⟨hx,hg',hm⟩ := h.steps.spec h.budget (hf d.1 (d.2^3) hd.2 le_rfl)
    (by positivity) hk hA hd.2 hq hs (show InBox v from fun j => (hv j).le)
    ((div_lt_iff₀ (by positivity : 0 < √(d.2:ℝ))).mp ht).le
  have hn' : gap (patch r H C J A v) v ≤ ε/4*√(d.2:ℝ) :=
    hg'.trans (mul_le_mul_of_nonneg_right (by linarith only [h.small,hi,he]) (Real.sqrt_nonneg _))
  refine ⟨⟨hx,fun i => ?_,hn',?_⟩,h.steps.grid (by positivity) h.mix hq A v⟩
  · rw [show 2/(r:ℝ) = 4/r-1/r-1/r by ring];exact hm i
  exact (near_sign_energy hv hn').trans_eq (by ring)

end RegularCapacity.SmallBall
end

/-!
# A rational near-saturated point meeting every Gaussian constraint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SmallBall

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Replacement Empirical Obstruction Repair
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {σ : NNReal} {B K c κ R T ρ t : ℝ}
variable {A : Ω → Extension.Mat p q} {u : Vec p} {X : Ω → ℝ}
open Readout
variable {k : ℕ} {a b ε : ℝ}
variable {r H C J : ℕ} {γ : ℝ}

def corrected (r H C J : ℕ) (P : Code k .col) (z : Raw k p q) : Vec q :=
  patch r H C J (scaled q z.2) (result P z)

/-- All row constraints hold simultaneously, at a margin chosen before
the desired accuracy. The output here can still have fractional entries. -/
theorem gaussian_cube (ha : 0 < a) (h : a < Canonical.value) :
    ∃ r : ℕ, 0 < r ∧ ∀ ε > 0, ∃ k H C J : ℕ, ∃ P : Code k .col, ∃ L : ℝ, ∃ F : Extension.Inputs k,
      Extension.Regular L F ∧ ∀ᶠ w in typical k a,
        let x := corrected r H C J P w.2
        Good (scaled w.1.2 w.2.2) (2/r) ε (result P w.2) x ∧
        Grid (denominator H C J w.1.2) x ∧
        gap (F w.1.1 w.1.2 w.2) x < ε*√(w.1.2:ℝ) := by
  obtain ⟨b,hb,hi⟩ := Extension.regular_initializer ha h
  obtain ⟨κ,hκ⟩ := constants (|a|+1) 1
  obtain ⟨r,hr,hd⟩ := floor_choice hb
  refine ⟨r,hr,fun ε he => ?_⟩
  obtain ⟨H,C,J,γ,hs⟩ := settings hr hd hκ.pos (rate_pos 1) hb he a (level a)
  have hg := hs.budget.pos
  obtain ⟨k,P,L,F,hF,hP⟩ := hi (min (ε/2) γ) (by positivity)
  refine ⟨k,H,C,J,P,L,F,hF,?_⟩
  have ht : Tendsto Sigma.fst (typical k a) (regime a) := high_dim
  filter_upwards [hP,raw_event hκ k,ht.eventually (hs.patch_ok he (level_nonneg _))]
    with w hw hu ho
  obtain ⟨hx,hy⟩ := ho _ hu.1 hu.2 _ hw.1 (lt_min_iff.mp hw.2.2.2).2
  refine ⟨hx,hy,(triangle _ (result P w.2) _).trans_lt ?_⟩
  rw [gap_comm (result P w.2)]
  apply (add_lt_add_of_lt_of_le hw.2.1 hx.near).trans_le
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [min_le_left (ε/2) γ,he]) (Real.sqrt_nonneg _)

end RegularCapacity.SmallBall
end
