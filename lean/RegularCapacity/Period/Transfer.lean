import RegularCapacity.Period.Stability

/-!
# Transfer of the same fixed tape to an arbitrary independent design
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Guard
variable {P : Code k .col} {r : ℚ} {σ : NNReal}
  {E : ℕ × ℕ → Type*} [∀ d, MeasurableSpace (E d)]
  {ν : ∀ d, Measure (E d)} [∀ d, IsProbabilityMeasure (ν d)]
  {G : ∀ d : ℕ × ℕ, E d → Extension.Mat d.1 d.2} {F : Family k}

theorem transfer (hσ : 1 ≤ σ) (hg : ∀ d, SmallBall.Design (ν d) (G d) σ)
    (he : 0 < ε) (hp : Safe k P) (hc : Capped P) (ht : Trusted a P r (ε/4) F) :
    ∀ᶠ z in high (regime a) ν, good r ε P (F z.1.1 z.1.2,fun i j => G z.1 z.2 i j) := by
  let B := |a|+1
  have hm : 1 ≤ toleranceRadius a :=
    (Extension.radius_one a).trans (le_add_of_nonneg_right zero_le_one)
  have hk := SmallBall.bound_nonneg B σ
  obtain ⟨δ,γ,C,h₁⟩ := Probe.checks (Probe.safe_residue hp) hk hm he
  obtain ⟨δ',γ',C',h₂⟩ := Probe.checks (Probe.safe_short hp hc r) hk hm he
  have hn : Tendsto (fun d : ℕ × ℕ => (d.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  have hl := (((Hybrids.error_limit σ B C).comp hn).add
    ((Hybrids.error_limit σ B C').comp hn)).add (ht.2.const_mul 4)
  rw [mul_zero,add_zero,add_zero] at hl
  apply high_iff.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => risk_nonneg) ?_
  filter_upwards [SmallBall.aspect_bound a,ht.1,
    (Hybrids.radius_top.comp hn).eventually (eventually_ge_atTop 2)] with d hd hF hr
  have hG := SmallBall.gaussian (MeasurePreserving.id (matrixLaw d.1 d.2))
  exact Hybrids.both (lt_of_lt_of_le zero_lt_one hσ) (hg d) (Hybrids.widen hG hσ)
    hF hd.1 (le_add_of_nonneg_left (abs_nonneg _)) hd.2 hr h₁ h₂

theorem initializer (ha : 0 < a) (h : a < Canonical.value) :
    ∃ r : ℚ, 0 < (r:ℝ) ∧ ∀ ε > 0, ∃ k : ℕ, ∃ P : Code k .col, Safe k P ∧ Capped P ∧
      ∃ m w : ℕ, ∃ hw : 0 < w, ∃ u : Fin w ≃ Alphabet k m, ∃ T : Bits.Table m,
        Trusted a P r (ε/4) (tape u hw T) := by
  obtain ⟨r,hr,hs⟩ := Probe.rational ha h
  refine ⟨r,hr,fun ε he => ?_⟩
  obtain ⟨k,P,hp,hc,ht⟩ := hs (ε/4/2) (by positivity)
  exact ⟨k,P,hp,hc,freeze ha (by positivity) ht⟩

end RegularCapacity.Period
end

/-!
# A common envelope for the readout estimates and the aspect ratio
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Repair RowTail
variable {D γ t κ C : ℝ} {r V U H W J d : ℕ} {A : Extension.Mat p q} {e : Tape k p q}

theorem envelope (a K M : ℝ) :
    ∃ D, |a| ≤ |D| ∧ K ≤ level D ∧ M ≤ Extension.radius D := by
  have hl := Gaussian.log17
  let D := max |a| (max (K/(16*Real.log 17)) (M^2))
  have hd : |a| ≤ D := le_max_left _ _
  have hk : K/(16*Real.log 17) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hm : M^2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hn := (abs_nonneg a).trans hd
  refine ⟨D,hd.trans (le_abs_self _),?_,?_⟩
  · unfold level Gaussian.level Gaussian.cutoff
    rw [NNReal.coe_one,mul_pow,Real.sq_sqrt (by positivity),abs_of_nonneg hn]
    linarith only [hl,(div_le_iff₀ (by positivity)).mp hk]
  have hs := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_sq_eq_abs] at hs
  unfold Extension.radius
  linarith only [hs,le_abs_self M,Real.sqrt_nonneg D]

theorem region (hK : K ≤ level D) (hM : M ≤ Extension.radius D)
    (he : Hybrids.Allows M e) (ha : Bound A K) :
    Extension.Region (level D) (Extension.radius D) e A :=
  ⟨he.ratio.trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)),ha.mono hK,
    fun s j => (he.inputs s j).trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))⟩

theorem ready (hD : |a| ≤ |D|) (s : Configured D κ c C b ε γ r V U H W J d)
    (he : 0 < ε) (ht : 0 < t) (hp : ∀ᶠ n in regime a, (n.1:ℝ) ≤ V*n.2) :
    ∀ᶠ n in regime a, FamilyReady D ε (level D) γ t d r V U n.1 n.2 := by
  have hr := s.1.pos
  have hg := s.1.budget.pos
  filter_upwards [hp,SmallBall.aspect_bound a,(n_top a).eventually s.2,
    (n_top a).eventually (large_q d he),
    (n_top a).eventually (fine_eventually (|D|+1) (level D) hg ht),
    (n_top a).eventually (fine_eventually (|D|+1) (level D) hg
      (by positivity : 0 < 1/(r:ℝ)))] with n hn ha hS hq hj hδ
  have hm := ha.2.trans (mul_le_mul_of_nonneg_right (add_le_add_left hD 1)
    (Nat.cast_nonneg n.2))
  exact ⟨hn,ha.1,hq.1,hq.2,hS,hm,hδ _ _ hm le_rfl,hj _ _ hm le_rfl⟩

end RegularCapacity.Period
end

/-!
# From two small errors to simultaneous correctness for every permitted read
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Repair RowTail
variable {D γ t κ C : ℝ} {r V U H W J d : ℕ} {A : Extension.Mat p q} {e : Tape k p q}

def threshold (K t : ℝ) := t/(√K+1)

theorem threshold_pos (K : ℝ) (ht : 0 < t) : 0 < threshold K t := by
  unfold threshold;positivity

theorem signed_good (hk : 0 ≤ K) (ht : 0 < t) (P : Code k .col) (X : Rect p q)
    (ha : Bound (scaled q X) K) (hg : good b (threshold K t) P (e,X)) :
    rms q (Readout.residual (Readout.eval e (scaled q X) P)) < t ∧
    rms q (Empirical.deficit b (scaled q X *ᵥ roundedSigns P e (scaled q X))) < t := by
  let x : Vec q := Readout.eval e (scaled q X) P
  obtain ⟨h₁,h₂⟩ := hg
  change rms q (Readout.residual x) < threshold K t at h₁
  change rms q (Empirical.deficit b (scaled q X *ᵥ x)) < threshold K t at h₂
  have h₀ : threshold K t ≤ t := div_le_self ht.le (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  refine ⟨h₁.trans_le h₀,?_⟩
  apply (Readout.deficit_bound hk ha b q (Readout.sign x) x).trans_lt
  rw [Readout.residual_eq]
  exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (Real.sqrt_nonneg _))
    h₂).trans_eq (by rw [← add_one_mul,threshold,mul_div_cancel₀ _ (by positivity)])

theorem same_gap (x : Vec n) : gap x x = 0 := by
  simp [gap,length,energy]

theorem valid (s : Setup D b ε κ c C r V U H W J d γ) (P : Code k .col) (X : Rect p q)
    (he : 0 < ε) (hC : 0 < C) (hL : Precision.estimate D P L)
    (ht : t = tolerance (level D) ε γ)
    (hR : FamilyReady D ε (level D) γ (jitter L t) d r V U p q)
    (hr : Extension.Region (level D) (Extension.radius D) e (scaled q X))
    (ha : Color.Rows (scaled q X) C) (hs : Repair.SmallBall (scaled q X) κ c)
    (hg : good b (threshold (level D) t) P (e,X)) (hk : √(level D) ≤ q)
    (hq : 2 ≤ (q:ℝ)) (Y : Answers p q) (hy : Precision.Reads X Y) :
    ∀ i, 1/(r:ℝ) ≤ (scaled q X *ᵥ
      Routine.compute ⟨P,r,V,U,H,W,J,d⟩ (observed Y) e) i := by
  have ht' : 0 < t := ht.symm ▸ tolerance_pos he s.budget.pos _
  have hj := jitter_pos hL.1 ht'
  have hp := hR.2.1
  obtain ⟨hx,hd⟩ := signed_good (level_nonneg D) ht' P X hr.op hg
  have hz : gap (roundedSigns P e (scaled q X)) (roundedSigns P e (scaled q X)) <
      t*√(q:ℝ) := by rw [same_gap];positivity
  have hf : AccurateSeed (jitter L t) e e := fun i j => by rw [same_gap]; positivity
  have hv := Precision.point s he hC hL ht hR hr ha hs hz hx hd
  exact (hv _ _ (hy.close hr.op hk hq) hf).1

end RegularCapacity.Period
end

/-!
# Uniform recovery for the fixed bits and all admissible readings
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
open Repair RowTail
variable {D γ t κ C : ℝ} {r V U H W J d : ℕ} {A : Extension.Mat p q} {e : Tape k p q}
variable {σ : NNReal} {P : Code k .col} {b₀ : ℚ} {F : Family k}
  {E : ℕ × ℕ → Type*} [∀ d, MeasurableSpace (E d)]
  {ν : ∀ d, Measure (E d)} [∀ d, IsProbabilityMeasure (ν d)]
  {G : ∀ d : ℕ × ℕ, E d → Extension.Mat d.1 d.2}

def raw (X : Extension.Mat p q) : Rect p q := fun i j => X i j

def Complete (b : ℝ) (s : Routine k) (F : Family k) (X : Extension.Mat p q) : Prop :=
  ∀ Y : Answers p q, Precision.Reads (raw X) Y → ∀ i,
    b ≤ (scaled q (raw X) *ᵥ s.compute (observed Y) (F p q)) i

theorem recover (hσ : 1 ≤ σ) (hg : ∀ d, SmallBall.Design (ν d) (G d) σ)
    (hD : |a| ≤ |D|) (hK : SmallBall.bound (|a|+1) σ ≤ level D)
    (hM : toleranceRadius a ≤ Extension.radius D)
    (hc : SmallBall.Constants (|a|+1) σ κ) (hC : 0 < C) (hL : RowTail.Large σ C)
    (hp : ∀ᶠ n in regime a, (n.1:ℝ) ≤ V*n.2)
    (s : Configured D κ (SmallBall.rate σ) C b₀ 1 γ r V U H W J d)
    (hT : t = tolerance (level D) 1 γ) (hP : Guard.Safe k P) (hB : Guard.Capped P)
    (hF : Trusted a P b₀ (threshold (level D) t/4) F) :
    ∀ᶠ z in high (regime a) ν,
      Complete (1/r) ⟨P,r,V,U,H,W,J,d⟩ F (G z.1 z.2) := by
  obtain ⟨L,hl⟩ := sensitivity D P
  have ht : 0 < t := hT.symm ▸ tolerance_pos zero_lt_one s.1.budget.pos _
  have hn : Tendsto (fun n : ℕ × ℕ => (n.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  have hr := ready hD s zero_lt_one (jitter_pos hl.1 ht) hp
  have hv := transfer hσ hg (threshold_pos _ ht) hP hB hF
  have hs := SmallBall.array (lt_of_lt_of_le zero_lt_one hσ) hg hc
  filter_upwards [hv,hs,RowTail.rows_high hg hL a,high_dim.eventually hF.1,
    high_dim.eventually hr,high_dim.eventually (hn.eventually (eventually_ge_atTop (√(level D)))),
    high_dim.eventually (hn.eventually (eventually_ge_atTop 2))] with z hz hA hb he hR hk hq
  exact valid s.1 P (raw (G z.1 z.2)) zero_lt_one hC hl hT hR
    (region hK hM he hA.1) hb hA.2.relax hz hk hq

end RegularCapacity.Period
end
