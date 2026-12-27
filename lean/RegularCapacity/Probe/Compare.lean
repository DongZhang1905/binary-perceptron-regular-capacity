import RegularCapacity.Probe.Bias

/-!
# One threshold test for every dimension and every admissible tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Probe

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard Obstruction Spline
open Extension (Region gap_sum length_mat gap_scale gap_relu)
open scoped Real
variable {p q k n : ℕ} {s : Side} {P : Code k s}
  {K M J L B δ γ ε t : ℝ} {e : Tape k p q} {A : Mat p q}

structure Checks (P : Code k s) (K M ε δ γ B : ℝ) : Prop where
  nonneg : 0 ≤ B
  zero : ∀ {p q} {e : Tape k p q} {A : Mat p q}, Region K M e A → 0 < q →
    rms q (Readout.eval e A P) < ε/4 → score P δ γ e A = 0
  half : ∀ {p q} {e : Tape k p q} {A : Mat p q}, Region K M e A → 0 < q →
    ε ≤ rms q (Readout.eval e A P) → score P δ γ e A = 1/2
  variation : ∀ {p q} {e : Tape k p q} {A : Mat p q} {h : ℝ},
    Region K M e A → 0 < q → 0 ≤ h → h ≤ 1 →
    Quadratic (h^3*(B*q)) (score P δ γ e A)
      (fun i t => score P δ γ e (change A h i t))

theorem bound_variation (hp : Safe k P) (hk : 0 ≤ K) (hm : 1 ≤ M)
    (hδ : 0 < δ) (hu : δ ≤ 1) (γ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {p q} {e : Tape k p q} {A : Mat p q} {h : ℝ},
      Region K M e A → 0 < q → 0 ≤ h → h ≤ 1 →
      Quadratic (h^3*(B*q)) (score P δ γ e A)
        (fun i t => score P δ γ e (change A h i t)) := by
  obtain ⟨J,D,he⟩ := Extension.estimate hk hm P
  obtain ⟨L,hl,hb⟩ := bias P hk hm
  obtain ⟨U,hU⟩ := soft_smooth δ
  obtain ⟨V,hV⟩ := test_smooth γ
  obtain ⟨T,ht,hT⟩ := hp.stable hk (soft_near hδ hu) hU
  let C := Variation.mapBudget V (meanBudget (M^2) ((L+J)^2) T)
  have hc : 0 ≤ C := by
    have := hV.nonneg
    unfold C Variation.mapBudget meanBudget sqBudget
    positivity
  refine ⟨M^2*(1+C),by positivity,?_⟩
  intro p q e A h hr hq hh h₁
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha : |h| ≤ 1 := by rwa [abs_of_nonneg hh]
  have hp' : (p:ℝ) ≤ M^2*q := dim_sq hr hm .row
  have hq' : (q:ℝ) ≤ M^2*q := dim_sq hr hm .col
  have hj := hT e A hr.op hp' hq' ha
  have hw := hj.spread ha hn (sq_nonneg _) (dim_sq hr hm s) (sq_nonneg _) (hb.energy hl he hr hδ hu)
  have hz : Jet (M^2*q) h C (fun _ : Fin q => score P δ γ e A)
      (fun i t _ => score P δ γ e (change A h i t)) := hw.map ha hV
  obtain ⟨u,v,hz'⟩ := hz.scalar hn hh
  refine ⟨u,v,fun r hr' => (hz' r hr').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  linarith only [hp']

theorem checks (hp : Safe k P) (hk : 0 ≤ K) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ δ γ B, Checks P K M ε δ γ B := by
  obtain ⟨L,hl,hb⟩ := bias P hk hm
  let δ := min 1 ((ε/16)/(L+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := min_le_left _ _
  have ht : L*δ < ε/8 := budget hl (by positivity)
    ((min_le_right _ _).trans_lt (by gcongr; linarith))
  obtain ⟨B,hB,h⟩ := bound_variation hp hk hm hd hu (3*ε/8)
  refine ⟨δ,3*ε/8,B,hB,?_,?_,h⟩
  · intro p q e A hr hq hx
    rw [score_eq]
    apply test_zero (by positivity)
    have hi := (abs_le.mp (hb.gap hr hd hq)).2
    exact pow_le_pow_left₀ (rms_nonneg _ _) (by linarith only [he,ht,hx,hi]) 2
  intro p q e A hr hq hx
  rw [score_eq]
  apply test_half (by positivity)
  have hi := (abs_le.mp (hb.gap hr hd hq)).1
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he,ht,hx,hi]) 2

end RegularCapacity.Probe
end

/-!
# The two Gaussian errors are outputs of bounded-input circuits
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Probe

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard Obstruction Spline
open Extension (Region gap_sum length_mat gap_scale gap_relu)
open scoped Real
variable {p q k n : ℕ} {s : Side} {P : Code k s}
  {K M J L B δ γ ε t : ℝ} {e : Tape k p q} {A : Mat p q}

def residue (P : Code k .col) : Code k .col :=
  .add (.add (.pos P) (.pos (.scale (-1) P))) (.scale (-1) .one)

def short (b : ℚ) (P : Code k .col) : Code k .row :=
  .pos (.add (.scale b .one) (.scale (-1) (.mul P)))

theorem safe_residue {P : Code k .col} (hp : Safe k P) : Safe k (residue P) :=
  .add (.add (.pos hp) (.pos (.scale _ hp))) (.scale _ .one)

theorem safe_short {P : Code k .col} (hp : Safe k P) (hc : Capped P) (b : ℚ) :
    Safe k (short b P) := .pos (.add (.scale _ .one) (.scale _ (.mul hp hc)))

theorem abs_as_sum (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (by linarith),abs_of_nonneg h,add_zero]
  rw [max_eq_right h,max_eq_left (by linarith),abs_of_nonpos h,zero_add]

theorem residue_eval (P : Code k .col) (e : Tape k p q) (A : Mat p q) :
    Readout.eval e A (residue P) = Readout.residual (Readout.eval e A P) := by
  ext j
  simp only [residue,Readout.eval,relu,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Rat.cast_neg,Rat.cast_one,neg_one_mul,abs_as_sum,Readout.residual,sub_eq_add_neg]

theorem short_eval (P : Code k .col) (b : ℚ) (e : Tape k p q) (A : Mat p q) :
    Readout.eval e A (short b P) = Empirical.deficit b (A *ᵥ Readout.eval e A P) := by
  ext j
  simp only [short,Readout.eval,relu,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Rat.cast_neg,Rat.cast_one,mul_one,neg_one_mul,Empirical.deficit,sub_eq_add_neg]
  rfl

theorem measured (P : Code k .col) (b : ℚ) (ε : ℝ) (z : Raw k p q) :
    good b ε P z ↔ rms q (output (residue P) z) < ε ∧ rms q (output (short b P) z) < ε := by
  simp only [good,output,residue_eval,short_eval]
  rfl

theorem lower_margin {b b' : ℝ} {P : Code k .col} {z : Raw k p q} (hb : b' ≤ b)
    (hg : good b ε P z) : good b' ε P z := by
  refine ⟨hg.1,lt_of_le_of_lt (Guard.rms_mono _ ?_) hg.2⟩
  intro j
  simp only [Empirical.deficit,abs_of_nonneg (le_max_right (_:ℝ) 0)]
  exact max_le_max (sub_le_sub hb le_rfl) le_rfl

theorem rational {a : ℝ} (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b : ℚ, 0 < (b:ℝ) ∧ ∀ ε > 0, ∃ k : ℕ, ∃ P : Code k .col, Safe k P ∧ Capped P ∧
      ∀ᶠ w in typical k a, good b ε P w.2 := by
  obtain ⟨d,hd,h₀⟩ := Guard.program ha h
  obtain ⟨b,hb,hl⟩ := exists_rat_btwn hd
  refine ⟨b,hb,fun ε he => ?_⟩
  obtain ⟨k,P,hp,hc,ht⟩ := h₀ ε he
  exact ⟨k,P,hp,hc,ht.mono fun _ => lower_margin hl.le⟩

end RegularCapacity.Probe
end
