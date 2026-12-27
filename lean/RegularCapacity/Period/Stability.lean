import RegularCapacity.Period.Symmetry

/-!
# Both loss channels are stable under a small change of tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
variable {e f : Tape k p q} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) {s : Side}

variable {P : Code k s} {A : Rect p q}

theorem close_tape (he : AccurateSeed δ e f) (hd : 0 < δ) :
    Nearby (scaled q A) (scaled q A) e f δ := by
  refine ⟨by positivity,?_,he⟩
  simp [normF,frobSq,energy]
  positivity

theorem loss_margin (P : Code k s) (hk : 0 ≤ K) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ d > 0, ∀ {p q : ℕ} {e f : Tape k p q} {A : Rect p q} {δ : ℝ}, 0 < q →
      Extension.Region K M e (scaled q A) → AccurateSeed δ e f → 0 < δ → δ ≤ 1 → δ ≤ d →
      rms q (output P (e,A)) < ε/2 → rms q (output P (f,A)) < ε := by
  obtain ⟨J,L,h⟩ := Extension.estimate (sq_nonneg (√K+1)) (by linarith : 1 ≤ M+1) P
  have hl := h.lip_nonneg
  refine ⟨(ε/4)/(L+1),by positivity,?_⟩
  intro p q e f A δ hq hr hδ hd hu hb hx
  have hn : normF (scaled q A-scaled q A) ≤ 1 := by simp [normF,frobSq,energy]
  have hc := close_tape (A := A) hδ hd
  have ht := h.lip (grow_region hr) (protected_region hr hk hc hu hn) hc
  have hs := budget hl (half_pos he)
    (hb.trans_lt (div_lt_div_of_pos_right (by linarith) (by positivity)))
  have hh := near_length (output P (f,A)) (output P (e,A))
  rw [gap_comm] at hh
  have hp : 0 < √(q:ℝ) := by positivity
  rw [rms,div_lt_iff₀ hp] at hx ⊢
  unfold output at hh hx ⊢
  linarith only [hh,hx,ht,mul_lt_mul_of_pos_right hs hp]

theorem stable (P : Code k .col) (b : ℚ) (hk : 0 ≤ K) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ {p q : ℕ} {e f : Tape k p q} {A : Rect p q}, 0 < q →
      Extension.Region K M e (scaled q A) → AccurateSeed δ e f →
      good b (ε/2) P (e,A) → good b ε P (f,A) := by
  obtain ⟨d,hd,h₁⟩ := loss_margin (Probe.residue P) hk hm he
  obtain ⟨t,ht,h₂⟩ := loss_margin (Probe.short b P) hk hm he
  let δ := min 1 (min d t)
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := min_le_left _ _
  refine ⟨δ,⟨hδ,hu⟩,?_⟩
  intro p q e f A hq hr hx hg
  rw [Probe.measured] at hg ⊢
  exact ⟨h₁ hq hr hx hδ hu ((min_le_right _ _).trans (min_le_left _ _)) hg.1,
    h₂ hq hr hx hδ hu ((min_le_right _ _).trans (min_le_right _ _)) hg.2⟩

end RegularCapacity.Period
end

/-!
# Only the seed is used to choose the two permutations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
variable {e f : Tape k p q} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) {s : Side}
open Hybrids (Allows)
variable {P : Code k .col} {r : ℚ}

def Aligned (δ : ℝ) (e f : Tape k p q) :=
  ∃ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)), AccurateSeed δ (shuffle σ τ e) f

def Event (P : Code k .col) (r : ℚ) (K M δ ε : ℝ) (f : Tape k p q) (z : Raw k p q) :=
  0 < q ∧ Extension.Region K M z.1 (scaled q z.2) ∧ Aligned δ z.1 f ∧ good r (ε/2) P z

theorem safe_inputs (hu : δ ≤ 1) {z : Raw k p q} (hz : Event P r K M δ ε f z) :
    Allows (M+1) f := by
  obtain ⟨_,hr,⟨σ,τ,h⟩,_⟩ := hz
  have hs := seed_cost hr (accurate_back σ τ h) hu
  refine ⟨hs.ratio,fun s j => ?_⟩
  have ht := hs.inputs s j
  rwa [shuffle_eq,length_perm] at ht

theorem frozen (P : Code k .col) (r : ℚ) (f : Tape k p q)
    (hs : ∀ {e g : Tape k p q} {A : Rect p q}, 0 < q →
      Extension.Region K M e (scaled q A) → AccurateSeed δ e g →
      good r (ε/2) P (e,A) → good r ε P (g,A)) :
    risk (matrixLaw p q) (fun X => good r ε P (f,X)) ≤
      risk (experiment k p q) (Event P r K M δ ε f) := by
  have hm : MeasurableSet {X : Rect p q | good r ε P (f,X)} :=
    (measurable_const.prodMk measurable_id) (good_meas P r ε p q)
  apply sections hm
  intro e
  by_cases hx : Aligned δ e f
  · obtain ⟨σ,τ,h⟩ := hx
    refine ⟨reorder σ τ,reorder_law σ τ,fun X hX => ?_⟩
    have hi := hs hX.1 hX.2.1 (accurate_back σ τ h) hX.2.2.2
    have he : shuffle σ τ (shuffle σ.symm τ.symm f) = f := by
      ext j i <;> simp [shuffle]
    have ht := (shuffle_good σ τ P r (shuffle σ.symm τ.symm f,X) ε).mpr hi
    simpa only [he] using ht
  exact ⟨id,MeasurePreserving.id _,fun _ hz => False.elim (hx hz.2.2.1)⟩

end RegularCapacity.Period
end

/-!
# A single periodic tape succeeds with high probability for Gaussian designs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
variable {e f : Tape k p q} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) {s : Side}
open Hybrids (Allows)
variable {P : Code k .col} {r : ℚ}
abbrev Family (k : ℕ) := ∀ p q : ℕ, Tape k p q
def toleranceRadius (a : ℝ) := Extension.radius a+1

def Trusted (a : ℝ) (P : Code k .col) (r : ℚ) (ε : ℝ) (F : Family k) : Prop :=
  (∀ᶠ d in regime a, Allows (toleranceRadius a) (F d.1 d.2)) ∧
    Tendsto (fun d : ℕ × ℕ => risk (matrixLaw d.1 d.2)
      (fun X => good r ε P (F d.1 d.2,X))) (regime a) (𝓝 0)

theorem freeze (ha : 0 < a) (he : 0 < ε)
    (hp : ∀ᶠ z in typical k a, good r (ε/2) P z.2) :
    ∃ m w : ℕ, ∃ hw : 0 < w, ∃ u : Fin w ≃ Alphabet k m, ∃ T : Bits.Table m,
      Trusted a P r ε (tape u hw T) := by
  obtain ⟨δ,hd,hs⟩ := stable P r (level_nonneg a) (Extension.radius_one a) he
  obtain ⟨m,T,hT⟩ := Bits.choose_table (by have := hd.1; positivity :
    0 < (δ/2)^2/(|a|+1))
  let w := Fintype.card (Alphabet k m)
  have hw : 0 < w := Fintype.card_pos
  let u : Fin w ≃ Alphabet k m := (Fintype.equivFin _).symm
  let F := tape u hw T
  let H (d : ℕ × ℕ) := Event P r (level a) (Extension.radius a) δ ε (F d.1 d.2)
  have hh : ∀ᶠ z in typical k a, H z.1 z.2 := by
    filter_upwards [high_dim.eventually (SmallBall.aspect_bound a),Extension.typical_region ha k,
      couple u hw ha hd.1 hT,hp] with z hm hr hc hz
    exact ⟨hm.1,hr,hc,hz⟩
  have ht : Tendsto (fun d : ℕ × ℕ => risk (experiment k d.1 d.2) (H d))
      (regime a) (𝓝 0) := high_iff.mp hh
  refine ⟨m,w,hw,u,T,?_,?_⟩
  · filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with d h
    obtain ⟨z,hz⟩ := exists_section _ h
    exact safe_inputs hd.2 hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => risk_nonneg) (fun d => ?_)
  exact frozen P r (F d.1 d.2) hs

end RegularCapacity.Period
end
