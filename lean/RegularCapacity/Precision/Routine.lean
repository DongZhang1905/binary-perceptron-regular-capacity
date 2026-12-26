import RegularCapacity.Precision.Jitter

/-!
# Correctness for every matrix and seed in the specified error balls
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ t : ℝ} {H W J : ℕ}
open RowTail
variable {r V U d : ℕ}

structure Routine (k : ℕ) where
  program : Code k .col
  r : ℕ
  V : ℕ
  U : ℕ
  H : ℕ
  W : ℕ
  J : ℕ
  d : ℕ

def Routine.compute (s : Routine k) (B : Extension.Mat p q) (f : Tape k p q) :=
  polish s.r s.V s.U s.H s.W s.J s.d B (roundedSigns s.program f B)

theorem Routine.signs (s : Routine k) (B : Extension.Mat p q) (f : Tape k p q) (i : Fin q) :
    |s.compute B f i| = 1 := Readout.sign_abs _ _

def AccurateSeed (δ : ℝ) (e f : Tape k p q) :=
  ∀ s j, gap (seed e s j) (seed f s j) ≤ δ*√(q:ℝ)

def Robust (b ε δ : ℝ) (s : Routine k) (z : Vec q) (e : Tape k p q) (A : Extension.Mat p q) :=
  ∀ B f, Close A B → AccurateSeed δ e f →
    (∀ i, b ≤ (A *ᵥ s.compute B f) i) ∧ gap z (s.compute B f) < ε*√(q:ℝ)

theorem point {P : Code k .col} (s : Setup a b ε κ c C r V U H W J d γ)
    (he : 0 < ε) (hC : 0 < C) (hL : estimate a P L) (ht : t = tolerance (level a) ε γ)
    (hR : FamilyReady a ε (level a) γ (jitter L t) d r V U p q)
    (hr : Extension.Region (level a) (Extension.radius a) e A) (ha : Color.Rows A C)
    (hs : SmallBall A κ c) (hz : gap z (roundedSigns P e A) < t*√(q:ℝ))
    (hx : rms q (residual (eval e A P)) < t)
    (hd : rms q (Empirical.deficit b (A *ᵥ roundedSigns P e A)) < t) :
    Robust (1/r) ε (jitter L t) ⟨P,r,V,U,H,W,J,d⟩ z e A := by
  intro B f hB hf
  obtain ⟨hp,hq,hu,hl,hw,hm,hi,hj⟩ := hR
  have h₀ : 0 < t := ht.symm ▸ tolerance_pos he s.budget.pos (level a)
  have hg := jitter_ok hL hq hr hB hj h₀ hf hx
  have hy := low_deficit (level_nonneg _) hr.op ht
    ((div_lt_iff₀ (by positivity : 0 < √(q:ℝ))).mp hd).le hg
  have hv := s.polish_ok hC hp hq hu ha hB (show ∀ j, |roundedSigns P f B j| = 1
    from Readout.sign_abs _) hw hr.op hs hm hi hy
  exact ⟨hv.margins,s.distance he hl hv ht hg hz⟩

end RegularCapacity.Precision
end

/-!
# Uniform high-probability success for quantized observations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ t : ℝ} {H W J : ℕ}
open RowTail
variable {r V U d : ℕ}

theorem uniform (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ ε > 0, ∃ δ > 0, ∃ k : ℕ, ∃ s : Routine k, ∃ L : ℝ, ∃ F : Extension.Inputs k,
      Extension.Regular L F ∧ ∀ᶠ w in typical k a,
        Robust b ε δ s (F w.1.1 w.1.2 w.2) w.2.1 (scaled w.1.2 w.2.2) := by
  obtain ⟨b,hb,hi⟩ := Extension.regular_initializer ha h
  obtain ⟨κ,hκ⟩ := SmallBall.constants (|a|+1) 1
  obtain ⟨r,hr,ht⟩ := SmallBall.floor_choice hb
  obtain ⟨C,hC,hc⟩ := RowTail.large 1
  obtain ⟨V,hV,hp⟩ := aspect_nat a
  let U := 2*(C+1)
  have hu : 2*((C:ℝ)+1) = U := by unfold U;push_cast;rfl
  have hc' : 0 < (C:ℝ) := by positivity
  refine ⟨1/r,by positivity,fun ε he => ?_⟩
  obtain ⟨d,H,W,J,γ,hs⟩ := tune a hb he hκ.pos (SmallBall.rate_pos 1)
    hr ht hV hu hc'
  let t := tolerance (level a) ε γ
  have ht' : 0 < t := tolerance_pos he hs.1.budget.pos _
  obtain ⟨k,P,L,F,hF,hP⟩ := hi t ht'
  obtain ⟨L',hL⟩ := sensitivity a P
  have hj := jitter_pos hL.1 ht'
  refine ⟨_,hj,k,⟨P,r,V,U,H,W,J,d⟩,L,F,hF,?_⟩
  have hf : Tendsto Sigma.fst (typical k a) (regime a) := high_dim
  filter_upwards [hf.eventually (hs.ready he hj hp),SmallBall.raw_event hκ k,
    RowTail.gaussian hc k a,Extension.typical_region ha k,hP] with w hR hw hr' hu' hx
  exact point hs.1 he hc' hL rfl hR hu' hr' hw.2 hx.2.1 hx.2.2.1 hx.2.2.2

end RegularCapacity.Precision
end
