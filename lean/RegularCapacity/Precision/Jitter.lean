import RegularCapacity.Precision.Near

/-!
# Selecting the precision after the observable program has been fixed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Precision

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Obstruction Repair Readout
open scoped Real
variable {p q k : ℕ} {A B : Extension.Mat p q} {x y z v : Vec q}
variable {a b K L M D γ ε δ θ : ℝ} {e f : Tape k p q}
variable {C c κ r t : ℝ} {H W J : ℕ}

def tolerance (K ε γ : ℝ) := min (ε/16) (γ/(4*√K+1))
def jitter (L t : ℝ) := min 1 (t/(L+1))
def roundedSigns (P : Code k .col) (f : Tape k p q) (B : Extension.Mat p q) : Vec q :=
  Readout.sign (eval f B P)

theorem tolerance_pos (he : 0 < ε) (hg : 0 < γ) (K : ℝ) : 0 < tolerance K ε γ := by
  unfold tolerance;positivity

theorem jitter_pos (hL : 0 ≤ L) (ht : 0 < t) : 0 < jitter L t := by
  unfold jitter;positivity

theorem jitter_cost (hL : 0 ≤ L) (ht : 0 < t) : L*jitter L t ≤ t := by
  have h := (le_div_iff₀' (by positivity : 0 < L+1)).mp (min_le_right 1 (t/(L+1)))
  unfold jitter
  have hp := jitter_pos hL ht
  unfold jitter at hp
  linarith

theorem low_deficit (hk : 0 ≤ K) (hK : Bound A K) (ht : t = tolerance K ε γ)
    (hd : length (Empirical.deficit b (A *ᵥ x)) ≤ t*√(q:ℝ))
    (hx : gap y x ≤ (4*t)*√(q:ℝ)) :
    length (Empirical.deficit b (A *ᵥ y)) ≤ γ*√(q:ℝ) := by
  have he : t ≤ γ/(4*√K+1) := ht.trans_le (min_le_right _ _)
  apply (deficit_stability hK hk hx hd).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [(le_div_iff₀' (by positivity)).mp he])
    (Real.sqrt_nonneg _)

theorem jitter_ok {P : Code k .col} (hL : estimate a P L) (hq : 0 < q)
    (hr : Extension.Region (level a) (Extension.radius a) e A)
    (hAB : Close A B) (hδ : Accuracy p q (q^3) (level a) γ (jitter L t))
    (ht : 0 < t)
    (hseed : ∀ s j, gap (seed e s j) (seed f s j) ≤ jitter L t*√(q:ℝ))
    (hx : rms q (residual (eval e A P)) < t) :
    gap (roundedSigns P f B) (roundedSigns P e A) ≤ (4*t)*√(q:ℝ) := by
  have hd := table_gap hAB hq hδ le_rfl hseed
  apply (sign_stability hL hq hr hd (min_le_left _ _) (hAB.norm.trans hδ.norm) hx).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [jitter_cost hL.1 ht]) (Real.sqrt_nonneg _)

end RegularCapacity.Precision
end

/-!
# A deterministic repair and rounding routine for perturbed inputs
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

structure Setup (a b ε κ c C : ℝ) (r V U H W J d : ℕ) (γ : ℝ) : Prop where
  pos : 0 < r
  upper : 1 ≤ (V:ℝ)
  rows : 2*(C+1) = (U:ℝ)
  scale : 1/(4:ℝ)^d ≤ ε^2/16
  mix : 1/(H:ℝ) < min ε (1/(4:ℝ)^d)/16
  budget : Budget κ c b (4/r) (1/H) γ
  plan : Plan (|a|+1) (level a) (4/r) (1/r) W J

def shift (r H W J : ℕ) (B : Extension.Mat p q) (v : Vec q) :=
  solve W J (4/r) (1/H) (1/r) B v

def polish (r V U H W J d : ℕ) (B : Extension.Mat p q) (v : Vec q) :=
  Color.complete V U d B (shift r H W J B v)

structure Standard (r V U H W J d : ℕ) (A B : Extension.Mat p q) (v : Vec q) : Prop where
  sign : ∀ j, |polish r V U H W J d B v j| = 1
  margins : ∀ i, 1/(r:ℝ) ≤ (A *ᵥ polish r V U H W J d B v) i
  near : gap (polish r V U H W J d B v) v ≤
    √(Color.width q d) + 7 + 2*(1/H)*√(q:ℝ)

theorem Setup.extension (s : Setup a b ε κ c C r V U H W J d γ) (hc : 0 < C)
    (hp : (p:ℝ) ≤ V*q) (hq : 0 < q) (hd : (4:ℝ)^d ≤ q) (hr : Color.Rows A C)
    (he : Close A B) (hv : ∀ j, |v j| = 1) (hx : InBox x)
    (hg : gap x v ≤ 2*(1/H)*√(q:ℝ)) : Color.Data B x V U d := by
  have hu : 0 < (U:ℝ) := s.rows ▸ (by positivity : (0:ℝ) < 2*(C+1))
  refine ⟨hp,s.upper,hu,hx,s.rows ▸ he.rows hr hc hq,?_,hd⟩
  apply (near_sign_energy hv hg).trans
  have hm := s.mix
  have ht : 2 * (2*(1/(H:ℝ))) ≤ 1/4^d := by
    linarith only [hm,min_le_right ε (1/(4:ℝ)^d),show (0:ℝ) ≤ 1/H by positivity]
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg q)).trans_eq (by unfold Color.width;ring)

end RegularCapacity.Precision
end

/-!
# Uniform deterministic success on the original design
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

def Stage (V U d r q : ℕ) :=
  ∀ p, ∀ B : Extension.Mat p q, ∀ x, Color.Data B x V U d →
    Color.Rounded B x (Color.complete V U d B x) (1/r)

theorem Setup.polish_ok (s : Setup a b ε κ c C r V U H W J d γ) (hc : 0 < C)
    (hp : (p:ℝ) ≤ V*q) (hq : 0 < q) (hd : (4:ℝ)^d ≤ q) (hr : Color.Rows A C)
    (he : Close A B) (hv : ∀ j, |v j| = 1) (ht : Stage V U d r q)
    (ho : Bound A (level a)) (hs : SmallBall A κ c) (hm : (p:ℝ) ≤ (|a|+1)*q)
    (ha : Accuracy p q (q^3) (level a) γ (1/r))
    (hx : length (Empirical.deficit b (A *ᵥ v)) ≤ γ*√(q:ℝ)) :
    Standard r V U H W J d A B v := by
  have hδ := s.pos
  obtain ⟨hy,hg,hf⟩ := repair s.plan s.budget ha (by positivity) (level_nonneg _) ho hm hq hs
    (show InBox v from fun j => (hv j).le) hx he
  have hz := ht _ _ _ (s.extension hc hp hq hd hr he hv hy hg)
  refine ⟨hz.signs,fun i => ?_,?_⟩
  · have hi := transfer_margin he ha (show InBox _ from fun j => (hz.signs j).le)
      (hz.recover hf) i
    exact (show 1/(r:ℝ) = 4/r-1/r-1/r-1/r by ring).trans_le hi
  have hu : (q:ℝ)-energy (shift r H W J B v) ≤ Color.width q d :=
    (s.extension hc hp hq hd hr he hv hy hg).residual
  exact (triangle _ (shift r H W J B v) _).trans
    (add_le_add (hz.dist.trans (add_le_add (Real.sqrt_le_sqrt hu) le_rfl)) hg)

theorem Setup.distance (s : Setup a b ε κ c C r V U H W J d γ) (_he : 0 < ε)
    (hq : 7 ≤ ε/4 * √(q:ℝ)) (hv : Standard r V U H W J d A B v)
    (ht : t = tolerance (level a) ε γ) (hg : gap v x ≤ 4*t*√(q:ℝ)) (hx : gap z x < t*√(q:ℝ)) :
    gap z (polish r V U H W J d B v) < ε*√(q:ℝ) := by
  have hs : √(Color.width q d) ≤ ε/4 * √(q:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [Color.width,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      show (q:ℝ)/4^d = (1/(4:ℝ)^d)*q by ring]
    exact mul_le_mul_of_nonneg_right (s.scale.trans_eq (by ring)) (Nat.cast_nonneg q)
  have h₁ : t ≤ ε/16 := ht.trans_le (min_le_left _ _)
  have h₂ : 1/(H:ℝ) ≤ ε/16 := s.mix.le.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  refine (triangle _ x _).trans_lt ?_
  rw [gap_comm x]
  apply (add_lt_add_of_lt_of_le hx ((triangle _ v _).trans (add_le_add hv.near hg))).trans_le
  linarith only [hs,hq,mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (q:ℝ)),
    mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (q:ℝ)),
    mul_nonneg _he.le (Real.sqrt_nonneg (q:ℝ))]

end RegularCapacity.Precision
end

/-!
# Parameters for repair, rounding and readout perturbations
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

def Configured (a κ c C b ε γ : ℝ) (r V U H W J d : ℕ) :=
  Setup a b ε κ c C r V U H W J d γ ∧ ∀ᶠ q in atTop, Stage V U d r q

theorem tune (a : ℝ) (hb : 0 < b) (he : 0 < ε) (hκ : 0 < κ) (hc : 0 < c)
    (hr : 0 < r) (ht : 4/(r:ℝ) ≤ b/2) (hp : 1 ≤ (V:ℝ)) (hU : 2*(C+1) = U)
    (hC : 0 < C) :
    ∃ d H W J γ, Configured a κ c C b ε γ r V U H W J d := by
  have hu : 0 < (U:ℝ) := hU ▸ (by positivity : 0 < 2*(C+1))
  obtain ⟨d,hd,hle⟩ := Color.choose_scale V hu (by positivity : 0 < 1/(r:ℝ))
    (by positivity : 0 < ε^2/16)
  obtain ⟨H,W,J,γ,hs⟩ := SmallBall.settings hr ht hκ hc hb
    (by positivity : 0 < min ε (1/(4:ℝ)^d)) a (level a)
  exact ⟨d,H,W,J,γ,⟨hr,hp,hU,hd,hs.small,hs.budget,hs.steps⟩,hle⟩

def FamilyReady (a ε K γ t : ℝ) (d r V U : ℕ) (p q : ℕ) :=
  (p:ℝ) ≤ V*q ∧ 0 < q ∧ (4:ℝ)^d ≤ q ∧ 7 ≤ ε/4*√(q:ℝ) ∧ Stage V U d r q ∧
  (p:ℝ) ≤ (|a|+1)*q ∧ Accuracy p q (q^3) K γ (1/r) ∧ Accuracy p q (q^3) K γ t

theorem Configured.ready (s : Configured a κ c C b ε γ r V U H W J d)
    (he : 0 < ε) (ht : 0 < t) (hp : ∀ᶠ n in regime a, (n.1:ℝ) ≤ V*n.2) :
    ∀ᶠ n in regime a, FamilyReady a ε (level a) γ t d r V U n.1 n.2 := by
  have hr := s.1.pos
  have hg := s.1.budget.pos
  filter_upwards [hp,SmallBall.aspect_bound a,(n_top a).eventually s.2,
    (n_top a).eventually (large_q d he),
    (n_top a).eventually (fine_eventually (|a|+1) (level a) hg ht),
    (n_top a).eventually (fine_eventually (|a|+1) (level a) hg
      (by positivity : 0 < 1/(r:ℝ)))] with n hn ha hS hq hj hδ
  exact ⟨hn,ha.1,hq.1,hq.2,hS,ha.2,hδ _ _ ha.2 le_rfl,hj _ _ ha.2 le_rfl⟩

end RegularCapacity.Precision
end
