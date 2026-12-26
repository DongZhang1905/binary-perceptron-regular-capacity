import RegularCapacity.Color.Last

/-!
# Stability under a rational approximation of the design
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Color

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair
open scoped Real
variable {p q : ℕ} {A : Extension.Mat p q} {x y z v u : Vec q}
  {P : Vec q → Vec q} {S T : Finset (Fin q)} {R : Finset (Fin p)}
variable {h K k β η D M t : ℝ}
variable {w : Vec p}
variable {E : ℝ} {n : ℕ}
variable {B C : ℝ} {d j : ℕ}

variable {H : ℕ}

theorem Rows.round (ha : Rows A C) (hc : 0 ≤ C) (hh : 0 < H) (hq : (q:ℝ) ≤ (H:ℝ)^2) :
    Rows (Repair.rounded H A) (2*(C+1)) := by
  intro j S hs i
  have hd : ∀ l, ((Repair.rounded H A) i l)^2 ≤ 2*(A i l)^2 + 2*(1/(H:ℝ))^2 := by
    intro l
    have he : |(Repair.rounded H A) i l - A i l| ≤ 1/(H:ℝ) := round_error hh _
    have he' := sq_le_sq.mpr (he.trans (le_abs_self _))
    nlinarith [sq_nonneg ((Repair.rounded H A) i l-2*A i l)]
  have he := Finset.sum_le_sum (s := S) (fun l _ => hd l)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at he
  have hm := ha j S hs i
  rw [mask_energy] at hm ⊢
  have ht : S.card*(2*(1/(H:ℝ))^2) ≤ 2*height j/4^j := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    rw [width]
    field_simp
    exact hq.trans (le_mul_of_one_le_right (show (0:ℝ) ≤ H^2 by positivity) (height_one j))
  apply he.trans
  have hp : (2*C^2+2) ≤ (2*(C+1))^2 := by nlinarith
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (height_pos j).le) (show (0:ℝ) ≤ 4^j by positivity)
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) ht).trans
    (le_trans (le_of_eq (by ring)) hu)

theorem entry_transfer (hh : 0 < H) (hx : InBox x) (hy : InBox y) (i : Fin p) :
    |(Repair.rounded H A *ᵥ (x-y)) i - (A *ᵥ (x-y)) i| ≤ q*(2/(H:ℝ)) := by
  rw [← Pi.sub_apply,← sub_mulVec,mulVec,dotProduct]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin q, 2/(H:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,Pi.sub_apply]
      have hm : |(Repair.rounded H A - A) i j| ≤ 1/(H:ℝ) := round_error hh _
      have hu : |x j-y j| ≤ 2 := (abs_sub _ _).trans (by linarith [hx j,hy j])
      exact (mul_le_mul hm hu (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by simp

theorem Rounded.original (hh : 0 < H) (hu : InBox u)
    (hr : Rounded (Repair.rounded H A) u y D) : Rounded A u y (D + q*(2/(H:ℝ))) := by
  refine ⟨hr.signs,hr.endpoints,hr.dist,fun i => ?_⟩
  have he := (abs_le.mp (entry_transfer (A := A) hh (show InBox y from fun j => (hr.signs j).le)
    hu i)).2
  linarith only [he,hr.rows i]

end RegularCapacity.Color
end

/-!
# Finite-precision rounding at every prescribed small loss
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Color

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair
open scoped Real
variable {p q : ℕ} {A : Extension.Mat p q} {x y z v u : Vec q}
  {P : Vec q → Vec q} {S T : Finset (Fin q)} {R : Finset (Fin p)}
variable {h K k β η D M t : ℝ}
variable {w : Vec p}
variable {E : ℝ} {n : ℕ}
variable {B C : ℝ} {d j : ℕ}

def complete (B C : ℝ) (d : ℕ) (A : Extension.Mat p q) (u : Vec q) : Vec q :=
  finish (Repair.rounded (q^3) A) u B (2*(C+1)) d

theorem mesh_limit : Tendsto (fun q : ℕ => (q:ℝ)*(2/((q^3:ℕ):ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun q : ℕ => 2/((q:ℝ)^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_natCast_atTop_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  push_cast;field_simp

theorem completion (B : ℝ) (hc : 0 < C) {ε : ℝ} (he : 0 < ε) (d : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p, ∀ A : Extension.Mat p q, ∀ u, Data A u B C d →
      Rounded A u (complete B C d A u) (loss B (2*(C+1)) d + ε) := by
  filter_upwards [last_error B (2*(C+1)) d (half_pos he),mesh_limit.eventually_le_const
    (half_pos he)] with q hh hm
  intro p A u ha
  have hq := ha.pos
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hi : Data (Repair.rounded (q^3) A) u B (2*(C+1)) d := by
    refine ⟨ha.aspect,ha.bp,by positivity,ha.start,ha.rows.round hc.le (by positivity) ?_,
      ha.residual,ha.big⟩
    push_cast
    rw [← pow_mul]
    exact (pow_one _).ge.trans (pow_le_pow_right₀ hq' (by decide))
  exact ((hh p _ u hi).original (by positivity) ha.start).weaken (by linarith only [hm])

theorem choose_scale (B : ℝ) (hc : 0 < C) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ d : ℕ, 1/(4:ℝ)^d ≤ δ ∧
      ∀ᶠ q : ℕ in atTop, ∀ p, ∀ A : Extension.Mat p q, ∀ u, Data A u B C d →
        Rounded A u (complete B C d A u) ε := by
  have ht : Tendsto (fun d : ℕ => 1/(4:ℝ)^d) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<4)
  obtain ⟨d,hd',he'⟩ := ((ht.eventually_le_const hd).and
    ((loss_limit B (2*(C+1))).eventually_le_const (half_pos he))).exists
  refine ⟨d,hd',?_⟩
  filter_upwards [completion B hc (half_pos he) d] with q hq
  exact fun p A u ha => (hq p A u ha).weaken (by linarith only [he'])

end RegularCapacity.Color
end
