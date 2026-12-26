import RegularCapacity.Color.Sum

/-!
# The loss from the last step is uniform over the rows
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

theorem active_part (hx : InBox x) (hc : (active h x).card ≤ 32)
    (ht : 0 ≤ t) (hv : ∀ i, |v i| ≤ t) :
    |v ⬝ᵥ mask (active h x) (Readout.sign x - x)| ≤ 32*t := by
  let S := active h x
  let y := Readout.sign x - x
  have he : v ⬝ᵥ mask S y = ∑ i ∈ S, v i*y i := by
    simp [dotProduct,mask]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ S, t := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hh : |y j| ≤ 1 := (sign_error hx j).le.trans (sub_le_self _ (abs_nonneg _))
      exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans (hv j)
    _ ≤ 32*t := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht

theorem Rows.full (h : Rows A C) (hc : 0 < C) (i : Fin p) : length (A i) ≤ C := by
  refine Real.sqrt_le_iff.mpr ⟨hc.le,?_⟩
  have he := h 0 Finset.univ (by simp [width]) i
  simpa [mask,energy,height] using he

theorem snap_loss (ha : Rows A C) (hC : 0 < C) (hx : InBox x)
    (hc : (active (1/q) x).card ≤ 32) (hq : 0 < q) (ht : 0 ≤ t) (hs : Small A t) (i : Fin p) :
    |A i ⬝ᵥ (Readout.sign x - x)| ≤ 32*t+C*(1/√(q:ℝ)) := by
  rw [split_mask (active (1/q) x) (Readout.sign x - x),dotProduct_add]
  apply (abs_add_le _ _).trans
  refine add_le_add (active_part hx hc ht (hs i)) ((abs_dot_le _ _).trans ?_)
  have hf := frozen_gap hx (by positivity : 0 ≤ 1/(q:ℝ))
  rw [root_ratio hq] at hf
  exact mul_le_mul (ha.full hC i) hf (length_nonneg _) hC.le

theorem sign_fixed (hx : InBox x) (hf : Agrees (active h u) x u)
    (hh : 0 ≤ h) {j : Fin q} (hj : |u j| = 1) : Readout.sign x j = u j := by
  have hm : j ∉ active h u := by rw [active_iff,hj];linarith
  have he := sign_error hx j
  rw [Pi.sub_apply,hf j hm,hj,sub_self] at he
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

end RegularCapacity.Color
end

/-!
# Deterministic rounding with a finite simultaneous row loss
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

def finish (A : Extension.Mat p q) (u : Vec q) (B C : ℝ) (d : ℕ) :=
  Readout.sign (walk A u B C d q)

structure Rounded (A : Extension.Mat p q) (u y : Vec q) (D : ℝ) : Prop where
  signs : ∀ j, |y j| = 1
  endpoints : ∀ j, |u j| = 1 → y j = u j
  dist : gap y u ≤ √((q:ℝ)-energy u)+7
  rows : ∀ i, -D ≤ (A *ᵥ (y-u)) i

theorem Data.rounded (ha : Data A u B C d) (ht : 0 ≤ t) (hs : Small A t) :
    Rounded A u (finish A u B C d) (loss B C d + 32*t + C*(1/√(q:ℝ))) := by
  let x := Color.walk A u B C d q
  obtain ⟨hx,hf,he,hc,hm⟩ := ha.end_walk
  refine ⟨Readout.sign_abs _,fun j hj => sign_fixed hx hf (by positivity) hj,?_,?_⟩
  · exact (triangle _ x u).trans ((add_le_add (snap_distance hx hc ha.pos)
      (Real.sqrt_le_sqrt he)).trans_eq (add_comm _ _))
  intro i
  have hs' := (abs_le.mp (snap_loss ha.rows ha.cp hx hc ha.pos ht hs i)).1
  have hh := hm i
  change _ ≤ A i ⬝ᵥ (Readout.sign x - u)
  rw [show Readout.sign x-u = Readout.sign x-x+(x-u) by abel,dotProduct_add]
  linarith only [hh,hs']

theorem Rounded.weaken {D' : ℝ} (hr : Rounded A u y D) (hd : D ≤ D') : Rounded A u y D' :=
  ⟨hr.signs,hr.endpoints,hr.dist,fun i => (neg_le_neg hd).trans (hr.rows i)⟩

theorem Rounded.recover {a : ℝ} (hr : Rounded A u y D) (hm : ∀ i, a ≤ (A *ᵥ u) i) :
    ∀ i, a-D ≤ (A *ᵥ y) i := by
  intro i
  have hh := hr.rows i
  rw [mulVec_sub,Pi.sub_apply] at hh
  linarith only [hh,hm i]

end RegularCapacity.Color
end

/-!
# Decay of the main loss and the final rounding error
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

theorem loss_limit (B C : ℝ) : Tendsto (loss B C) atTop (𝓝 0) := by
  have h (m : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1:ℝ) < 2)
  have ht := (((h 2).add ((h 1).const_mul 4)).add ((h 0).const_mul 4)).const_mul ((limit B+1)*C)
  simp only [mul_zero,add_zero] at ht
  apply ht.congr
  intro n
  rw [loss]
  ring

theorem sparse_limit (C : ℝ) :
    Tendsto (fun j => C^2*height j/(4:ℝ)^j) atTop (𝓝 0) := by
  have h (m : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1:ℝ) < 4)
  have ht := ((h 1).add (h 0)).const_mul (C^2)
  simp only [mul_zero,add_zero] at ht
  apply ht.congr
  intro n
  rw [height];ring

theorem columns_limit : Tendsto (fun q : ℕ => 1/√(q:ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem small_entries (C : ℝ) (ht : 0 < t) :
    ∀ᶠ q : ℕ in atTop, ∀ p, ∀ A : Extension.Mat p q, Rows A C → Small A t := by
  obtain ⟨j,hj⟩ := ((sparse_limit C).eventually_le_const (show 0 < t^2 by positivity)).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((4:ℝ)^j))]
    with q hq
  intro p A ha i l
  have hh : (({l} : Finset (Fin q)).card:ℝ) ≤ width q j := by
    rw [Finset.card_singleton,Nat.cast_one,width,one_le_div (by positivity)];exact hq
  have he := (ha _ _ hh i).trans hj
  rw [mask_energy,Finset.sum_singleton] at he
  exact le_of_sq_le_sq (by rw [sq_abs];exact he) ht.le

theorem last_error (B C : ℝ) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ p, ∀ A : Extension.Mat p q, ∀ u, Data A u B C d →
      Rounded A u (finish A u B C d) (loss B C d + ε) := by
  have hc : Tendsto (fun q : ℕ => C*(1/√(q:ℝ))) atTop (𝓝 0) := by
    simpa using columns_limit.const_mul C
  filter_upwards [small_entries C (by positivity : 0 < ε/64),
    hc.eventually_le_const (half_pos he)] with q hq ht
  intro p A u ha
  exact (ha.rounded (by positivity) (hq p A ha.rows)).weaken (by linarith only [ht])

end RegularCapacity.Color
end
