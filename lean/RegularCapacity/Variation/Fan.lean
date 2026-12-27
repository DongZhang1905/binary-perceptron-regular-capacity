import RegularCapacity.Exact.Success

/-!
# Simultaneous control of all single-entry variations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Variation

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout
open scoped Real
variable {E : Type} [Fintype E] {m n p q k : ℕ}
variable {N B C K M h : ℝ} {U V W : E → Vec n}

/-- Each direction has squared length at most B. The squared operator norm
of the array of directions is at most N B. The second estimate saves an
entire factor of the matrix dimension when the directions are summed. -/
structure Fan (N B : ℝ) (U : E → Vec n) : Prop where
  nonneg : 0 ≤ B
  size : 0 ≤ N
  row : ∀ e, energy (U e) ≤ B
  test : ∀ x, ∑ e, (U e ⬝ᵥ x)^2 ≤ N*B*energy x

theorem Fan.mono (hu : Fan N B U) (h : B ≤ C) : Fan N C U :=
  ⟨hu.nonneg.trans h,hu.size,fun e => (hu.row e).trans h,fun x => (hu.test x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hu.size) (energy_nonneg _))⟩

theorem Fan.zero (hn : 0 ≤ N) (hb : 0 ≤ B) :
    Fan N B (fun _ : E => (0 : Vec n)) := by
  refine ⟨hb,hn,by simp [energy,hb],fun x => ?_⟩
  simpa using mul_nonneg (mul_nonneg hn hb) (energy_nonneg x)

theorem Fan.coord (hu : Fan N B U) (e : E) (i : Fin n) : (U e i)^2 ≤ B :=
  (Finset.single_le_sum (f := fun j => (U e j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (hu.row e)

theorem Fan.slice (hu : Fan N B U) (i : Fin n) : ∑ e, (U e i)^2 ≤ N*B := by
  simpa only [dotProduct_single,energy_single,mul_one] using hu.test (Pi.single i 1)

theorem sq_pair (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem Fan.add (hu : Fan N B U) (hv : Fan N C V) :
    Fan N (2*B+2*C) (fun e => U e + V e) := by
  refine ⟨by have := hu.nonneg; have := hv.nonneg; positivity,hu.size,fun e => ?_,fun x => ?_⟩
  · unfold energy
    simp only [Pi.add_apply]
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => sq_pair (U e i) (V e i))).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add (by gcongr; exact hu.row e) (by gcongr; exact hv.row e)
  · simp only [add_dotProduct]
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => sq_pair (U e ⬝ᵥ x) (V e ⬝ᵥ x))).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linarith only [hu.test x,hv.test x]

theorem Fan.linear (hu : Fan N B U) {A : Matrix (Fin m) (Fin n) ℝ}
    (hk : 0 ≤ K) (ha : Bound A K) :
    Fan N (K*B) (fun e => A *ᵥ U e) := by
  have hb := hu.nonneg
  have hn := hu.size
  refine ⟨mul_nonneg hk hb,hn,fun e => (ha _).trans
    (mul_le_mul_of_nonneg_left (hu.row e) hk),fun x => ?_⟩
  have he (e : E) : A *ᵥ U e ⬝ᵥ x = U e ⬝ᵥ Aᵀ *ᵥ x := by
    rw [dotProduct_transpose_mulVec,dotProduct_comm]
  simp only [he]
  refine (hu.test _).trans ((mul_le_mul_of_nonneg_left (ha.transpose hk x)
    (mul_nonneg hn hb)).trans_eq ?_)
  ring

theorem Fan.weight (hu : Fan N B U) {r : E → ℝ} (hr : ∀ e, |r e| ≤ 1) :
    Fan N B (fun e => r e • U e) := by
  have hh (e : E) (x : ℝ) (hx : 0 ≤ x) : (r e)^2*x ≤ x :=
    mul_le_of_le_one_left hx (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hr e) 2)
  refine ⟨hu.nonneg,hu.size,fun e => ?_,fun x => ?_⟩
  · rw [energy_smul]
    exact (hh e _ (energy_nonneg _)).trans (hu.row e)
  · simp only [smul_dotProduct,smul_eq_mul,mul_pow]
    exact (Finset.sum_le_sum (fun e _ => hh e _ (sq_nonneg _))).trans (hu.test x)

end RegularCapacity.Variation
end

/-!
# Products with bounded coefficients and single-entry injections
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Variation

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout
open scoped Real
variable {E : Type} [Fintype E] {m n p q k : ℕ}
variable {N B C K M h : ℝ} {U V W : E → Vec n}

theorem energy_wt {x y : Vec n} (hb : ∀ i, (y i)^2 ≤ K*(x i)^2) :
    energy y ≤ K*energy x := by
  unfold energy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hb i

theorem Fan.diag (hu : Fan N B U) {r : Vec n} (hm : 0 ≤ M) (hr : ∀ i, (r i)^2 ≤ M) :
    Fan N (M*B) (fun e i => r i * U e i) := by
  rw [show (fun e i => r i * U e i) = (fun e => Matrix.diagonal r *ᵥ U e) by
    ext e i; rw [mulVec_diagonal]]
  exact hu.linear hm (bound_diag hr)

theorem Fan.product (hu : Fan N B U) (hv : Fan N C V) {r : E → Vec n}
    (hm : 0 ≤ M) (hr : ∀ e i, (r e i)^2 ≤ M) :
    Fan N (M*C*B) (fun e i => r e i * U e i * V e i) := by
  have hn := hu.size
  have hb := hu.nonneg
  have hc := hv.nonneg
  refine ⟨by positivity,hn,fun e => ?_,fun x => ?_⟩
  · refine le_trans (energy_wt (x := U e) (K := M*C) ?_)
      (mul_le_mul_of_nonneg_left (hu.row e) (mul_nonneg hm hc))
    intro i
    rw [mul_pow,mul_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hr e i) (hv.coord e i) (sq_nonneg _) hm) (sq_nonneg _)
  · have ht (e : E) :
        ((fun i => r e i * U e i * V e i) ⬝ᵥ x)^2 ≤ M*C*∑ i, (U e i)^2*(x i)^2 := by
      have hd : (fun i => r e i * U e i * V e i) ⬝ᵥ x =
          (fun i => r e i * V e i) ⬝ᵥ (fun i => U e i * x i) := by
        exact Finset.sum_congr rfl fun _ _ => by dsimp; ring
      rw [hd]
      apply (sq_dot_le _ _).trans
      have hl : energy (fun i => r e i * V e i) ≤ M*C := by
        refine (energy_wt (x := V e) (K := M) ?_).trans
          (mul_le_mul_of_nonneg_left (hv.row e) hm)
        exact fun i => by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hr e i) (sq_nonneg _)
      simpa only [energy,mul_pow] using
        mul_le_mul_of_nonneg_right hl (energy_nonneg (fun i => U e i * x i))
    refine (Finset.sum_le_sum (s := Finset.univ) (fun e _ => ht e)).trans ?_
    rw [← Finset.mul_sum,Finset.sum_comm]
    have hu' : ∑ i, ∑ e, (U e i)^2*(x i)^2 ≤ N*B*energy x := by
      unfold energy
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hu.slice i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hu' (mul_nonneg hm hc)).trans_eq (by ring)

theorem Fan.mul (hu : Fan N B U) (hv : Fan N C V) :
    Fan N (C*B) (fun e i => U e i * V e i) := by
  simpa only [one_mul] using hu.product hv (r := fun _ _ => 1) (M := 1) zero_le_one
    (by simp)

theorem inject {ι : E → Fin n} (hn : 0 ≤ N) (hb : 0 ≤ B)
    (hι : ∀ x : Vec n, ∑ e, (x (ι e))^2 ≤ N*energy x)
    {z : E → ℝ} (hz : ∀ e, (z e)^2 ≤ B) :
    Fan N B (fun e => Pi.single (ι e) (z e)) := by
  refine ⟨hb,hn,fun e => ?_,fun x => ?_⟩
  · simpa [energy,Pi.single_apply] using hz e
  · simp only [single_dotProduct,mul_pow]
    calc
      _ ≤ ∑ e, B * (x (ι e))^2 :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hz e) (sq_nonneg _)
      _ = B * ∑ e, (x (ι e))^2 := (Finset.mul_sum ..).symm
      _ ≤ B * (N * energy x) := mul_le_mul_of_nonneg_left (hι x) hb
      _ = _ := by ring

end RegularCapacity.Variation
end
