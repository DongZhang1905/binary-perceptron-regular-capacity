import RegularCapacity.Spectral.Cutoff

/-!
# Removing the stability restriction

A finite-dimensional estimate with a single cutoff works for zero
trace as well as for vanishing mean weights. The order of limits is
explicit: the test error is amplified by at most a constant times
the reciprocal of the fixed cutoff.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

def loss (S R : ℝ) := (max 0 (√S - √R))^2
def deficit (S R : ℝ) := max 0 (√S - √R) / √S

theorem deficit_bounds {S R : ℝ} (hs : 0 ≤ S) :
    deficit S R ∈ Set.Icc (0 : ℝ) 1 ∧ loss S R = S * (deficit S R)^2 := by
  rcases hs.eq_or_lt with rfl|hp
  · simp [deficit,loss]
  have hroot := Real.sqrt_pos_of_pos hp
  refine ⟨⟨div_nonneg (le_max_left _ _) hroot.le,?_⟩,?_⟩
  · apply (div_le_one hroot).mpr
    exact max_le hroot.le (sub_le_self _ (Real.sqrt_nonneg _))
  · rw [loss,deficit,div_pow,Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']

theorem gain {S R θ : ℝ} (hs : 0 ≤ S) (hr : 0 ≤ R)
    (hθ : 0 ≤ θ) (hlt : θ < 1) :
    let u := deficit S R
    θ*S*u^2 ≤ θ*u*S - penalty (θ*u)*R := by
  intro u
  obtain ⟨hu0,hu1⟩ := (deficit_bounds (R := R) hs).1
  have hmul : θ*u ≤ u := mul_le_of_le_one_left hu0 hlt.le
  have hpos : 0 < 1-θ*u :=
    sub_pos.mpr ((mul_le_of_le_one_right hθ hu1).trans_lt hlt)
  rcases le_or_gt (√S) (√R) with he|he
  · simp [u,deficit,max_eq_left (sub_nonpos.mpr he),penalty]
  have hS := lt_of_le_of_lt (Real.sqrt_nonneg R) he
  have heq : (1-u)*√S = √R := by
    unfold u deficit
    rw [max_eq_right (sub_nonneg.mpr he.le),sub_mul,div_mul_cancel₀ _ hS.ne']
    ring
  have hsq := congrArg (fun a : ℝ => a^2) heq
  simp only [mul_pow,Real.sq_sqrt hs,Real.sq_sqrt hr] at hsq
  have hres : R/(1-θ*u) ≤ S * (1-u) := by
    rw [div_le_iff₀ hpos,← hsq]
    calc
      _ = S*(1-u)*(1-u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hmul 1)
        (mul_nonneg hs (sub_nonneg.mpr hu1))
  have hb := mul_le_mul_of_nonneg_left hres (mul_nonneg hθ hu0)
  rw [penalty,div_mul_eq_mul_div,mul_div_assoc]
  linarith


/-- A scalar elimination step. There is no division by T, U or the mean
of the original weights. The actual normalizer Z stays above the cutoff. -/
theorem eliminate {η Z H U D S T e : ℝ}
    (hp : 0 < η) (hs : η < 1) (hz : η ≤ Z) (hh : Z ≤ H)
    (hu : 0 ≤ U) (hd : 0 ≤ D) (ht : 0 ≤ T) (hts : T ≤ S) (he : 0 ≤ e)
    (test : D + scale η Z U * S * U^2 ≤ T * Z * H + e) :
    (1-η)^2 * (D + S*U^2) ≤ T*H^2 + (2*H + U) * (e/η) := by
  let K := max Z U
  let F := T*H + e/η
  let A := D + S*U^2
  have hz0 := hp.trans_le hz
  have hk : 0 < K := hz0.trans_le (le_max_left _ _)
  have hh0 := hz0.trans_le hh
  have hq := sub_pos.mpr hs
  have herr := div_nonneg he hp.le
  have hF : 0 ≤ F := add_nonneg (mul_nonneg ht hh0.le) herr
  have hbase : (1-η)*A ≤ K*F := by
    have hscale := (scale_bounds (U := U) hp hs hz).2.1
    have hscale' : scale η Z U ≤ 1 := by linarith
    have heZ : e ≤ Z*(e/η) := by
      exact le_trans (mul_div_cancel₀ e hp.ne').symm.le
        (mul_le_mul_of_nonneg_right hz herr)
    have ha : scale η Z U * A ≤ Z*F := by
      unfold A F
      linarith [mul_le_of_le_one_left hd hscale']
    change ((1-η)*Z/K)*A ≤ Z*F at ha
    rw [div_mul_eq_mul_div,div_le_iff₀ hk] at ha
    apply le_of_mul_le_mul_left _ hz0
    linarith
  have htk : (1-η)*T*K ≤ F := by
    rcases le_total U Z with h|h
    · rw [show K = Z from max_eq_left h]
      apply le_trans _ (le_add_of_nonneg_right herr)
      have ht1 := mul_le_of_le_one_left ht (show 1-η ≤ 1 by linarith)
      exact mul_le_mul ht1 hh hz0.le ht
    · have hK : K = U := max_eq_right h
      have hu0 := hz0.trans_le h
      rw [hK] at hbase ⊢
      have hale : T*U^2 ≤ A :=
        le_add_of_nonneg_of_le hd (mul_le_mul_of_nonneg_right hts (sq_nonneg _))
      apply le_of_mul_le_mul_left _ hu0
      linarith [mul_le_mul_of_nonneg_left hale hq.le]
  have hkH : (1-η)*K ≤ H+U := by
    apply (mul_le_of_le_one_left hk.le (show 1-η ≤ 1 by linarith)).trans
    exact max_le (by linarith) (by linarith)
  have key := mul_le_mul_of_nonneg_left hbase hq.le
  change (1-η)^2 * A ≤ _
  have hr := mul_le_mul_of_nonneg_right htk hh0.le
  unfold F at hr key
  linarith [mul_le_mul_of_nonneg_right hkH herr]


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The stable test inequality. D is the normalized drift energy,
S the sum of the column and fixed-vector variances, and W the diagonal
of the integrated column covariance. The error is uniform in B and r. -/
def Test (n η D S e : ℝ) (W : κ → ℝ) (R : ι → ℝ) : Prop :=
  ∀ B r, Admissible n η B r →
    D + avg n (fun i => r i * S - penalty (r i) * R i) ≤
      avg n (fun j => W j / B j) + e

private theorem test_scaled {n η D S e : ℝ} {W : κ → ℝ} {R : ι → ℝ}
    (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hw : ∀ j, 0 ≤ W j) (hr : ∀ i, 0 ≤ R i) (hs : 0 ≤ S)
    (hp : 0 < η) (hlt : η < 1) (htest : Test n η D S e W R) :
    let w := rootWeight n W
    let Z := avg n fun j => cut η (w j)
    let U := √(avg n fun i => deficit S (R i) ^ 2)
    D + scale η Z U * S * U^2 ≤ avg n W * Z * (avg n w + η) + e := by
  intro w Z U
  let u := fun i => deficit S (R i)
  let z := fun j => cut η (w j)
  let θ := scale η Z U
  obtain ⟨hwn,hav,heq,_⟩ := normalized_root hn hw
  have hwt : Weights n w := ⟨hn,hc,hwn,hav⟩
  obtain ⟨hz,_,_,_,hcut⟩ := hwt.bounds hp hlt
  have had := hwt.admissible hp hlt (u := u) (fun i => (deficit_bounds hs).1)
  have hst := htest _ _ had
  obtain ⟨ht,htb,_⟩ := scale_bounds (U := U) hp hlt hz
  have hlow := avg_mono hn.le (fun i =>
    gain hs (hr i) ht.le (htb.trans_lt (sub_lt_self 1 hp)))
  have hu2 : U^2 = avg n (fun i => u i ^ 2) :=
    Real.sq_sqrt (avg_nonneg hn.le fun i => sq_nonneg _)
  rw [hu2,← avg_mul]
  refine (add_le_add_right hlow D).trans (hst.trans (add_le_add_left ?_ e))
  have he : ∀ j, W j / (z j/Z) = avg n W * Z * (w j ^ 2 / z j) := by
    intro j
    conv_lhs => rw [heq j]
    change _ * w j^2 / (z j/Z) = _
    rw [div_div_eq_mul_div]
    ring
  rw [avg_congr n he,avg_mul]
  exact mul_le_mul_of_nonneg_left hcut
    (mul_nonneg (avg_nonneg hn.le hw) (hp.le.trans hz))


/-- Finite removal of the stability condition. The number of rows may
differ from n. No lower bound on the column trace or its mean square
root is needed. -/
theorem test_to_joint {n η D S e : ℝ} {W : κ → ℝ} {R : ι → ℝ}
    (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hw : ∀ j, 0 ≤ W j) (hr : ∀ i, 0 ≤ R i)
    (hd : 0 ≤ D) (hS : avg n W ≤ S)
    (hp : 0 < η) (hlt : η < 1) (he : 0 ≤ e) (htest : Test n η D S e W R) :
    (1-η)^2 * (D + avg n (fun i => loss S (R i))) ≤
    (avg n (fun j => √(W j)))^2 + (2*η+η^2)*avg n W +
      (2*(1+η) + √((Fintype.card ι : ℝ) / n)) * (e/η) := by
  let w := rootWeight n W
  let U := √(avg n fun i => deficit S (R i) ^ 2)
  let Z := avg n fun j => cut η (w j)
  have ht := avg_nonneg hn.le hw
  have hs := ht.trans hS
  have hu : ∀ i, deficit S (R i) ∈ Set.Icc (0 : ℝ) 1 := fun _ => (deficit_bounds hs).1
  have hu2 : U^2 = avg n (fun i => deficit S (R i)^2) :=
    Real.sq_sqrt (avg_nonneg hn.le fun i => sq_nonneg _)
  have hU : U ≤ √((Fintype.card ι : ℝ) / n) := by
    apply Real.sqrt_le_sqrt
    have hv := avg_mono hn.le (fun i =>
      show deficit S (R i)^2 ≤ 1 from by nlinarith [(hu i).1,(hu i).2])
    rwa [avg_const,mul_one] at hv
  obtain ⟨hwn,hav,_,heq⟩ := normalized_root hn hw
  have hwt : Weights n w := ⟨hn,hc,hwn,hav⟩
  obtain ⟨hz,hh,hw1,_,_⟩ := hwt.bounds hp hlt
  have bound := eliminate (Z := Z) (U := U) hp hlt hz hh (Real.sqrt_nonneg _)
    hd ht hS he (test_scaled hn hc hw hr hs hp hlt htest)
  rw [avg_congr n (fun i => (deficit_bounds (R := R i) hs).2),avg_mul,← hu2,heq]
  apply bound.trans
  apply add_le_add
  · have hle : (avg n w + η)^2 ≤ (avg n w)^2 + (2*η+η^2) := by nlinarith
    rw [mul_comm (2*η+η^2),← mul_add]
    exact mul_le_mul_of_nonneg_left hle ht
  · exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg he hp.le)

end RegularCapacity.Spectral
end
