import RegularCapacity.Empirical.High

/-!
# Geometry in the common column normalization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}

variable {N : ℝ} {d : ℕ}

theorem rms_nonneg (N : ℝ) (v : Vec d) : 0 ≤ rms N v :=
  div_nonneg (length_nonneg _) (Real.sqrt_nonneg _)

@[simp] theorem rms_zero (N : ℝ) : rms N (0 : Vec d) = 0 := by
  simp [rms,length,energy]

theorem rms_sq (hN : 0 ≤ N) (v : Vec d) : rms N v ^ 2 = av N v v := by
  rw [rms,div_pow,length_sq,Real.sq_sqrt hN,energy_dot,av]

theorem rms_smul (N : ℝ) (r : ℝ) (v : Vec d) : rms N (r • v) = |r| * rms N v := by
  rw [rms,length,energy_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,mul_div_assoc]
  rfl

theorem rms_add (N : ℝ) (x y : Vec d) : rms N (x+y) ≤ rms N x + rms N y := by
  rw [rms,rms,rms,← add_div]
  exact div_le_div_of_nonneg_right (energy_triangle _ _) (Real.sqrt_nonneg _)

theorem rms_neg (N : ℝ) (x : Vec d) : rms N (-x) = rms N x := by
  simpa using rms_smul N (-1) x

theorem rms_sub (N : ℝ) (x y : Vec d) : rms N (x-y) ≤ rms N x + rms N y := by
  rw [sub_eq_add_neg]
  exact (rms_add N _ _).trans_eq (congrArg _ (rms_neg N y))

theorem av_abs (hN : 0 ≤ N) (x y : Vec d) : |av N x y| ≤ rms N x * rms N y := by
  rw [rms,rms,div_mul_div_comm,Real.mul_self_sqrt hN,av,abs_div,abs_of_nonneg hN]
  apply div_le_div_of_nonneg_right _ hN
  rw [length,length,← Real.sqrt_mul (energy_nonneg _)]
  exact Real.abs_le_sqrt (sq_dot_le x y)

theorem av_add (N : ℝ) (x y z : Vec d) : av N (x+y) z = av N x z+av N y z := by
  rw [av,av,av,add_dotProduct,add_div]

theorem av_sub (N : ℝ) (x y z : Vec d) : av N (x-y) z = av N x z-av N y z := by
  rw [av,av,av,sub_dotProduct,sub_div]

theorem av_smul (N r : ℝ) (x y : Vec d) : av N (r • x) y = r * av N x y := by
  rw [av,av,smul_dotProduct,smul_eq_mul,mul_div_assoc]

theorem rms_act {h : ℕ} {A : Rect h d} {K : ℝ} (hA : Bound (scaled N A) K)
    (hK : 0 ≤ K) (x : Vec d) : rms N (act N A x) ≤ √K * rms N x := by
  rw [rms,rms,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bounded hA hK _) (Real.sqrt_nonneg _)

end RegularCapacity.Empirical
end

/-!
# Bounds and approximation for vectors of increasing dimension
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}
variable {d e : World k → ℕ} {r s : World k → ℝ} {t u : ℝ}

abbrev Family (d : World k → ℕ) := ∀ w, Vec (d w)
abbrev Matrices (d e : World k → ℕ) := ∀ w, Rect (d w) (e w)
def mag (x : Family d) (w : World k) := rms (size w) (x w)
def inner (x y : Family d) (w : World k) := av (size w) (x w) (y w)
def times (r : World k → ℝ) (x : Family d) (w : World k) := r w • x w
def normalize (x : Family d) (w : World k) := unit (size w) (x w)
def applyMat (A : Matrices d e) (x : Family e) (w : World k) := act (size w) (A w) (x w)
def adj (A : Matrices d e) (w : World k) := Replacement.flip (A w)

def Bdd (a : ℝ) (x : Family d) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atLoad k a, mag x w ≤ C

def Small (a : ℝ) (x : Family d) := Tendsto (mag x) (atLoad k a) (𝓝 0)
def Close (a : ℝ) (x y : Family d) := Small a (x-y)
def Dot (a : ℝ) (x y : Family d) (t : ℝ) := Tendsto (inner x y) (atLoad k a) (𝓝 t)

def Limited (a : ℝ) (A : Matrices d e) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in atLoad k a, Bound (scaled (size w) (A w)) K

theorem size_nonneg (w : World k) : 0 ≤ size w := Nat.cast_nonneg _

variable {x y z : Family d} {A : Matrices d e}

theorem bdd_of_limit (h : Tendsto (mag x) (atLoad k a) (𝓝 t)) : Bdd a x :=
  ⟨|t|+1,by positivity,h.eventually_le_const (by linarith [le_abs_self t])⟩

theorem mag_nonneg (x : Family d) (w : World k) : 0 ≤ mag x w := rms_nonneg _ _

theorem Bdd.add (hx : Bdd a x) (hy : Bdd a y) : Bdd a (x+y) := by
  obtain ⟨r,hr,hx⟩ := hx
  obtain ⟨s,hs,hy⟩ := hy
  refine ⟨r+s,add_nonneg hr hs,?_⟩
  filter_upwards [hx,hy] with w h₁ h₂
  exact (rms_add _ _ _).trans (add_le_add h₁ h₂)

theorem Bdd.neg (h : Bdd a x) : Bdd a (-x) := by
  obtain ⟨r,hr,hx⟩ := h
  exact ⟨r,hr,hx.mono fun w hw => (rms_neg (size w) (x w)).le.trans hw⟩

theorem Bdd.sub (hx : Bdd a x) (hy : Bdd a y) : Bdd a (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Bdd.times (hx : Bdd a x) (hr : Tendsto r (atLoad k a) (𝓝 t)) :
    Bdd a (times r x) := by
  obtain ⟨C,hC,hx⟩ := hx
  refine ⟨(|t|+1)*C,by positivity,?_⟩
  filter_upwards [hx,hr.abs.eventually_le_const (show |t| < |t|+1 by linarith)] with w hw hs
  exact (rms_smul _ _ _).le.trans (mul_le_mul hs hw (mag_nonneg _ _) (by positivity))

theorem Bdd.smul (hx : Bdd a x) (t : ℝ) : Bdd a (t • x) :=
  hx.times (tendsto_const_nhds (x := t))

theorem Limited.adj (h : Limited a A) : Limited a (Empirical.adj A) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,h.mono fun w hw => hw.transpose hK⟩

theorem Limited.bdd {y : Family e} (h : Limited a A) (hy : Bdd a y) :
    Bdd a (applyMat A y) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨C,hC,hy⟩ := hy
  refine ⟨√K*C,by positivity,?_⟩
  filter_upwards [h,hy] with w hw hw'
  exact (rms_act hw hK _).trans (mul_le_mul_of_nonneg_left hw' (Real.sqrt_nonneg _))

end RegularCapacity.Empirical
end

/-!
# Errors negligible in normalized Euclidean norm
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}
variable {d e : World k → ℕ} {r s : World k → ℝ} {t u : ℝ}
open Matrix
variable {x y z w' : Family d} {A : Matrices d e}

theorem Small.bdd (h : Small a x) : Bdd a x := bdd_of_limit h

theorem Small.of_le (hr : Tendsto r (atLoad k a) (𝓝 0))
    (h : ∀ᶠ w in atLoad k a, mag x w ≤ r w) : Small a x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun w => mag_nonneg x w) h

theorem Small.add (hx : Small a x) (hy : Small a y) : Small a (x+y) := by
  unfold Small at hx hy
  have h := hx.add hy
  rw [add_zero] at h
  exact Small.of_le h (Eventually.of_forall fun w => rms_add (size w) _ _)

theorem Small.neg (hx : Small a x) : Small a (-x) :=
  (show Tendsto _ _ _ from hx).congr fun w => (rms_neg (size w) (x w)).symm

theorem Small.sub (hx : Small a x) (hy : Small a y) : Small a (x-y) := by
  rw [sub_eq_add_neg];exact hx.add hy.neg

theorem Small.times (hx : Small a x) (hr : Tendsto r (atLoad k a) (𝓝 t)) :
    Small a (Empirical.times r x) := by
  have he := hr.abs.mul (show Tendsto _ _ _ from hx)
  rw [mul_zero] at he
  exact he.congr fun w => (rms_smul (size w) _ _).symm

theorem Bdd.vanish (hx : Bdd a x) (hr : Tendsto r (atLoad k a) (𝓝 0)) :
    Small a (Empirical.times r x) := by
  obtain ⟨C,_,hx⟩ := hx
  have he := hr.abs.mul_const C
  rw [abs_zero,zero_mul] at he
  apply Small.of_le he
  filter_upwards [hx] with w hw
  exact (rms_smul _ _ _).le.trans (mul_le_mul_of_nonneg_left hw (abs_nonneg _))

theorem Limited.small {v : Family e} (h : Limited a A) (hv : Small a v) :
    Small a (applyMat A v) := by
  obtain ⟨K,hK,h⟩ := h
  have he := (show Tendsto _ _ _ from hv).const_mul (√K)
  rw [mul_zero] at he
  exact Small.of_le he (h.mono fun _ hw => rms_act hw hK _)

theorem close_refl (a : ℝ) (x : Family d) : Close a x x := by
  unfold Close Small mag
  simp [tendsto_const_nhds]

theorem Close.symm (h : Close a x y) : Close a y x := by
  unfold Close at *
  simpa only [neg_sub] using h.neg

theorem Close.trans (h : Close a x y) (h' : Close a y z) : Close a x z := by
  unfold Close at *
  simpa only [sub_add_sub_cancel] using h.add h'

theorem Close.bdd (h : Close a x y) (hy : Bdd a y) : Bdd a x := by
  unfold Close at h
  simpa only [sub_add_cancel] using h.bdd.add hy

theorem Close.add (hx : Close a x y) (hz : Close a z w') : Close a (x+z) (y+w') := by
  unfold Close at *
  rw [show x+z-(y+w') = x-y+(z-w') by abel]
  exact hx.add hz

theorem Close.smul (hx : Close a x y) (t : ℝ) : Close a (t • x) (t • y) := by
  unfold Close at *
  rw [← smul_sub]
  exact hx.times (tendsto_const_nhds (x := t))

theorem Limited.close {v w : Family e} (h : Limited a A) (hv : Close a v w) :
    Close a (applyMat A v) (applyMat A w) := by
  unfold Close
  rw [show applyMat A v - applyMat A w = applyMat A (v-w) from
    funext fun p => (mulVec_sub (scaled (size p) (A p)) (v p) (w p)).symm]
  exact h.small hv

end RegularCapacity.Empirical
end

/-!
# Continuity of normalized pairings and unit directions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}
variable {d e : World k → ℕ} {r s : World k → ℝ} {t u : ℝ}
variable {x y z w' : Family d} {A : Matrices d e}

theorem Small.dot (hx : Small a x) (hy : Bdd a y) : Dot a x y 0 := by
  obtain ⟨C,_,hy⟩ := hy
  have ht := (show Tendsto _ _ _ from hx).mul_const C
  rw [zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hy] with w hw
  rw [Real.norm_eq_abs]
  exact (av_abs (size_nonneg w) _ _).trans (mul_le_mul_of_nonneg_left hw (mag_nonneg x w))

theorem Dot.symm (h : Dot a x y t) : Dot a y x t :=
  (show Tendsto _ _ _ from h).congr fun w => av_comm (size w) (x w) (y w)

theorem Dot.add (h : Dot a x y t) (h' : Dot a z y u) : Dot a (x+z) y (t+u) :=
  ((show Tendsto _ _ _ from h).add h').congr fun w =>
    (av_add (size w) (x w) (z w) (y w)).symm

theorem Dot.sub (h : Dot a x y t) (h' : Dot a z y u) : Dot a (x-z) y (t-u) :=
  ((show Tendsto _ _ _ from h).sub h').congr fun w =>
    (av_sub (size w) (x w) (z w) (y w)).symm

theorem Dot.smul (h : Dot a x y t) (r : ℝ) : Dot a (r • x) y (r*t) :=
  ((show Tendsto _ _ _ from h).const_mul r).congr fun w =>
    (av_smul (size w) r (x w) (y w)).symm

theorem Dot.transport (h : Dot a x y t) (hx : Close a z x) (hy : Bdd a y) :
    Dot a z y t := by
  unfold Close at hx
  simpa only [sub_add_cancel,zero_add] using (hx.dot hy).add h

theorem Dot.norm (h : Dot a x x t) : Tendsto (mag x) (atLoad k a) (𝓝 (√t)) := by
  refine (show Tendsto _ _ _ from h).sqrt.congr fun w => ?_
  exact (congrArg Real.sqrt (rms_sq (size_nonneg w) (x w)).symm).trans
    (Real.sqrt_sq (mag_nonneg _ _))

theorem Dot.bdd (h : Dot a x x t) : Bdd a x := bdd_of_limit h.norm

theorem Dot.one (h : Dot a x x 1) : Tendsto (mag x) (atLoad k a) (𝓝 1) := by
  simpa only [Real.sqrt_one] using h.norm

theorem scale_close (hx : Bdd a x) (hr : Tendsto r (atLoad k a) (𝓝 t)) :
    Close a (times r x) (t • x) := by
  have he := hr.sub_const t
  rw [sub_self] at he
  unfold Close
  rw [show times r x - t • x = times (fun w => r w-t) x from
    funext fun w => (sub_smul (r w) t (x w)).symm]
  exact hx.vanish he

theorem Dot.unit_close (h : Dot a x x 1) : Close a (normalize x) x := by
  have hx := scale_close h.bdd (h.one.inv₀ one_ne_zero)
  have he : normalize x = times (fun w => (mag x w)⁻¹) x := funext fun _ => unit_eq _ _
  simpa only [he,inv_one,one_smul] using! hx

theorem Dot.unit_bdd (h : Dot a x x 1) : Bdd a (normalize x) := h.unit_close.bdd h.bdd

end RegularCapacity.Empirical
end
