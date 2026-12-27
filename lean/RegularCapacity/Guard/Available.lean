import RegularCapacity.Guard.Circuit

/-!
# Closure of approximation by circuits with bounded multiplicands
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Guard

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Empirical Replacement Variation
open scoped Real
variable {p q k i : ℕ} {s : Side} {P Q : Code k s} {a b δ ε : ℝ}
  {U V : Fin k → Input k → ℝ} {c : Vec k} {f g : Input k → ℝ}
  {x y : Family (width k s)}

structure Available (a : ℝ) (U V : Fin k → Input k → ℝ) {s : Side}
    (x : Family (width k s)) : Prop where
  bounded : Bdd a x
  approx : ∀ ε > 0, ∃ P : Code k s, Safe k P ∧ ∀ᶠ w in atLoad k a, mag (run a U V P - x) w < ε

theorem Available.exact (P : Code k s) (hs : Safe k P) (h : Bdd a (run a U V P)) :
    Available a U V (run a U V P) := by
  refine ⟨h,fun ε he => ⟨P,hs,Eventually.of_forall fun w => ?_⟩⟩
  simpa [mag] using he

theorem Available.limit (hx : Bdd a x) (h : ∀ ε > 0, ∃ y : Family (width k s),
    Available a U V y ∧ ∀ᶠ w in atLoad k a, mag (y-x) w < ε) :
    Available a U V x := by
  refine ⟨hx,fun ε he => ?_⟩
  obtain ⟨y,hy,he'⟩ := h (ε/2) (half_pos he)
  obtain ⟨P,hs,hP⟩ := hy.approx (ε/2) (half_pos he)
  refine ⟨P,hs,?_⟩
  filter_upwards [hP,he'] with w hw hw'
  rw [show run a U V P-x = (run a U V P-y)+(y-x) by abel]
  exact (rms_add _ _ _).trans_lt ((add_lt_add hw hw').trans_eq (add_halves _))

theorem Available.close (hx : Available a U V x) (he : Close a y x) :
    Available a U V y := by
  have hh := he.symm
  unfold Close Empirical.Small at hh
  apply Available.limit (x := y) (s := s) (he.bdd hx.bounded)
  intro ε h
  refine ⟨x,hx,?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds h)] with w hw
  exact hw

theorem Available.add (hx : Available a U V x) (hy : Available a U V y) :
    Available a U V (x+y) := by
  refine ⟨hx.bounded.add hy.bounded,fun ε he => ?_⟩
  obtain ⟨P,hs,hP⟩ := hx.approx _ (half_pos he)
  obtain ⟨Q,ht,hQ⟩ := hy.approx _ (half_pos he)
  refine ⟨.add P Q,.add hs ht,?_⟩
  filter_upwards [hP,hQ] with w hw hw'
  have heq : run a U V (.add P Q)-(x+y) = (run a U V P-x)+(run a U V Q-y) := by
    change run a U V P + run a U V Q - _ = _
    abel
  rw [heq]
  exact (rms_add _ _ _).trans_lt ((add_lt_add hw hw').trans_eq (add_halves _))

theorem Available.scale (hx : Available a U V x) (r : ℚ) :
    Available a U V ((r:ℝ) • x) := by
  refine ⟨hx.bounded.smul (r:ℝ),fun ε he => ?_⟩
  obtain ⟨P,hs,hP⟩ := hx.approx (ε/(|(r:ℝ)|+1)) (by positivity)
  refine ⟨.scale r P,.scale _ hs,?_⟩
  filter_upwards [hP] with w hw
  change mag ((r:ℝ) • run a U V P - (r:ℝ) • x) w < _
  rw [← smul_sub,mag,Pi.smul_apply,rms_smul]
  exact budget (abs_nonneg _) he hw

theorem Available.smul (hx : Available a U V x) (t : ℝ) :
    Available a U V (t • x) := by
  obtain ⟨C,hC,hx'⟩ := hx.bounded
  apply Available.limit (s := s) (x := t • x) (hx.bounded.smul t)
  intro ε he
  obtain ⟨r,hr,hl⟩ := exists_rat_btwn
    (show t < t+ε/(C+1) by exact lt_add_of_pos_right _ (by positivity))
  refine ⟨_,hx.scale r,?_⟩
  filter_upwards [hx'] with w hw
  rw [← sub_smul,mag,Pi.smul_apply,rms_smul,mul_comm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  exact budget hC he (by rw [abs_of_pos (sub_pos.mpr hr)];linarith)

theorem Available.sub (hx : Available a U V x) (hy : Available a U V y) :
    Available a U V (x-y) := by
  rw [sub_eq_add_neg]
  have hn := hy.smul (-1)
  rw [neg_one_smul] at hn
  exact hx.add hn

theorem Available.zero (hx : Available a U V x) : Available a U V (0 : Family (width k s)) := by
  have hz := hx.smul 0
  rw [zero_smul] at hz
  exact hz

theorem Available.pos (hx : Available a U V x) :
    Available a U V (plus x) := by
  refine ⟨?_,fun ε he => ?_⟩
  · obtain ⟨C,hC,hx'⟩ := hx.bounded
    refine ⟨C,hC,hx'.mono fun w hw => ?_⟩
    have h := rms_relu (size w) (x w) 0
    rw [show relu (0 : Vec (width k s w)) = 0 by ext;simp [relu],sub_zero,sub_zero] at h
    exact h.trans hw
  obtain ⟨P,hs,hP⟩ := hx.approx _ he
  refine ⟨.pos P,.pos hs,?_⟩
  filter_upwards [hP] with w hw
  exact (rms_relu (size w) (run a U V P w) (x w)).trans_lt hw

theorem Available.maximum (hx : Available a U V x) (hy : Available a U V y) :
    Available a U V (fun w j => max (x w j) (y w j)) := by
  have he : (fun w j => max (x w j) (y w j)) = plus (x-y) + y := by
    ext w j
    simp only [plus,relu,Pi.add_apply,Pi.sub_apply,← max_add_add_right,sub_add_cancel,zero_add]
  rw [he]
  exact (hx.sub hy).pos.add hy

theorem Available.minimum (hx : Available a U V x) (hy : Available a U V y) :
    Available a U V (fun w j => min (x w j) (y w j)) := by
  have he : (fun w j => min (x w j) (y w j)) = x - plus (x-y) := by
    ext w j
    simp only [plus,relu,Pi.sub_apply,← min_sub_sub_left,sub_sub_cancel,sub_zero,min_comm]
  rw [he]
  exact hx.sub (hx.sub hy).pos

end RegularCapacity.Guard
end

/-!
# Clipping the matrix operands costs arbitrarily little in mean square
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Guard

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Empirical Replacement Variation
open scoped Real
variable {p q k i : ℕ} {s : Side} {P Q : Code k s} {a b δ ε : ℝ}
  {U V : Fin k → Input k → ℝ} {c : Vec k} {f g : Input k → ℝ}
  {x y : Family (width k s)}

theorem bound_eq {d : ℕ} {x : ℝ} (hx : |x| ≤ d) : bound d x = x := by
  rw [bound,max_eq_left (abs_le.mp hx).1,min_eq_left (abs_le.mp hx).2]

theorem bound_lip (d : ℕ) (u v : ℝ) :
    |bound d u-bound d v| ≤ |u-v| := by
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_max_sub_max_le_abs _ _ _) (by rw [sub_self,abs_zero]; exact abs_nonneg _))

theorem nearest {d : ℕ} (u v : ℝ) (hv : |v| ≤ d) : |bound d u-u| ≤ |v-u| := by
  have hh := abs_le.mp hv
  have hl := le_abs_self (v-u)
  have hr := neg_le_abs (v-u)
  have hn := abs_nonneg (v-u)
  rw [abs_le]
  simp only [bound,min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem rms_mono {v u : Vec p} (N : ℝ) (h : ∀ i, |u i| ≤ |v i|) :
    rms N u ≤ rms N v :=
  div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr (h i))) (Real.sqrt_nonneg _)

theorem bounded_error (N : ℝ) (d : ℕ) (u v w : Vec p) (hw : ∀ j, |w j| ≤ d) :
    rms N (bound d ∘ u - v) ≤ rms N (u-v) + rms N (w-v) := by
  rw [show bound d ∘ u - v = (bound d ∘ u - bound d ∘ v) + (bound d ∘ v-v) by abel]
  refine (rms_add _ _ _).trans (add_le_add (rms_mono N ?_) (rms_mono N ?_))
  · exact fun _ => bound_lip _ _ _
  · exact fun j => nearest _ _ (hw j)

theorem capped_read (ha : 0 < a) (hf : Measurable f) (hi : MemLp f 2 (iid k))
    (hx : Available a U V (read s f)) (he : 0 < ε) :
    ∃ P : Code k s, Safe k P ∧ Capped P ∧
      ∀ᶠ w in atLoad k a, mag (run a U V P - read s f) w < ε := by
  obtain ⟨P,hP,h₁⟩ := hx.approx _ (half_pos he)
  obtain ⟨g,hg,⟨C,hC⟩,hl⟩ := bounded_approximation hi
    (div_pos (pow_pos (half_pos he) 2) (weight_pos ha s))
  obtain ⟨d,hd⟩ := exists_nat_gt C
  have hm := hg.continuous.measurable
  have hj : MemLp g 2 (iid k) := MemLp.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun z => hC z)
  have h₂ := Readout.error ha hf hi hm hj (half_pos he) hl
  refine ⟨clip d P,hP.clip d,capped_clip d P,?_⟩
  filter_upwards [h₁,h₂] with w h₁' h₂'
  have heq : run a U V (clip d P) w = bound d ∘ run a U V P w :=
    funext (eval_clip d w.2.1 (scaled (size w) (initial a U V w)) P)
  have ht := bounded_error (size w) d (run a U V P w) (read s f w) (read s g w)
    (fun i => (hC _).trans hd.le)
  rw [← heq] at ht
  exact ht.trans_lt ((add_lt_add h₁' h₂').trans_eq (add_halves _))

end RegularCapacity.Guard
end
