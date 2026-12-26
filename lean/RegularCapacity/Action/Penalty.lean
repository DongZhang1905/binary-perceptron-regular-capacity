import RegularCapacity.Heat.Contraction
import RegularCapacity.Action.Smooth
import RegularCapacity.Heat.Normal

/-!
# A smooth upper bound on the terminal deficit with arbitrarily small excess
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}

def hyp (c x : ℝ) := √(c^2+x^2)

theorem hyp_sq (c x : ℝ) : hyp c x ^ 2 = c^2+x^2 :=
  Real.sq_sqrt (by positivity)

theorem hyp_bounds (hc : 0 < c) (x : ℝ) :
    c ≤ hyp c x ∧ |x| ≤ hyp c x ∧ hyp c x ≤ c+|x| := by
  have hp : 0 ≤ hyp c x := Real.sqrt_nonneg _
  have he := hyp_sq c x
  exact ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_abs x],
    by nlinarith [sq_abs x,mul_nonneg hc.le (abs_nonneg x),abs_nonneg x]⟩

theorem hyp_pos (hc : 0 < c) (x : ℝ) : 0 < hyp c x := hc.trans_le (hyp_bounds hc x).1

theorem hyp_deriv (hc : 0 < c) (x : ℝ) : HasDerivAt (hyp c) (x/hyp c x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_add (c^2)).sqrt
    (by positivity : c^2+x^2 ≠ 0)
  convert h using 1
  · rfl
  simp only [hyp,Pi.pow_apply]
  field_simp
  ring

theorem hyp_second (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun y => y/hyp c y) (c^2/(hyp c x)^3) x := by
  have hp := hyp_pos hc x
  convert (hasDerivAt_id' x).div (hyp_deriv hc x) hp.ne' using 1
  field_simp
  nlinarith only [hyp_sq c x]

def penalty (M : ℝ) (hc : 0 < c) : Test where
  f := fun y => M/2*(hyp c y-y)
  d := fun y => M/2*(y/hyp c y-1)
  dd := fun y => M/2*(c^2/(hyp c y)^3)
  first := fun y => ((hyp_deriv hc y).sub (hasDerivAt_id' y)).const_mul _
  second := fun y => ((hyp_second hc y).sub_const 1).const_mul _
  continuous := by
    have h : Continuous (hyp c) := continuous_iff_continuousAt.2 fun y =>
      (hyp_deriv hc y).continuousAt
    exact continuous_const.mul (continuous_const.div (h.pow 3) fun y =>
      (pow_pos (hyp_pos hc y) 3).ne')

theorem penalty_ready (hc : 0 < c) (hM : 0 ≤ w) : Ready (penalty w hc) 0 := by
  refine ⟨w/2*(c^2/c^3),regular_of_bounds _ (C := w) ?_ (by positivity) ?_,by simp⟩
  · intro x
    have hp := hyp_pos hc x
    have hr : |x/hyp c x| ≤ 1 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]; exact (hyp_bounds hc x).2.1
    change |w/2*(x/hyp c x-1)| ≤ w
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ w/2)]
    have hb : |x/hyp c x-1| ≤ 2 := by
      linarith only [hr,abs_sub (x/hyp c x) 1,abs_one (α := ℝ)]
    linarith only [mul_le_mul_of_nonneg_left hb hM]
  intro x
  have hp := hyp_pos hc x
  exact ⟨by change 0 ≤ w/2*(c^2/(hyp c x)^3); positivity,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hc.le (hyp_bounds hc x).1 3)) (by positivity)⟩

theorem final_cost (M : ℝ) (hM : 0 ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T, FinalCost T M δ := by
  let c := δ/(M+1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨penalty M hc,penalty_ready hc hM,?_,?_⟩
  · intro y
    have h := (hyp_bounds hc y).2.1
    change M * max 0 (-y) ≤ M/2*(hyp c y-y)
    have ht : max 0 (-y) ≤ (hyp c y-y)/2 := max_le
      (by linarith only [h,le_abs_self y]) (by linarith only [h,neg_le_abs y])
    linarith only [mul_le_mul_of_nonneg_left ht hM]
  intro y hy
  have he : c*(M+1) = δ := div_mul_cancel₀ _ (by positivity)
  have h := (hyp_bounds hc y).2.2
  rw [abs_of_nonneg hy] at h
  change M/2*(hyp c y-y) ≤ δ
  linarith only [mul_le_mul_of_nonneg_left h hM,he,hc,hδ]

end RegularCapacity.Action
end

/-!
# Spatial derivatives and uniform bounds for heat flow, including variance zero
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}
open Smoothing (normal)
variable {s t : ℝ}

theorem evolve_int (h : Growth T C) (t x : ℝ) :
    Integrable (fun g => T.f (x+√t*g)) normal := by
  refine (((integrable_const (1:ℝ)).add (Heat.normal_affine x √t).abs).const_mul C).mono'
    (T.cont.measurable.comp (measurable_const.add
      (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
  exact Eventually.of_forall fun g => by
    simpa only [Pi.add_apply,Real.norm_eq_abs,id_eq] using h.value (x+√t*g)

theorem bounded_int (hf : Continuous f) (h : ∀ y, |f y| ≤ C) (t x : ℝ) :
    Integrable (fun g => f (x+√t*g)) normal :=
  (integrable_const C).mono' (hf.measurable.comp (measurable_const.add
    (measurable_const.mul measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact h _)

theorem evolve_bound (hf : Continuous f) (h : ∀ y, |f y| ≤ C) (t x : ℝ) :
    |evolve f t x| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (bounded_int hf h t x).norm (integrable_const C) (fun z => by
      rw [Real.norm_eq_abs]; exact h _)).trans_eq (by simp))

theorem evolve_cont (hf : Continuous f) (h : ∀ y, |f y| ≤ C) :
    Continuous (fun z : ℝ × ℝ => evolve f z.1 z.2) := by
  refine continuous_of_dominated (F := fun z : ℝ × ℝ => fun y => f (z.2+√z.1*y))
    (bound := fun _ => C) (fun z => (bounded_int hf h _ _).1) ?_
    (integrable_const _) (Eventually.of_forall fun y => ?_)
  · exact fun z => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h _
  exact hf.comp (continuous_snd.add (continuous_fst.sqrt.mul continuous_const))

theorem evolve_deriv (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ y, HasDerivAt f (g y) y) (hb : ∀ y, |g y| ≤ C)
    (hi : Integrable (fun z => f (x+√t*z)) normal) :
    HasDerivAt (evolve f t) (evolve g t x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := normal)
    (F := fun x z => f (x+√t*z)) (F' := fun x z => g (x+√t*z)) (bound := fun _ => C)
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall fun y => (hf.measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable)
    hi (bounded_int hg hb _ _).1 ?_ (integrable_const _) ?_).2
  · exact Eventually.of_forall fun z y _ => by rw [Real.norm_eq_abs]; exact hb _
  refine Eventually.of_forall fun z y _ => ?_
  simpa only [Function.comp_def,mul_one] using
    (hd (y+√t*z)).comp y ((hasDerivAt_id' y).add_const (√t*z))

def average (h : Growth T C) (t : ℝ) : Test where
  f := evolve T.f t
  d := evolve T.d t
  dd := evolve T.dd t
  first := fun _ => evolve_deriv T.cont (cont_d T) T.first h.first (evolve_int h _ _)
  second := fun _ => evolve_deriv (cont_d T) T.continuous T.second h.second
    (bounded_int (cont_d T) h.first _ _)
  continuous := (evolve_cont T.continuous h.second).comp (continuous_const.prodMk continuous_id)

theorem average_regular (h : Growth T C) (hr : Regular T K) (t : ℝ) :
    Regular (average h t) K := by
  refine regular_of_bounds _ (C := C) (evolve_bound (cont_d T) h.first t) hr.nonneg fun x => ?_
  exact ⟨integral_nonneg fun _ => (hr.dd _).1, (integral_mono
    (bounded_int T.continuous h.second t x) (integrable_const K) (fun _ => (hr.dd _).2)).trans_eq
    (by simp)⟩

end RegularCapacity.Action
end

/-!
# Heat equation and a mean value identity reaching the initial time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}
open Smoothing (normal)
variable {s t : ℝ}

theorem kernel_growth (h : Growth T C) : Heat.Growth T.f := by
  have ht : LipschitzWith ⟨C,h.nonneg⟩ T.f := by
    refine LipschitzWith.of_dist_le_mul fun y x => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact slope_bound T.first h.first x y
  exact Heat.of_lipschitz ht

theorem average_equation (h : Growth T C) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun u => evolve T.f u x) (evolve T.dd t x/2) t := by
  have hk := kernel_growth h
  have he : Heat.conv Heat.k T.f t = (average h t).f :=
    funext (Heat.normal_eq T.cont.measurable ht)
  have hd : Heat.conv Heat.kx T.f t = (average h t).d := by
    ext y
    have h₁ := Heat.first hk ht y
    rw [he] at h₁
    exact h₁.unique ((average h t).first y)
  have hdd : Heat.conv Heat.kxx T.f t x = evolve T.dd t x := by
    have h₁ := Heat.second hk ht x
    rw [hd] at h₁
    exact h₁.unique ((average h t).second x)
  rw [← hdd]
  apply (Heat.equation hk ht x).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (Heat.normal_eq T.cont.measurable hs x).symm

theorem scale_estimate (h : Growth T C) (s t x : ℝ) :
    |evolve T.f t x-evolve T.f s x| ≤ C*|√t-√s| * (∫ g, |g| ∂normal) := by
  rw [evolve,evolve,← integral_sub (evolve_int h _ _) (evolve_int h _ _),
    ← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((evolve_int h _ _).sub (evolve_int h _ _)).norm (Smoothing.first.abs.const_mul _) ?_)
  intro g
  have hh := slope_bound T.first h.first (x+√s*g) (x+√t*g)
  simpa only [Real.norm_eq_abs,Pi.sub_apply,add_sub_add_left_eq_sub,
    ← sub_mul,abs_mul,id_eq,mul_assoc] using hh

theorem average_cont (h : Growth T C) (x : ℝ) : Continuous (fun s => evolve T.f s x) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun t => (Real.norm_eq_abs _).le.trans (scale_estimate h s t x))
  simpa using ((((Real.continuous_sqrt.tendsto s).sub_const (√s)).abs.const_mul C).mul_const
    (∫ g, |g| ∂normal))

end RegularCapacity.Action
end

/-!
# Secants at all nonnegative times, including a flat clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Columns GaussianPath
open scoped Real
variable {f g : ℝ → ℝ} {x y r u v w c K C R d b : ℝ} {T G : Test}
open Smoothing (normal)
variable {s t : ℝ}

theorem time_chord (h : Growth T C) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    ∃ z ∈ uIcc s t, evolve T.f t y-evolve T.f s y = evolve T.dd z y/2*(t-s) := by
  have aux {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
      ∃ z ∈ Icc a b, evolve T.f b y-evolve T.f a y = evolve T.dd z y/2*(b-a) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun v => evolve T.f v y)
      (fun v => evolve T.dd v y/2) hab (average_cont h y).continuousOn
      (fun v hv => average_equation h (ha.trans_lt hv.1) y)
    exact ⟨z,Ioo_subset_Icc_self hz,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩
  rcases lt_trichotomy s t with hst|hst|hst
  · rw [uIcc_of_le hst.le]; exact aux hs hst
  · subst t; exact ⟨s,left_mem_uIcc,by simp⟩
  rw [uIcc_of_ge hst.le]
  obtain ⟨z,hz,he⟩ := aux ht hst
  exact ⟨z,hz,by linarith only [he]⟩

theorem time_bound (h : Growth T C) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    |evolve T.f t y-evolve T.f s y| ≤ C/2*|t-s| := by
  obtain ⟨z,_,he⟩ := time_chord h hs ht y
  rw [he,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (evolve_bound T.continuous h.second _ _) (by norm_num)) (abs_nonneg _)

theorem space_bound (h : Growth T C) (t x y : ℝ) :
    |evolve T.f t y-evolve T.f t x| ≤ C*|y-x| :=
  slope_bound (average h t).first (evolve_bound (cont_d T) h.first t) x y

theorem joint_chord (h : Growth T C) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : ℝ) : ∃ z ∈ uIcc x y, ∃ u ∈ uIcc s t,
    evolve T.f t y-evolve T.f s x =
      evolve T.d t z*(y-x) + evolve T.dd u x/2*(t-s) := by
  obtain ⟨z,hz,he⟩ := chord (average h t).first x y
  obtain ⟨u,hu,hf⟩ := time_chord h hs ht x
  refine ⟨z,hz,u,hu,?_⟩
  change evolve T.f t y-evolve T.f t x = evolve T.d t z*(y-x) at he
  linarith only [he,hf]

end RegularCapacity.Action
end
