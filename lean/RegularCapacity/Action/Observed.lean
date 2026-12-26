import RegularCapacity.Action.Multipliers
import RegularCapacity.Canonical.Paths
import RegularCapacity.Smoothing.Kernel

/-!
# The standard Brownian coordinate and displacements known at a fixed time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Columns Canonical ProbabilityTheory Brownian
open scoped Real
variable {u v w c a C M : ℝ} {T : Test}

abbrev L2 := Lp ℝ 2 law

def prior := (RegularCapacity.Positive.natural observations).past law

def pin (u : ℝ) : L2 :=
  (((motion observations).hasLaw_eval u.toNNReal).hasGaussianLaw.memLp
    (p := 2) (by norm_num)).toLp _

def mean (f : ℝ → ℝ) (D : L2) := ∫ ω, f (D ω) ∂law

theorem pin_ae (u : ℝ) : ⇑(pin u) =ᵐ[law] obs observations u.toNNReal :=
  MemLp.coeFn_toLp _

theorem pin_zero : pin 0 = 0 := by
  apply Lp.ext
  refine (pin_ae 0).trans ?_
  rw [Real.toNNReal_zero]
  filter_upwards [(motion observations).eval_zero_ae_eq_zero,Lp.coeFn_zero ℝ 2 law] with ω h e
  exact h.trans e.symm

theorem pin_one : pin 1 = Z := by
  apply Lp.ext
  exact (pin_ae 1).trans ((obs_eq observations 1).symm.trans
    (RegularCapacity.Positive.endpoint_ae observations).symm)

theorem pin_known (hu : 0 ≤ u) : pin u ∈ prior.space u := by
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  have hk := (known observations (le_refl u.toNNReal)).stronglyMeasurable
  rw [info,Real.coe_toNNReal _ hu] at hk
  exact ⟨_,hk,pin_ae u⟩

theorem known_rep {D : L2} (h : D ∈ prior.space u) (hu : 0 ≤ u) :
    ∃ X : Paths → ℝ, Measurable[info observations u.toNNReal] X ∧ ⇑D =ᵐ[law] X := by
  obtain ⟨X,hX,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp h
  rw [info,Real.coe_toNNReal _ hu]
  exact ⟨X,hX.measurable,he⟩

theorem shift_known {D : L2} (h : D ∈ prior.space u) {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ C) :
    ∃ Y : L2, Y ∈ prior.space u ∧ ⇑Y =ᵐ[law] f ∘ D := by
  have hm : MemLp (f ∘ D) 2 law :=
    MemLp.of_bound (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable D)) C
      (Eventually.of_forall fun ω => by simpa only [Function.comp_apply,Real.norm_eq_abs] using hb (D ω))
  refine ⟨hm.toLp _,mem_lpMeas_iff_aestronglyMeasurable.mpr ?_,hm.coeFn_toLp⟩
  exact (hf.comp_aestronglyMeasurable (mem_lpMeas_iff_aestronglyMeasurable.mp h)).congr
    hm.coeFn_toLp.symm

end RegularCapacity.Action
end

/-!
# Gaussian heat transport of the value along an adapted path
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Columns Canonical ProbabilityTheory Brownian
open scoped Real
variable {u v w c a C M : ℝ} {T : Test}

def evolve (f : ℝ → ℝ) (t x : ℝ) := ∫ g, f (x+√t*g) ∂Smoothing.normal

theorem evolve_zero (f : ℝ → ℝ) : evolve f 0 = f := by
  ext x
  simp [evolve]

theorem mean_int {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ C*(1+|y|)) (D : L2) :
    Integrable (fun ω => f (D ω)) law := by
  have hi := (Lp.memLp D).integrable (by norm_num : (1:ENNReal) ≤ 2)
  refine (((integrable_const (1:ℝ)).add hi.abs).const_mul C).mono'
    (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable D)) (Eventually.of_forall fun ω => ?_)
  simpa only [Pi.add_apply,Real.norm_eq_abs,Function.comp_apply] using hb (D ω)

theorem evolve_inc {f : ℝ → ℝ} (hf : Measurable f) (hu : 0 ≤ u) (hv : u ≤ v) (x : ℝ) :
    Smoothing.heat u.toNNReal v.toNNReal f x = evolve f (v-u) x := by
  have hs := Smoothing.normal_scale (v.toNNReal-u.toNNReal)
  have hm : Measurable (fun y : ℝ => f (x+y)) := hf.comp (measurable_const.add measurable_id)
  unfold Smoothing.heat Smoothing.noise
  rw [← hs.map_eq,integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [evolve,NNReal.coe_sub (Real.toNNReal_mono hv),Real.coe_toNNReal u hu,
    Real.coe_toNNReal v (hu.trans hv)]

theorem mean_step {A : L2} (hA : A ∈ prior.space u) (hu : 0 ≤ u) (hv : u ≤ v)
    (hg : GaussianPath.Growth T C) :
    mean T.f (pin v + A) = mean (evolve T.f (v-u)) (pin u + A) := by
  obtain ⟨X,hx,he⟩ := known_rep ((prior.space u).add_mem (pin_known hu) hA) hu
  let Y := Bridge.delta observations u.toNNReal v.toNNReal
  have hy : Measurable Y := Bridge.meas_delta _ _ _
  have hi : IndepFun X Y law :=
    indep_of_indep_of_le_left (Brownian.indep observations (Real.toNNReal_mono hv)).symm hx.comap_le
  let g (z : ℝ × ℝ) := T.f (z.1+z.2)
  have hm : Measurable g := T.cont.measurable.comp (measurable_fst.add measurable_snd)
  have ht : (fun ω => T.f ((pin v + A) ω)) =ᵐ[law] (fun ω => g (X ω,Y ω)) := by
    filter_upwards [Lp.coeFn_add (pin u) A,Lp.coeFn_add (pin v) A,he.symm,pin_ae u,pin_ae v]
      with ω h₁ h₂ h₃ h₄ h₅
    simp only [g,h₂,h₃,h₁,Pi.add_apply,h₄,h₅,Y,Bridge.delta,Pi.sub_apply]
    congr 1
    ring
  have hxm := hx.mono (info_le observations _) le_rfl
  have hp := Bridge.product_conditional hxm hy hi hm ((mean_int T.cont hg.value _).congr ht)
  rw [Smoothing.increment_law observations (Real.toNNReal_mono hv)] at hp
  unfold mean
  rw [integral_congr_ae ht,← integral_condExp hxm.comap_le,integral_congr_ae hp]
  apply integral_congr_ae
  filter_upwards [he] with ω hw
  rw [hw]
  exact evolve_inc T.cont.measurable hu hv _

end RegularCapacity.Action
end

/-!
# Control costs from one quadratic minimization and a heat step
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Columns Canonical ProbabilityTheory Brownian
open scoped Real
variable {u v w c a C M : ℝ} {T : Test}
open GaussianPath LimitClock
variable {i : Checkpoint} {s : Finset Checkpoint} {l : Checkpoint → ℝ}
variable {G J U S : Test} {R R' B K d x y δ : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}

def Regular (T : Test) (K : ℝ) := (∃ C, Growth T C) ∧ 0 ≤ K ∧ ∀ y, T.dd y ∈ Icc 0 K

def Ready (T : Test) (R : ℝ) := ∃ K, Regular T K ∧ R*K < 1

def Lower (J T : Test) (d : ℝ) :=
  ∀ x, J.f x = T.f (x-d*J.d x)+d/2*(J.d x)^2

def Major (U G : Test) (r : ℝ) :=
  ∀ y z, G.f (y+r*z)-r/2*z^2 ≤ U.f y

def Policy (s : Finset Checkpoint) (l : Checkpoint → ℝ) (M w u : ℝ) (G : Test) :=
  ∀ A : L2, A ∈ prior.space u → ∃ X : L2, expense prior w s l X +
    M*deficit (Z+A+X) ≤ mean G.f (pin u+A)

theorem Ready.growth (h : Ready T R) : ∃ C, Growth T C := by
  obtain ⟨_,h,_⟩ := h
  exact h.1

theorem Lower.displace (hh : Lower J T d) (hj : Growth J C) (ht : Growth T B)
    {A : L2} (hA : A ∈ prior.space u) :
    ∃ Y : L2, Y ∈ prior.space u ∧ mean J.f A = mean T.f (A-d • Y)+d/2*‖Y‖^2 := by
  have hcont : Continuous J.d := continuous_iff_continuousAt.2 fun z => (J.second z).continuousAt
  obtain ⟨Y,hY,he⟩ := shift_known hA hcont hj.first
  refine ⟨Y,hY,?_⟩
  rw [mean,mean,Projection.norm_sq,← integral_const_mul,← integral_add
    (mean_int T.cont ht.value _) ((Lp.memLp Y).integrable_sq.const_mul _)]
  apply integral_congr_ae
  filter_upwards [he,Lp.coeFn_sub A (d • Y),Lp.coeFn_smul d Y] with ω hy ha hd
  simp only [ha,Pi.sub_apply,hd,Pi.smul_apply,smul_eq_mul,hy,Function.comp_apply]
  exact hh _

theorem advance (hu : 0 ≤ u) (hv : u ≤ v) (ht : Growth T B)
    (hj : Growth J C) (hh : Lower J T d) (he : G.f = evolve J.f (v-u))
    {A : L2} (hA : A ∈ prior.space u) :
    ∃ Y : L2, Y ∈ prior.space v ∧
      mean G.f (pin u + A) = mean T.f (pin v + (A-d • Y))+d/2*‖Y‖^2 := by
  have hv' := hu.trans hv
  obtain ⟨Y,hY,h⟩ := hh.displace hj ht ((prior.space v).add_mem (pin_known hv')
    (prior.increasing hv hA))
  refine ⟨Y,hY,?_⟩
  rw [← add_sub_assoc,he,← mean_step hA hu hv hj,h]

end RegularCapacity.Action
end

/-!
# Assembling the adapted correction backward over the checkpoints
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Columns Canonical ProbabilityTheory Brownian
open scoped Real
variable {u v w c a C M : ℝ} {T : Test}
open GaussianPath LimitClock
variable {i : Checkpoint} {s : Finset Checkpoint} {l : Checkpoint → ℝ}
variable {G J U S : Test} {R R' B K d x y δ : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}

def FinalCost (T : Test) (M δ : ℝ) :=
  Ready T 0 ∧ (∀ y, M*Endpoint.negative y ≤ T.f y) ∧ ∀ y ≥ 0, T.f y ≤ δ

theorem FinalCost.cost (h : FinalCost T M δ) (A : L2) :
    M * deficit A ≤ mean T.f A := by
  obtain ⟨_,hg⟩ := h.1.growth
  rw [Projection.deficit,← integral_const_mul]
  exact integral_mono ((Endpoint.negative_integrable
    ((Lp.memLp A).integrable (by norm_num))).const_mul M)
    (mean_int T.cont hg.value A) fun ω => h.2.1 _

theorem FinalCost.policy (ht : FinalCost T M δ) (hw : 0 < w) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hj : Growth J C) (hh : Lower J T (radius w)) (he : G.f = evolve J.f (1-u)) :
    Policy ∅ l M w u G := by
  intro A hA
  obtain ⟨_,hg⟩ := ht.1.growth
  obtain ⟨Y,_,h⟩ := advance hu hv hg hj hh he hA
  refine ⟨-(radius w • Y),?_⟩
  rw [expense_empty prior hw,h,pin_one,← add_sub_assoc,← sub_eq_add_neg,add_comm]
  exact add_le_add (ht.cost _) le_rfl

theorem Policy.extend (hi : i ∉ s) (hmin : ∀ j ∈ s, i ≤ j) (hw : 0 < w)
    (hl : 0 ≤ l i) (hu : 0 ≤ u) (hv : u ≤ i) (ht : Ready T R)
    (hj : Growth J C) (hh : Lower J T (radius w-radius (w+l i)))
    (he : G.f = evolve J.f (i-u)) (h : Policy s l M (w+l i) i T) :
    Policy (insert i s) l M w u G := by
  intro A hA
  obtain ⟨_,hg⟩ := ht.growth
  obtain ⟨Y,hY,hstep⟩ := advance hu hv hg hj hh he hA
  let d := radius w-radius (w+l i)
  obtain ⟨X,hX⟩ := h (A-d • Y) ((prior.space i).sub_mem (prior.increasing hv hA)
    ((prior.space i).smul_mem d hY))
  refine ⟨X-d • Y,?_⟩
  rw [hstep,show Z+A+(X-d • Y) = Z+(A-d • Y)+X by abel]
  dsimp only [d] at *
  linarith only [hX,expense_step hi hmin hY hw hl X]

end RegularCapacity.Action
end
