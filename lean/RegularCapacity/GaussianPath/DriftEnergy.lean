import RegularCapacity.GaussianPath.SpatialDerivative

/-!
# The actual joint limit yields an L² bound for the signed row drift
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}

theorem fixed_energy (e : Experiment.{u}) (w : Sample e) {s t Δ : ℝ} (_hΔ : 0 < Δ)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (l : ℝ → ℝ) :
    (fixedFlow e w s t l / Δ)^2 ≤ rowMean e w s (fun y => l y^2) *
      ((t-s)/Δ) * ((colMass e s t w / e.n)/Δ) := by
  let F := fun i => l (rowValue e i s w)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F (fun i => rowDrift e i s t w)
  have hm := hh.trans (mul_le_mul_of_nonneg_left (row_drift_energy e hs ht hr w)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [fixedFlow,avg,div_pow,div_pow]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm
    (sq_nonneg e.n)) (sq_nonneg Δ)).trans (le_of_eq ?_)
  rw [rowMean,avg]
  unfold F
  ring

variable {U : Primitive}

theorem Observed.rate (h : Observed a E ω K q p t P ν U)
    (hx : Common U x) (hv : Covers v x) (b : Channel) (f : Trial) :
    Tendsto (cellRate E ω v (fun e w s t => flow e w b s t f))
      refineLimit (𝓝 (deriv (U b f) x)) := by
  refine iterated_limit ?_ (hv.slope (hx b f).hasDerivAt)
  exact .of_forall fun k =>
    (h.interval b f (node_mono k (Nat.le_succ (v k)))).div_const _

theorem Observed.fixed (h : Observed a E ω K q p t P ν U)
    (hx : Common U x) (hv : Covers v x) (f : Trial)
    (hc : Tendsto (fun r : ℕ × ℕ => cellSwing E ω r.1 (v r.1) r.2) refineLimit (𝓝 0)) :
    Tendsto (cellRate E ω v (fun e w s t => fixedFlow e w s t f))
      refineLimit (𝓝 (deriv (U .drift f) x)) := by
  have he := h.drift_small hv hc (l := ⇑f) f.continuous f.hasCompactSupport
  have ht := h.rate hx hv .drift f
  simp only [drift_eq] at ht
  simpa only [zero_add,sub_add_cancel] using he.add ht

theorem Synchronized.speed (h : Synchronized a E ω K q p t)
    (hv : Covers v x) (hp : DifferentiableAt ℝ p x) :
    Tendsto (fun r => (rightAt E v r-leftAt E v r)/meshWidth r.1)
      refineLimit (𝓝 (deriv p x)) :=
  hv.differentiate (F := fun i => physical (E i)) hp.hasDerivAt (fun k j => h.phys (node k j))

theorem Synchronized.mass_rate (h : Synchronized a E ω K q p t)
    (hv : Covers v x) (ht : DifferentiableAt ℝ t x) :
    Tendsto (fun r => (colMass (E r.2) (leftAt E v r) (rightAt E v r)
      (ω r.2)/(E r.2).n) / meshWidth r.1) refineLimit (𝓝 (deriv t x)) := by
  refine iterated_limit ?_ (hv.slope ht.hasDerivAt)
  refine .of_forall fun k => ?_
  have he := h.mass (tendsto_const_nhds (x := node k (v k)))
    (tendsto_const_nhds (x := node k (v k+1)))
    (.of_forall fun _ => node_mono k (Nat.le_succ _))
  exact he.div_const _

end RegularCapacity.GaussianPath
end

/-!
# Localization at almost every clock time, simultaneously for all row tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}

variable {U : Primitive}

def DriftBound (a : ℝ) (p t : ℝ → ℝ) (ν : ℝ → ProbabilityMeasure ℝ)
    (U : Primitive) (x : ℝ) :=
  ∀ f : Trial, (deriv (U .drift f) x)^2 ≤
    (a * ∫ y, f y^2 ∂(ν x : Measure ℝ)) * deriv p x * deriv t x

theorem Observed.drift_bound (h : Observed a E ω K q p t P ν U) :
    ∀ᵐ x ∂window, DriftBound a p t ν U x := by
  have hp : ∀ᵐ x ∂window, DifferentiableAt ℝ p x :=
    ae_restrict_of_ae h.pair.phys.lip.ae_differentiableAt_real
  have ht : ∀ᵐ x ∂window, DifferentiableAt ℝ t x :=
    ae_restrict_of_ae h.pair.var.lip.ae_differentiableAt_real
  filter_upwards [window_support,h.calm,h.common,hp,ht] with x hw hc hx hp' ht'
  obtain ⟨v,hv⟩ := cells_cover hw
  intro f
  have hk : HasCompactSupport (fun y => f y^2) :=
    f.hasCompactSupport.comp_left (g := fun y : ℝ => y^2) (by norm_num)
  have hs := h.read hv (f := fun y => f y^2) (f.continuous.pow 2) hk
  have h₁ := (h.fixed hx hv f (hc v hv)).pow 2
  have h₂ := (hs.mul (h.speed hv hp')).mul (h.mass_rate hv ht')
  refine le_of_tendsto_of_tendsto h₁ h₂ (.of_forall fun r => ?_)
  obtain ⟨hs',hr,he⟩ := hv.bounds E r
  exact fixed_energy (E r.2) (ω r.2) (width_pos r.1) hs' hr he f

theorem Observed.instant_bound (h : Observed a E ω K q p t P ν U)
    (hx : Common U x) (hb : DriftBound a p t ν U x) (f : Trial) :
    (h.instant hx .drift f)^2 ≤
      (deriv p x * deriv t x / a) * ∫ y, f y^2 ∂(ν x : Measure ℝ) := by
  change (deriv (U .drift f) x/a)^2 ≤ _
  rw [div_pow]
  refine (div_le_div_of_nonneg_right (hb f) (sq_nonneg a)).trans (le_of_eq ?_)
  have := h.positive
  field_simp

end RegularCapacity.GaussianPath
end

/-!
# Representing a linear functional bounded by a Hilbert seminorm
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open scoped Real InnerProductSpace
variable {S H : Type*} [AddCommGroup S] [Module ℝ S]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {B : ℝ}

theorem represent_pullback (J : S →ₗ[ℝ] H) (A : S →ₗ[ℝ] ℝ) (hB : 0 ≤ B)
    (ha : ∀ f, (A f)^2 ≤ B * ‖J f‖^2) :
    ∃ g : H, ‖g‖^2 ≤ B ∧ ∀ f, A f = ⟪g,J f⟫_ℝ := by
  obtain ⟨R,hR⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have hr (x : J.range) : J (R x) = x := by
    have he := LinearMap.congr_fun hR x
    exact congrArg Subtype.val he
  have bound (f : S) : ‖A f‖ ≤ √B * ‖J f‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Real.norm_eq_abs,sq_abs,mul_pow,
      Real.sq_sqrt hB]
    exact ha f
  let L := A.comp R
  have hL (x : J.range) : ‖L x‖ ≤ √B * ‖x‖ := by
    have hh := bound (R x)
    rw [hr] at hh
    exact hh
  have he (f : S) : L (J.rangeRestrict f) = A f := by
    have hh := bound (R (J.rangeRestrict f)-f)
    rw [map_sub,map_sub,hr] at hh
    change ‖L (J.rangeRestrict f)-A f‖ ≤ √B * ‖J f-J f‖ at hh
    rw [sub_self,norm_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  obtain ⟨M,hM,hn⟩ := exists_extension_norm_eq J.range (L.mkContinuous (√B) hL)
  let D := InnerProductSpace.toDual ℝ H
  refine ⟨D.symm M,?_,fun f => ?_⟩
  · rw [D.symm.norm_map,hn]
    exact (Real.le_sqrt (norm_nonneg _) hB).mp (L.mkContinuous_norm_le (Real.sqrt_nonneg _) hL)
  · rw [InnerProductSpace.toDual_symm_apply]
    exact (he f).symm.trans (hM (J.rangeRestrict f)).symm

end RegularCapacity.GaussianPath
end

/-!
# The instantaneous signed drift has an L² density
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}
open scoped InnerProductSpace

def trialL2 (μ : Measure ℝ) [IsFiniteMeasure μ] : Trial →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f
  map_add' f g := MemLp.toLp_add (f := ⇑f) (g := ⇑g)
    (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
    (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport)
  map_smul' r f := MemLp.toLp_const_smul r (f := ⇑f)
    (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem trial_ae (f : Trial) : ⇑(trialL2 μ f) =ᵐ[μ] ⇑f :=
  MemLp.coeFn_toLp (f := ⇑f) (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

theorem trial_squared (f : Trial) : ‖trialL2 μ f‖^2 = ∫ y, f y^2 ∂μ := by
  rw [Projection.norm_sq]
  apply integral_congr_ae
  filter_upwards [trial_ae f] with y hy
  rw [hy]

theorem trial_pairing (f : Trial) (g : Lp ℝ 2 μ) :
    ⟪g,trialL2 μ f⟫_ℝ = ∫ y, f y*g y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trial_ae f] with y hy
  rw [Real.inner_apply,hy,mul_comm]

structure DriftLaw (a : ℝ) (p t : ℝ → ℝ) (ν : ℝ → ProbabilityMeasure ℝ) (U : Primitive)
    (x : ℝ) (g : ℝ → ℝ) : Prop where
  mem : MemLp g 2 (ν x : Measure ℝ)
  measurable : Measurable g
  energy : a * (∫ y, g y ^ 2 ∂(ν x : Measure ℝ)) ≤ deriv p x * deriv t x
  eval : ∀ f : Trial, deriv (U .drift f) x = a * ∫ y, f y*g y ∂(ν x : Measure ℝ)

variable {U : Primitive}
theorem Observed.drift (h : Observed a E ω K q p t P ν U)
    (hx : Common U x) (hb : DriftBound a p t ν U x) :
    ∃ g, DriftLaw a p t ν U x g := by
  have hn := div_nonneg (mul_nonneg (h.pair.phys.mono.deriv_nonneg (x := x))
    (h.pair.var.mono.deriv_nonneg (x := x))) h.positive.le
  obtain ⟨g,hg,he⟩ := represent_pullback (trialL2 (ν x : Measure ℝ))
    (h.instant hx .drift) hn (fun f => by rw [trial_squared]; exact h.instant_bound hx hb f)
  refine ⟨g,Lp.memLp g,(Lp.stronglyMeasurable g).measurable,?_,fun f => ?_⟩
  · rw [Projection.norm_sq] at hg
    exact (le_div_iff₀' h.positive).mp hg
  · have hi := he f
    rw [trial_pairing] at hi
    rw [mul_comm]
    exact (div_eq_iff h.positive.ne').mp hi

theorem DriftLaw.flat {g : ℝ → ℝ} (ha : 0 < a) (h : DriftLaw a p t ν U x g)
    (hp : deriv p x = 0) : g =ᵐ[(ν x : Measure ℝ)] 0 := by
  have he := h.energy
  rw [hp,zero_mul] at he
  have hg : (∫ y, g y^2 ∂(ν x : Measure ℝ)) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right he ha) (integral_nonneg fun _ => sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    h.mem.integrable_sq).mp hg] with y hy
  exact sq_eq_zero_iff.mp hy

end RegularCapacity.GaussianPath
end

/-!
# All three row readings on the same realization of the clocks
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}

variable {U : Primitive}

structure Fields (a : ℝ) (p t : ℝ → ℝ) (ν : ℝ → ProbabilityMeasure ℝ)
    (U : Primitive) (K : ℝ) (D : RowData p) : Prop where
  law : D.law = ν
  bound : ∀ x, (D.variance x).real univ ≤ maxRate a K/a
  cost : ∀ x, a * (∫ y, D.g x y ^ 2 ∂D.ν x) ≤ deriv p x * deriv t x
  stopped : ∀ x, p x = 0 → D.variance x = 0
  reads : ∀ᵐ x ∂window, Common U x ∧ DriftLaw a p t ν U x (D.g x) ∧
    VarianceLaw a U x (maxRate a K/a) (D.variance x)

theorem Observed.fields (h : Observed a E ω K q p t P ν U) :
    ∃ D : RowData p, Fields a p t ν U K D := by
  have pick (x : ℝ) : ∃ (g : ℝ → ℝ) (σ : Measure ℝ),
      (MemLp g 2 (ν x : Measure ℝ) ∧ Measurable g ∧
        (deriv p x = 0 → g =ᵐ[(ν x : Measure ℝ)] 0) ∧ IsFiniteMeasure σ) ∧
      σ.real univ ≤ maxRate a K/a ∧
      a * (∫ y, g y ^ 2 ∂(ν x : Measure ℝ)) ≤ deriv p x * deriv t x ∧
      (p x = 0 → σ = 0) ∧
      (Common U x ∧ DriftBound a p t ν U x →
        DriftLaw a p t ν U x g ∧ VarianceLaw a U x (maxRate a K/a) σ) := by
    have hn := (div_pos h.maxRate_pos h.positive).le
    by_cases he : Common U x ∧ DriftBound a p t ν U x
    · obtain ⟨g,hg⟩ := h.drift he.1 he.2
      obtain ⟨σ,hσ⟩ := h.variance he.1
      by_cases hx : p x = 0
      · have hz : VarianceLaw a U x (maxRate a K/a) 0 := by
          refine ⟨inferInstance,by simpa using hn,fun f => ?_⟩
          simp only [h.stopped_derivative hx,integral_zero_measure,mul_zero]
        exact ⟨g,0,⟨hg.mem,hg.measurable,hg.flat h.positive,hz.finite⟩,
          hz.mass,hg.energy,fun _ => rfl,fun _ => ⟨hg,hz⟩⟩
      exact ⟨g,σ,⟨hg.mem,hg.measurable,hg.flat h.positive,hσ.finite⟩,hσ.mass,
        hg.energy,fun hx' => (hx hx').elim,fun _ => ⟨hg,hσ⟩⟩
    refine ⟨0,0,⟨MemLp.zero,measurable_zero,fun _ => .rfl,inferInstance⟩,by simpa using hn,
      ?_,fun _ => rfl,fun hx => (he hx).elim⟩
    simpa using (mul_nonneg (h.pair.phys.mono.deriv_nonneg (x := x))
      (h.pair.var.mono.deriv_nonneg (x := x)))
  choose g σ hg using pick
  let D : RowData p := ⟨ν,σ,fun x => (hg x).1.2.2.2,g,fun x => (hg x).1.1,
    fun x => (hg x).1.2.1,fun x => (hg x).1.2.2.1⟩
  refine ⟨D,rfl,fun x => (hg x).2.1,fun x => (hg x).2.2.1,fun x => (hg x).2.2.2.1,?_⟩
  filter_upwards [h.common,h.drift_bound] with x hx hb
  exact ⟨hx,(hg x).2.2.2.2 ⟨hx,hb⟩⟩

variable {D : RowData p}

theorem Observed.row_reads (h : Observed a E ω K q p t P ν U)
    (hd : Fields a p t ν U K D) : RowReads a E ω D := by
  have he (x) : D.ν x = (ν x : Measure ℝ) := by rw [RowData.ν,hd.law]
  constructor
  · intro x v hv f hf hk
    rw [he]
    exact h.read hv hf hk
  · intro l hl hk
    filter_upwards [hd.reads] with x hx
    intro _ v hv
    let f : Trial := ⟨⟨l,hl⟩,hk⟩
    have ht := h.rate hx.1 hv .drift f
    rw [hx.2.1.eval] at ht
    rw [he]
    exact ht
  · intro d hd'
    filter_upwards [hd.reads] with x hx
    intro _ v hv
    let f : Trial := ⟨⟨d,hd'.1⟩,hd'.2.1⟩
    have ht := h.rate hx.1 hv .variance f
    rw [hx.2.2.eval] at ht
    exact ht

end RegularCapacity.GaussianPath
end

/-!
# The joint budget from small signing cost, with both sets of fluxes constructed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}

variable {U : Primitive} {D : RowData p}

structure Coupled (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) (p t : ℝ → ℝ) (P : Path) (ν : ℝ → ProbabilityMeasure ℝ)
    (U : Primitive) (D : RowData p) (L : Remaining.Limit window a) : Prop
    extends Observed a E ω K q p t P ν U where
  fields : Fields a p t ν U K D
  clock : L.C = toObserved.pair.clock
  rates : L.R = D.rates toObserved.pair toObserved.positive.le P
  state : L.state = D.state
  path : L.raw = P
  joint : L.link.Joint

theorem Observed.couple (h : Observed a E ω K q p t P ν U) :
    ∃ D L, Coupled a E ω K q p t P ν U D L := by
  obtain ⟨D,hd⟩ := h.fields
  obtain ⟨L,hc,hr,hs,he,hj⟩ := (h.row_reads hd).budget h.toPrepared h.columns
  exact ⟨D,L,h,hd,hc,hr,hs,he,hj⟩

theorem joint_budget (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Remaining.Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (hq : ProbesCols q) :
    ∃ (E' : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E' i)) (K : ℝ) (p t : ℝ → ℝ)
      (P : Path) (ν : ℝ → ProbabilityMeasure ℝ) (U : Primitive) (D : RowData p)
      (L : Remaining.Limit window a), Coupled a E' ω K q p t P ν U D L := by
  obtain ⟨E',ω,K,p,t,P,ν,U,h⟩ := with_flows ha hr hc hq
  exact ⟨_,_,K,p,t,P,ν,U,h.couple⟩

theorem limit_of_small_cost (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Remaining.Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) :
    ∃ L : Remaining.Limit window a, L.link.Joint ∧ Full L.path := by
  obtain ⟨_,hq⟩ := col_probes
  obtain ⟨_,_,_,_,_,_,_,_,_,L,h⟩ := joint_budget ha hr hc hq
  exact ⟨L,h.joint,L.full⟩

end RegularCapacity.GaussianPath
end
