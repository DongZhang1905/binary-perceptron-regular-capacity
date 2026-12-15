import RegularCapacity.Obstruction.Fixed

/-!
# Necessary approximation property of regular algorithms
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

open Endpoint

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℝ}

theorem feasible_iff (hm : 0 < m) (x : ι → ℝ) :
    violation m x ≤ 0 ↔ ∀ i, 0 ≤ x i := by
  have h (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ negative (x i) := le_max_left _ _
  rw [violation,div_le_iff₀ hm,zero_mul,
    show (∑ i, negative (x i)) ≤ 0 ↔ (∑ i, negative (x i)) = 0 from
      ⟨fun h' => le_antisymm h' (Finset.sum_nonneg h),fun h' => h'.le⟩,Finset.sum_eq_zero_iff_of_nonneg h]
  simp [negative]

theorem near_iff (hm : 0 < m) (η n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    near m n η 0 A x ↔ ∃ y, (∀ j, |y j| = 1) ∧ gap x y ≤ η*√n ∧ ∀ i, 0 ≤ (A *ᵥ y) i := by
  unfold near
  constructor
  · rintro ⟨s,hs,hv⟩
    exact ⟨_,abs_signing s,hs,(feasible_iff hm _).1 hv⟩
  · rintro ⟨y,hy,hg,hv⟩
    obtain ⟨s,rfl⟩ := (all_signings y).2 hy
    exact ⟨s,hg,(feasible_iff hm _).2 hv⟩

universe u v
variable {C : Experiment.{u} → Prop} {a : ℝ}

/-- A necessary property even if computation is unlimited. The maps
and their Lipschitz bound can depend on the requested accuracy. -/
def Witnessed (C : Experiment.{u} → Prop) (a : ℝ) :=
  ∀ η > 0, ∃ (L : ℝ) (T : ℕ → Trial.{u,v}),
    (∀ i x, C ((T i).frozen x)) ∧
    (∀ i, (T i).e.L ≤ L) ∧
    Tendsto (fun i => (T i).e.n) atTop atTop ∧
    Tendsto (fun i => (T i).e.aspect) atTop (𝓝 a) ∧
    Tendsto (fun i => (T i).chance η 0) atTop (𝓝 1)

theorem no_witness (ha : 0 < a) (h : Excluded C a)
    (hD : ∀ e, C e → Concentration e.μ e.D e.n) : ¬Witnessed.{u,v} C a := by
  intro hw
  obtain ⟨b,hb,hL⟩ := obstruction.{u,v} ha h hD
  obtain ⟨L,T,hC,hl,hn,hr,ht⟩ := hw b hb
  obtain ⟨d,hd,N,hN⟩ := hL L
  have h₁ : Tendsto (fun i => Real.exp (-(d*(T i).e.n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop hd)
  refine not_le_of_gt (zero_lt_one' ℝ) (le_of_tendsto_of_tendsto ht h₁ ?_)
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.1 hr).eventually (gt_mem_nhds hb)
  filter_upwards [hn.eventually (eventually_ge_atTop (N:ℝ)),h₂] with i hi hj
  rw [Real.norm_eq_abs] at hj
  apply le_trans _ (hN (T i) (hC i) hi hj.le (hl i))
  refine measureReal_mono ?_
  rintro y ⟨s,hs,hv⟩
  exact ⟨s,hs,hv.trans hb.le⟩

end RegularCapacity.Obstruction
end
