import RegularCapacity.Spectral.Elimination
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Uniform passage from regularized diagonal tests to the joint bound

The cutoff and the permissible test error are chosen at the target
accuracy, before any data-dependent choice. The limiting statement works
with an arbitrary filter, including uniformity over further parameters.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def excess (n D S : ℝ) (W : κ → ℝ) (R : ι → ℝ) :=
  max 0 (D + avg n (fun i => loss S (R i)) - (avg n (fun j => √(W j)))^2)

theorem excess_le {n η D S e K : ℝ} {W : κ → ℝ} {R : ι → ℝ}
    (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hw : ∀ j, 0 ≤ W j) (hr : ∀ i, 0 ≤ R i)
    (hd : 0 ≤ D) (hS : avg n W ≤ S)
    (hT : avg n W ≤ K) (hm : √((Fintype.card ι : ℝ) / n) ≤ K)
    (hp : 0 < η) (hlt : η ≤ 1/2) (he : 0 ≤ e) (htest : Test n η D S e W R) :
    excess n D S W R ≤ 16*η*K + 4*(3+K)*(e/η) := by
  let A := D + avg n (fun i => loss S (R i))
  let H := (avg n (fun j => √(W j)))^2
  have ht := avg_nonneg hn.le hw
  have hk := ht.trans hT
  have hH : H ≤ avg n W := by
    have hsq := sq_avg_le hn hc (fun j => √(W j))
    simpa only [Real.sq_sqrt (hw _)] using hsq
  have hq : 1/4 ≤ (1-η)^2 := by nlinarith
  have hu := test_to_joint hn hc hw hr hd hS hp (by linarith) he htest
  have hne := div_nonneg he hp.le
  have h₁ := mul_le_mul_of_nonneg_right
    (show 2*(1+η) + √((Fintype.card ι : ℝ) / n) ≤ 3+K by linarith) hne
  have h₂ := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*η-η^2 by nlinarith)
  have h₃ := mul_le_mul_of_nonneg_left hT hp.le
  have epos : 0 ≤ 16*η*K + 4*(3+K)*(e/η) := by positivity
  change max 0 (A - H) ≤ _
  refine max_le epos ?_
  rcases le_total A H with h|h
  · exact (sub_nonpos.mpr h).trans epos
  have h₄ := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h)
  change (1-η)^2 * A ≤ H + _ + _ at hu
  linarith


/-- Fixed-tolerance form. Only the bounds on aspect ratio and trace
enter the choice of the two positive constants. -/
theorem choose_cutoff (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Set.Ioc (0 : ℝ) (1/2), ∃ e > 0,
      16*η*K + 4*(3+K)*(e/η) < ε := by
  have ha : ContinuousAt (fun t : ℝ => 16*t*K) 0 := by fun_prop
  have small := (ha.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually_lt_const
     (show 16*(0:ℝ)*K < ε by simpa using hε)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨η,hη,ht⟩ := (hs.and small).exists
  refine ⟨η,⟨hη.1,hη.2.le⟩,?_⟩
  have hb : ContinuousAt (fun e : ℝ => 16*η*K + 4*(3+K)*(e/η)) 0 := by fun_prop
  have he := (hb.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually_lt_const
     (show 16*η*K + 4*(3+K)*((0 : ℝ)/η) < ε by simpa using ht)
  exact ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and he).exists

theorem joint_limit {α : Type*} {l : Filter α} {I J : α → Type*}
    [∀ x, Fintype (I x)] [∀ x, Fintype (J x)] {n D S : α → ℝ}
    {W : ∀ x, J x → ℝ} {R : ∀ x, I x → ℝ} {K : ℝ}
    (hb : ∀ᶠ x in l, 0 < n x ∧ (Fintype.card (J x) : ℝ) = n x ∧
      (∀ j, 0 ≤ W x j) ∧ (∀ i, 0 ≤ R x i) ∧ 0 ≤ D x ∧
      avg (n x) (W x) ≤ S x ∧ avg (n x) (W x) ≤ K ∧
      √((Fintype.card (I x) : ℝ) / n x) ≤ K)
    (tests : ∀ η ∈ Set.Ioc (0 : ℝ) (1/2), ∀ e > 0,
      ∀ᶠ x in l, Test (n x) η (D x) (S x) e (W x) (R x)) :
    Tendsto (fun x => excess (n x) (D x) (S x) (W x) (R x)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun _ =>
    ha.trans_le (le_max_left _ _)),?_⟩
  intro ε hε
  obtain ⟨η,hη,e,he,hlt⟩ := choose_cutoff K hε
  apply (hb.and (tests η hη e he)).mono
  rintro x ⟨⟨hn,hc,hw,hr,hd,hs,hT,hm⟩,ht⟩
  exact lt_of_le_of_lt (excess_le hn hc hw hr hd hs hT hm hη.1 hη.2 he.le ht) hlt

end RegularCapacity.Spectral
end
