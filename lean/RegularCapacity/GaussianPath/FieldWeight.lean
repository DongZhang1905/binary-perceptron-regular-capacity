import RegularCapacity.GaussianPath.ColumnBracket

/-!
# A predictable factor chosen at the start of the interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {e : Experiment.{u}} {s t : ℝ}
open Step
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {Z : Sample e → ℝ}

def scaleAt (s : ℝ) (x : Sample e → ℝ) (K : ℝ → Index e → Sample e → ℝ)
    (u : ℝ) (q : Index e) := if s ≤ u then x * K u q else 0

variable {x : Sample e → ℝ} {L : ℝ}

theorem weight_top (hx : StronglyMeasurable[info e s] x) (hb : ∀ w, ‖x w‖ ≤ L) :
    MemLp x ⊤ (law e) :=
  MemLp.of_bound (hx.mono (info_le e s)).aestronglyMeasurable L (.of_forall hb)

theorem Field.scale (h : Field e K) (hx : StronglyMeasurable[info e s] x) (hb : ∀ w, ‖x w‖ ≤ L) :
    Field e (scaleAt s x K) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u hs hu q
    unfold scaleAt
    split
    · exact (hx.mono (info_mono e ‹_›)).mul (h.known hs hu q)
    · exact stronglyMeasurable_const
  · intro u hs hu q
    unfold scaleAt
    split
    · exact (weight_top hx hb).mul (h.four hs hu q)
    · exact MemLp.zero
  · intro q
    simp only [scaleAt,ite_apply,Pi.mul_apply,Pi.zero_apply]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (((hx.mono (info_le e s)).measurable.comp measurable_snd).mul (h.joint q)) measurable_const
  intro q
  obtain ⟨b,bh⟩ := h.bounded q
  refine ⟨L^2*max 0 b,?_⟩
  intro u hs hu
  unfold scaleAt
  split
  · rw [mul_comm]
    exact (bounded_mul (h.two hs hu q) hb).trans
      (mul_le_mul_of_nonneg_left ((bh hs hu).trans (le_max_right _ _)) (sq_nonneg _))
  · simp only [second,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),integral_zero]
    positivity

theorem elementary_scale (hm : Mesh τ n δ) (h₀ : τ 0 = s) (x : Sample e → ℝ) :
    elementary e (scaleAt s x K) τ n = x * elementary e K τ n := by
  unfold elementary pulse
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : s ≤ τ k := h₀ ▸ hm.mono (Nat.zero_le k)
  simp only [scaleAt,ite_eq_left hs,Finset.mul_sum,mul_assoc]

theorem gapAt_scale (h : Field e K) (hb : ∀ w, ‖x w‖ ≤ L)
    {a : ℝ} (ha : s ≤ a) (hs : 0 ≤ a) (ht : a ≤ t) (hr : t < 1) :
    gapAt e (scaleAt s x K) a t ≤ L^2 * gapAt e K a t := by
  unfold gapAt mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [Pi.sub_apply,scaleAt,ite_eq_left ha,ite_eq_left (ha.trans ht)]
  rw [← mul_sub,mul_comm]
  exact bounded_mul ((h.two (hs.trans ht) hr q).sub (h.two hs (ht.trans_lt hr) q)) hb

theorem meshCost_scale (h : Field e K) (hx : StronglyMeasurable[info e s] x)
    (hb : ∀ w, ‖x w‖ ≤ L) (hm : Mesh τ n δ) (h₀ : τ 0 = s) :
    meshCost e (scaleAt s x K) τ n ≤ L^2 * meshCost e K τ n := by
  unfold meshCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have ha : s ≤ τ k := h₀ ▸ hm.mono (Nat.zero_le k)
  have hs := hm.nonnegative k
  have hu := (hm.intervals k (Finset.mem_range.mp hk)).1
  have hr := hm.end_le (Finset.mem_range.mp hk)
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((h.scale hx hb).gapAt_int hs hu hr)
    ((h.gapAt_int hs hu hr).const_mul _) measurableSet_Ioo fun _ hv =>
      gapAt_scale h hb ha hs hv.1.le (hv.2.trans_le hr)

theorem Integral.scale (h : Integral e K s t Z) (hx : StronglyMeasurable[info e s] x)
    (hb : ∀ w, ‖x w‖ ≤ L) : Integral e (scaleAt s x K) s t (x * Z) := by
  have hm := subgrid_mesh h.start h.le h.finish h.pre
  have h₀ (n) : subgrid s t n 0 = s := by simp [subgrid,grid]
  refine ⟨h.field.scale hx hb,h.start,h.le,h.finish,h.pre,(weight_top hx hb).mul h.two,?_,?_⟩
  · have hv := h.coeff.const_mul (L^2)
    rw [mul_zero] at hv
    exact squeeze_zero (fun _ => meshCost_nonneg _ _ _ _)
      (fun n => meshCost_scale h.field hx hb (hm n) (h₀ n)) hv
  have hv := h.value.const_mul (L^2)
  rw [mul_zero] at hv
  apply squeeze_zero (fun _ => second_nonneg _) _ hv
  intro n
  rw [elementary_scale (hm n) (h₀ n),← mul_sub,mul_comm]
  exact bounded_mul (h.two.sub (h.field.finite_sum (hm n))) hb

end RegularCapacity.GaussianPath
end

/-!
# Random linear combinations chosen at a deterministic time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {e : Experiment.{u}} {s t : ℝ}
open Step
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {Z : Sample e → ℝ}
variable {ι : Type*} {f : ι → ℝ → Index e → Sample e → ℝ} {Y' : ι → Sample e → ℝ}

theorem Integral.zero (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    Integral e 0 s t 0 := by
  have hf : Field e 0 := by
    refine ⟨fun _ _ _ => stronglyMeasurable_const,fun _ _ _ => MemLp.zero,
      fun _ => measurable_const,fun _ => ⟨0,?_⟩⟩
    intros
    simp [second]
  refine ⟨hf,hs,ht,hr,hu,MemLp.zero,?_,?_⟩
  · simp [meshCost,gapAt,mass,second]
  · simp [elementary,pulse,second]

theorem Integral.sum (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1)
    (D : Finset ι) (hi : ∀ i ∈ D, Integral e (f i) s t (Y' i)) :
    Integral e (∑ i ∈ D, f i) s t (∑ i ∈ D, Y' i) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Integral.zero hs ht hr hu
  | @insert i D hn ih =>
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    exact (hi i (Finset.mem_insert_self _ _)).add (ih fun k hk => hi k (Finset.mem_insert_of_mem hk))

variable [Fintype ι] {x : ι → Sample e → ℝ} {L : ℝ}

theorem transform (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1)
    (hi : ∀ i, Integral e (f i) s t (Y' i))
    (hx : ∀ i, StronglyMeasurable[info e s] (x i)) (hb : ∀ i w, ‖x i w‖ ≤ L) :
    Integral e (∑ i, scaleAt s (x i) (f i)) s t (∑ i, x i * Y' i) :=
  Integral.sum hs ht hr hu _ fun i _ => (hi i).scale (hx i) (hb i)

def transformPower (f : ι → ℝ → Index e → Sample e → ℝ)
    (x : ι → Sample e → ℝ) (v : ℝ) (w : Sample e) :=
  ∑ q, (∑ i, x i w * f i v q w)^2

theorem transformed_isometry (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1)
    (hi : ∀ i, Integral e (f i) s t (Y' i))
    (hx : ∀ i, StronglyMeasurable[info e s] (x i)) (hb : ∀ i w, ‖x i w‖ ≤ L) :
    second (law e) (∑ i, x i * Y' i) =
      ∫ v in Ioo s t, ∫ w, transformPower f x v w ∂law e := by
  have h := transform hs ht hr hu hi hx hb
  rw [h.isometry]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [← (h.field.volume_integral (le_refl _) (hs.trans hv.1.le) (hv.2.trans_le hr)).2]
  simp only [vol,transformPower,Finset.sum_apply,scaleAt,ite_eq_left hv.1.le,Pi.mul_apply]

end RegularCapacity.GaussianPath
end
