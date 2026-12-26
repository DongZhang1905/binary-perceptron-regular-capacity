import RegularCapacity.Columns.LawLimit
import RegularCapacity.Columns.Polynomial
import RegularCapacity.Columns.Join

/-!
# Extending a dense set of laws from their smooth-test bounds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open scoped Real
variable {ι : Type*} {r : ℝ} {c : ι → ℝ} {A : ι → Law}

theorem test_bound (T : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (-1:ℝ) 1, |T.dd x| ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    T.continuous.continuousOn
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun x hx =>
    (Real.norm_eq_abs _).ge.trans ((h x hx).trans (le_max_right _ _))⟩

structure Seeds (r : ℝ) (c : ι → ℝ) (A : ι → Law) : Prop where
  range : r ∈ Icc 0 1
  dense : ∀ y ∈ Icc r 1, ∃ v : ℕ → ι, Tendsto (fun k => c (v k)) atTop (𝓝 y)
  moment : ∀ i, (A i).moment = c i
  estimate : ∀ i j (T : Test) (C : ℝ), (∀ x ∈ Icc (-1:ℝ) 1, |T.dd x| ≤ C) →
    |2*((A j).eval T.f-(A i).eval T.f)| ≤ C*|c j-c i|
  mono : ∀ i j, c i < c j → ∀ T : Test, (∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ T.dd x) →
    (A i).eval T.f ≤ (A j).eval T.f

structure Curve (r : ℝ) (M : ℝ → Law) : Prop where
  range : r ∈ Icc 0 1
  moment : ∀ x ∈ Icc r 1, (M x).moment = x
  cont : ∀ f, Continuous f → Continuous (fun x => (M x).eval f)
  estimate : ∀ x y (T : Test) (C : ℝ), (∀ z ∈ Icc (-1:ℝ) 1, |T.dd z| ≤ C) →
    |2*((M y).eval T.f-(M x).eval T.f)| ≤ C*|y-x|
  mono : ∀ x ∈ Icc r 1, ∀ y ∈ Icc r 1, x ≤ y → ∀ T : Test,
    (∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ T.dd z) → (M x).eval T.f ≤ (M y).eval T.f

def Extends (c : ι → ℝ) (A : ι → Law) (M : ℝ → Law) : Prop :=
  ∀ i, ∀ f, Continuous f → (A i).eval f = (M (c i)).eval f

theorem cut_distance (a b x y : ℝ) : |cut a b x-cut a b y| ≤ |x-y| := by
  have h : LipschitzWith 1 (cut a b) := (LipschitzWith.id.const_min b).const_max a
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul x y

variable (h : Seeds r c A)
include h
theorem Seeds.limit (x : ℝ) : ∃ (N : Law) (v : ℕ → ι),
    Tendsto (fun k => c (v k)) atTop (𝓝 (cut r 1 x)) ∧
    ∀ f, Continuous f → Tendsto (fun k => (A (v k)).eval f) atTop (𝓝 (N.eval f)) := by
  obtain ⟨v,hv⟩ := h.dense _ (cut_range h.range.2 x)
  obtain ⟨N,u,hu,he⟩ := Law.extract (A ∘ v)
  exact ⟨N,v ∘ u,hv.comp hu.tendsto_atTop,he⟩

end RegularCapacity.Columns
end

/-!
# Continuity of the extended curve and constancy on time plateaus
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open scoped Real
variable {ι : Type*} {r : ℝ} {c : ι → ℝ} {A : ι → Law}

theorem smooth_continuous {M : ℝ → Law}
    (h : ∀ x y (T : Test) (C : ℝ), (∀ z ∈ Icc (-1:ℝ) 1, |T.dd z| ≤ C) →
      |2*((M y).eval T.f-(M x).eval T.f)| ≤ C*|y-x|) :
    ∀ f, Continuous f → Continuous (fun x => (M x).eval f) := by
  intro f hf
  apply continuous_iff_continuousAt.mpr
  intro x
  apply extend_tests _ hf
  intro T
  obtain ⟨C,hC,hb⟩ := test_bound T
  have hh : LipschitzWith C.toNNReal (fun x => (M x).eval T.f) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hC.le]
    have hi := h z y T C hb
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hi
    linarith only [hi,abs_nonneg ((M y).eval T.f - (M z).eval T.f)]
  exact hh.continuous.tendsto x

theorem Seeds.extend (h : Seeds r c A) (hc : ∀ i, c i ∈ Icc r 1) :
    ∃ M : ℝ → Law, Curve r M ∧ Extends c A M := by
  choose M v hv hm using h.limit
  have he (x y : ℝ) (T : Test) (C : ℝ) (hb : ∀ z ∈ Icc (-1:ℝ) 1, |T.dd z| ≤ C) :
      |2*((M y).eval T.f-(M x).eval T.f)| ≤ C*|y-x| := by
    have ht := le_of_tendsto_of_tendsto
      (((hm y _ T.cont).sub (hm x _ T.cont)).const_mul 2).abs
      (((hv y).sub (hv x)).abs.const_mul C)
      (.of_forall fun k => h.estimate (v x k) (v y k) T C hb)
    exact ht.trans (mul_le_mul_of_nonneg_left (cut_distance _ _ _ _)
      ((abs_nonneg _).trans (hb 0 (by norm_num))))
  refine ⟨M,⟨h.range,?_,smooth_continuous he,he,?_⟩,?_⟩
  · intro x hx
    have ht := hv x
    rw [cut_eq hx] at ht
    exact tendsto_nhds_unique (hm x _ (show Continuous (fun x : ℝ => x^2) from continuous_id.pow 2))
      (ht.congr fun i => (h.moment (v x i)).symm)
  · intro x hx y hy hxy T hT
    rcases hxy.eq_or_lt with rfl|hlt
    · exact le_rfl
    have ht := hv x
    have hu := hv y
    rw [cut_eq hx] at ht
    rw [cut_eq hy] at hu
    exact le_of_tendsto_of_tendsto (hm x _ T.cont) (hm y _ T.cont)
      ((ht.eventually_lt hu hlt).mono fun k hk => h.mono _ _ hk T hT)
  intro i f hf
  have ht := hv (c i)
  rw [cut_eq (hc i)] at ht
  have hs (T : Test) : (A i).eval T.f = (M (c i)).eval T.f := by
    obtain ⟨C,_,hb⟩ := test_bound T
    have hu := le_of_tendsto_of_tendsto
      (((hm (c i) _ T.cont).sub_const ((A i).eval T.f)).const_mul 2).abs
      ((ht.sub_const (c i)).abs.const_mul C)
      (.of_forall fun k => h.estimate i (v (c i) k) T C hb)
    rw [sub_self,abs_zero,mul_zero,abs_nonpos_iff] at hu
    linarith only [hu]
  have ht' : Tendsto (fun _ : ℕ => (A i).eval f) atTop (𝓝 ((M (c i)).eval f)) := by
    apply extend_tests (M := fun _ => A i) _ hf
    intro T
    rw [hs T]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht'

end RegularCapacity.Columns
end
