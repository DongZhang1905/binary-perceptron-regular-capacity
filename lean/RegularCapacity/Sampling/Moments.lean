import RegularCapacity.Sampling.Tape

/-!
# Second moments and orthogonality against past observables
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}
variable {c : Vec k} {X : ℕ → Input k → ℝ} {V : Fin k → Input k → ℝ}

theorem Chain.square (h : Chain P δ c X) (hi : i ≤ k) : MemLp (X i) 2 (iid k) := by
  have hp := h.law i hi
  apply (memLp_two_iff_integrable_sq hp.measurable.aestronglyMeasurable).mpr
  exact (hp.integrable_comp (measurable_id.pow_const 2).aestronglyMeasurable).mpr
    (marginal P δ i).sq_integrable

theorem Chain.moment (h : Chain P δ c X) (hp : Full P) (hd : Uniform δ k) (hi : i ≤ k) :
    (∫ s, (X i s)^2 ∂iid k) = (i:ℝ)*δ := by
  rw [Polarization.pull (h.law i hi) (g := fun x => x^2)
    (measurable_id.pow_const 2).aestronglyMeasurable,← tick_eq hd.1.le]
  exact hp.moment (hd.range hi)

theorem Chain.sign (h : Chain P δ c X) (hp : Full P) (hd : Uniform δ k) :
    ∀ᵐ s ∂iid k, X k s = 1 ∨ X k s = -1 := by
  have hl := h.law k le_rfl
  rw [marginal,hd.last,NNReal.coe_one] at hl
  exact hl.quasiMeasurePreserving.ae hp.1.terminal

theorem Chain.test (h : Chain P δ c X) (hi : i < k) (hf : Before i f)
    (hm : MemLp f 2 (iid k)) :
    (∫ s, f s*X (i+1) s ∂iid k) = ∫ s, f s*X i s ∂iid k := by
  have hg := h.square hi
  have he := condExp_mul_of_stronglyMeasurable_left hf.known.stronglyMeasurable
    (hm.integrable_mul hg) (hg.integrable (by norm_num))
  have hu : (iid k)[f * X (i+1) | Bridge.sees (tape k i)] =ᵐ[iid k] f * X i :=
    he.trans (EventuallyEq.rfl.mul (h.past i hi))
  exact (integral_condExp (tape_meas k i).comap_le (f := f * X (i+1)) (μ := iid k)).symm.trans
    (integral_congr_ae hu)

theorem Before.shock_null {l : Fin k} (hf : Before l.val f) :
    (∫ s, f s * shock l s ∂iid k) = 0 := by
  have hi : IndepFun f (shock l) (iid k) := hf.independent.comp measurable_id measurable_fst
  have he := hi.integral_mul_eq_mul_integral hf.1.aestronglyMeasurable
    (shock_law l).measurable.aestronglyMeasurable
  have hs : (∫ s, shock l s ∂iid k) = 0 := (Polarization.pull (shock_law l)
    measurable_id.aestronglyMeasurable).trans Smoothing.zero
  rw [hs,mul_zero] at he
  exact he

end RegularCapacity.Sampling
end

/-!
# The orthonormal column system before finite-dimensional realization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}
variable {c : Vec k} {X : ℕ → Input k → ℝ} {V : Fin k → Input k → ℝ}

def column (δ : ℝ) (X : ℕ → Input k → ℝ) (l : Fin k) (s : Input k) :=
  (√δ)⁻¹ * (X (l.val+1) s-X l.val s)

theorem Chain.before_column (h : Chain P δ c X) (l : Fin k) :
    Before (l.val+1) (column δ X l) := by
  have ha := h.before (l.val+1) l.isLt
  have hb := (h.before l.val l.isLt.le).mono (Nat.le_succ _)
  refine ⟨measurable_const.mul (ha.1.sub hb.1),?_⟩
  ext s
  exact congrArg (fun t => (√δ)⁻¹ * t) (congrArg₂ (· - ·) (congrFun ha.2 s)
    (congrFun hb.2 s))

theorem Chain.column_square (h : Chain P δ c X) (l : Fin k) :
    MemLp (column δ X l) 2 (iid k) :=
  ((h.square l.isLt).sub (h.square l.isLt.le)).const_mul _

theorem Chain.against (h : Chain P δ c X) (l : Fin k) (hm : MemLp f 2 (iid k)) :
    (∫ s, f s*column δ X l s ∂iid k) =
      (√δ)⁻¹ * ((∫ s, f s*X (l.val+1) s ∂iid k) - ∫ s, f s*X l.val s ∂iid k) := by
  have he (s : Input k) : f s * column δ X l s =
      (√δ)⁻¹*(f s*X (l.val+1) s-f s*X l.val s) := by unfold column; ring
  simp_rw [he]
  rw [integral_const_mul,integral_sub]
  · exact hm.integrable_mul (h.square l.isLt)
  exact hm.integrable_mul (h.square l.isLt.le)

theorem Chain.orthogonal (h : Chain P δ c X) (l : Fin k) (hf : Before l.val f)
    (hm : MemLp f 2 (iid k)) : (∫ s, f s*column δ X l s ∂iid k) = 0 := by
  rw [h.against l hm,h.test l.isLt hf hm,sub_self,mul_zero]

theorem Chain.length (h : Chain P δ c X) (hp : Full P) (hd : Uniform δ k) (l : Fin k) :
    (∫ s, column δ X l s * column δ X l s ∂iid k) = 1 := by
  have hb := h.square l.isLt.le
  have ha := h.square l.isLt
  have he := h.test l.isLt (h.before _ l.isLt.le) hb
  simp_rw [← sq] at he
  have hs (s : Input k) : column δ X l s * column δ X l s =
      ((√δ)⁻¹)^2 * ((X (l.val+1) s)^2 + (X l.val s)^2 -
        2 * (X l.val s * X (l.val+1) s)) := by unfold column; ring
  simp_rw [hs]
  rw [integral_const_mul,integral_sub,integral_add ha.integrable_sq hb.integrable_sq,
    integral_const_mul,he,h.moment hp hd l.isLt,h.moment hp hd l.isLt.le,Nat.cast_succ,
    inv_pow,Real.sq_sqrt hd.1.le]
  · rw [show ((l.val:ℝ)+1)*δ+l.val*δ-2*(l.val*δ) = δ by ring,inv_mul_cancel₀ hd.1.ne']
  · exact ha.integrable_sq.add hb.integrable_sq
  exact (hb.integrable_mul ha).const_mul 2

end RegularCapacity.Sampling
end

/-!
# Orthonormality, exact diagonal covariances and a signed terminal state
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}
variable {c : Vec k} {X : ℕ → Input k → ℝ} {V : Fin k → Input k → ℝ}

theorem Chain.gram (h : Chain P δ c X) (hp : Full P) (hd : Uniform δ k) :
    System k (column δ X) := by
  refine ⟨fun l => (h.before_column l).1,h.column_square,fun l r => ?_⟩
  rcases lt_trichotomy l r with hl|rfl|hr
  · rw [ite_eq_right hl.ne]
    exact h.orthogonal r ((h.before_column l).mono hl) (h.column_square l)
  · rw [ite_eq_left rfl]
    exact h.length hp hd l
  rw [ite_eq_right hr.ne']
  simp_rw [mul_comm (column δ X l _)]
  exact h.orthogonal l ((h.before_column r).mono hr) (h.column_square r)

theorem shock_square (l : Fin k) : MemLp (shock l) 2 (iid k) :=
  Smoothing.square.comp_measurePreserving (shock_law l)

theorem Chain.cross (h : Chain P δ c X) (l r : Fin k) :
    (∫ s, shock l s * column δ X r s ∂iid k) =
      if l = r then c r/√δ else 0 := by
  rcases lt_trichotomy l r with hl|rfl|hr
  · rw [ite_eq_right hl.ne]
    exact h.orthogonal r ((shock_before l).mono hl) (shock_square l)
  · have ht := (h.before l.val l.isLt.le).shock_null (l := l)
    simp_rw [mul_comm (X l.val _)] at ht
    rw [ite_eq_left rfl,h.against l (shock_square l),h.score l,ht,sub_zero,
      div_eq_mul_inv,mul_comm]
  rw [ite_eq_right hr.ne']
  simp_rw [mul_comm (shock l _)]
  exact ((h.before_column r).mono hr).shock_null

def endpoint (δ : ℝ) (V : Fin k → Input k → ℝ) (s : Input k) : ℝ := ∑ l, √δ * V l s

theorem Chain.endpoint (h : Chain P δ c X) (hd : Uniform δ k) (s : Input k) :
    Sampling.endpoint δ (column δ X) s = X k s := by
  simp only [Sampling.endpoint,column,← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hd.1).ne',
    one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => X (i+1) s-X i s) k,
    Finset.sum_range_sub (fun i => X i s),h.start,sub_zero]

structure Cols (δ : ℝ) (c : Vec k) (V : Fin k → Input k → ℝ) : Prop extends
    System k V where
  reads : ∀ i, Before (i.val+1) (V i)
  sign : ∀ᵐ s ∂iid k, endpoint δ V s = 1 ∨ endpoint δ V s = -1
  cross : ∀ i j, (∫ s, shock i s * V j s ∂iid k) = if i = j then c j/√δ else 0

theorem columns (hp : Full P) (hd : Uniform δ k)
    (hc : ∀ l : Fin k, c l ∈ Icc 0 (√(cell P δ l.val))) :
    ∃ V, Cols δ c V := by
  obtain ⟨X,h⟩ := chain hp hd hc
  refine ⟨column δ X,h.gram hp hd,h.before_column,?_,h.cross⟩
  simp only [h.endpoint hd]
  exact h.sign hp hd

end RegularCapacity.Sampling
end

/-!
# Adapted row and column controls at every strictly subcritical load
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}
variable {k i j : ℕ} {δ : ℝ} {P : Path} {f g : Input k → ℝ} {F : Update}
variable {c : Vec k} {X : ℕ → Input k → ℝ} {V : Fin k → Input k → ℝ}

theorem Reads.freeze (hf : Reads i f) (e : Vec k) :
    Before i (fun s : Input k => f (s.1,e)) := by
  refine ⟨hf.1.comp (measurable_fst.prodMk measurable_const),?_⟩
  funext s
  exact hf.2 _ _ rfl (fun j hj => ite_eq_left hj)

theorem Reads.null {l : Fin k} (hf : Reads i f) (hl : i ≤ l.val)
    (hs : MemLp f 2 (iid k)) : (∫ s, f s * shock l s ∂iid k) = 0 := by
  have hi : Integrable (fun s => f s * shock l s) ((gauss k).prod (gauss k)) :=
    hs.integrable_mul (shock_square l)
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  refine Eventually.of_forall fun e => ?_
  have he := ((hf.freeze e).mono hl).shock_null (l := l)
  have hm : Measurable (fun x : Vec k => f (x,e) * x l) :=
    (hf.1.comp measurable_prodMk_right).mul (measurable_pi_apply l)
  exact (Polarization.pull (measurePreserving_fst (μ := gauss k) (ν := gauss k))
    hm.aestronglyMeasurable).symm.trans he

theorem Rows.cross {a b : ℝ} {U : Fin k → Input k → ℝ} (h : Rows a b δ c U)
    {l r : Fin k} (hl : l ≤ r) :
    (∫ s, U l s * shock r s ∂iid k) = 0 :=
  (h.reads l).null hl (h.square l)

theorem controls {a : ℝ} (ha : 0 ≤ a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ {δ : ℝ} {k : ℕ}, Uniform δ k →
      ∃ (c : Vec k) (U V : Fin k → Input k → ℝ),
        Rows a b δ c U ∧ Cols δ c V := by
  obtain ⟨P,D,b,hp,hb,hw,hf⟩ := shift h
  refine ⟨b,hb,?_⟩
  intro δ k hd
  obtain ⟨c,U,hu,hc⟩ := row_system hd ha hw hf
  obtain ⟨V,hv⟩ := columns hp hd hc
  exact ⟨c,U,V,hu,hv⟩

end RegularCapacity.Sampling
end
