import RegularCapacity.Hybrids.Exchange

/-!
# Entry laws of a subgaussian design and their product
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Variation Replacement
open SmallBall (Design)
open scoped Real
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p q k : ℕ} {σ τ : NNReal} {K B R M δ γ ε C : ℝ}
  {A : Ω → Mat p q} {G : Ω' → Mat p q}
  {α : Slot p q → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]

omit [IsProbabilityMeasure μ] in
theorem relax {X : Ω → ℝ} (h : HasSubgaussianMGF X σ μ) (ht : σ ≤ τ) :
    HasSubgaussianMGF X τ μ := by
  refine ⟨h.integrable_exp_mul,fun t => (h.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hn : (σ:ℝ) ≤ τ := ht
  gcongr

def vec (A : Mat p q) (i : Slot p q) := A i.1 i.2

def rect (x : Slot p q → ℝ) : Mat p q := Matrix.of fun i j => x (i,j)

theorem rect_cont (p q : ℕ) : Continuous (rect (p := p) (q := q)) :=
  continuous_matrix fun i j => continuous_apply (i,j)

theorem vec_cont (p q : ℕ) : Continuous (vec (p := p) (q := q)) :=
  continuous_pi fun i => continuous_id.matrix_elem i.1 i.2

def marginal (μ : Measure Ω) (A : Ω → Mat p q) (i : Slot p q) :=
  μ.map (fun ω => vec (A ω) i)

omit [IsProbabilityMeasure μ] in
theorem entry (ha : Design μ A σ) (i : Slot p q) :
    MeasurePreserving (fun ω => vec (A ω) i) μ (marginal μ A i) :=
  ⟨(continuous_id.matrix_elem i.1 i.2).measurable.comp ha.entries.meas,rfl⟩

theorem prob (ha : Design μ A σ) (i : Slot p q) :
    IsProbabilityMeasure (marginal μ A i) := by
  constructor
  rw [← (entry ha i).map_eq,Measure.map_apply (entry ha i).measurable MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem distribution (ha : Design μ A σ) :
    MeasurePreserving (vec ∘ A) μ (Measure.pi (marginal μ A)) := by
  exact ⟨(vec_cont _ _).measurable.comp ha.entries.meas,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (entry ha i).measurable.aemeasurable)).mp
      ha.entries.indep⟩

omit [IsProbabilityMeasure μ] in
theorem laws (ha : Design μ A σ) (ht : σ ≤ τ) (i : Slot p q) : Law τ (marginal μ A i) := by
  have hi := entry ha i
  have hs := relax (ha.mgf i.1 i.2) ht
  refine ⟨⟨fun t => ?_,fun t => ?_⟩,?_,?_⟩
  · exact (hi.integrable_comp (g := fun x => Real.exp (t*x)) (by fun_prop)).mp
      (hs.integrable_exp_mul t)
  · exact (Polarization.pull hi (g := fun x => Real.exp (t*x)) (by fun_prop)).symm.trans_le
      (hs.mgf_le t)
  · exact (Polarization.pull hi (g := id) (by fun_prop)).symm.trans (ha.mean i.1 i.2)
  · exact (Polarization.pull hi (g := fun x => x^2) (by fun_prop)).symm.trans (ha.unit i.1 i.2)

theorem product (h : ∀ i, Law σ (α i)) : Design (Measure.pi α) rect σ := by
  refine ⟨⟨(rect_cont p q).measurable,iIndepFun_pi (μ := α)
    (X := fun _ => id) (fun _ => aemeasurable_id)⟩,?_,?_,?_⟩
  · intro i j
    have he := measurePreserving_eval α (i,j)
    exact HasSubgaussianMGF.of_map (Y := Function.eval (i,j)) (X := id) he.measurable.aemeasurable
      (by rw [he.map_eq]; exact (h _).mgf)
  · intro i j
    exact (Polarization.pull (measurePreserving_eval α (i,j))
      (g := id) (by fun_prop)).trans (h _).mean
  intro i j
  exact (Polarization.pull (measurePreserving_eval α (i,j))
    (g := fun x => x^2) (by fun_prop)).trans (h _).unit

end RegularCapacity.Hybrids
end

/-!
# Comparison for rectangular arrays of arbitrary independent entries
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Variation Replacement
open SmallBall (Design)
open scoped Real
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p q k : ℕ} {σ τ : NNReal} {K B R M δ γ ε C : ℝ}
  {A : Ω → Mat p q} {G : Ω' → Mat p q}
  {α : Slot p q → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]

theorem scaled_update (x : Slot p q → ℝ) (i : Slot p q) (R t : ℝ) :
    SmallBall.scale (rect (Function.update x i (x i+(2*R)*t))) =
      change (SmallBall.scale (rect x)) (2*R/√(q:ℝ)) i t := by
  ext j l
  simp only [SmallBall.scale,rect,change,Matrix.add_apply,
    Matrix.single_apply,Function.update_apply]
  rcases i with ⟨a,b⟩
  simp only [Prod.mk.injEq]
  by_cases h : j = a ∧ l = b
  · rcases h with ⟨rfl,rfl⟩
    simp
    ring
  simp [h,show ¬(a = j ∧ b = l) from fun hx => h ⟨hx.1.symm,hx.2.symm⟩]

def Admits (F : Mat p q → ℝ) (K R D : ℝ) :=
  ∀ A : Mat p q, Bound A K →
    Quadratic D (F A) (fun i t => F (change A (2*R/√(q:ℝ)) i t))

theorem compare_matrix {F : Mat p q → ℝ} {D : ℝ}
    (hA : Design μ A σ) (hG : Design ν G τ) {ρ : NNReal}
    (hσ : σ ≤ ρ) (hτ : τ ≤ ρ) (hρ : 0 < ρ)
    (hq : 0 < q) (hb : 1 ≤ B) (hp : (p:ℝ) ≤ B*q) (hR : 1 ≤ R) (hd : 0 ≤ D)
    (hf : Continuous F) (hF : ∀ A, |F A| ≤ 1)
    (ha : Admits F (SmallBall.bound B ρ) R D) :
    |(∫ ω, F (SmallBall.scale (A ω)) ∂μ) - ∫ ω, F (SmallBall.scale (G ω)) ∂ν| ≤
      charge ρ R D (Gaussian.tail 1 q) ((p:ℝ)*q) := by
  let α := marginal μ A
  let β := marginal ν G
  let _ : ∀ i, IsProbabilityMeasure (α i) := prob hA
  let _ : ∀ i, IsProbabilityMeasure (β i) := prob hG
  let H := fun x : Slot p q → ℝ => F (SmallBall.scale (rect x))
  have hh : Continuous H := hf.comp ((rect_cont _ _).const_smul (√(q:ℝ))⁻¹)
  have hα := laws hA hσ
  have hβ := laws hG hτ
  let P := fun x : Slot p q → ℝ => Bound (SmallBall.scale (rect x)) (SmallBall.bound B ρ)
  have hi (S) : risk (Measure.pi (mixed α β S)) P ≤ Gaussian.tail 1 q :=
    (product (mixed_laws hα hβ S)).operator hρ hb hq hp
  have hj (x) (hx : P x) : Quadratic D (H x) (along H x R) := by
    have he : along H x R = fun i t =>
        F (change (SmallBall.scale (rect x)) (2*R/√(q:ℝ)) i t) :=
      funext fun i => funext fun t => congrArg F (scaled_update x i R t)
    rw [he]
    exact ha _ hx
  have hz := bound hα hβ hh (fun _ => hF _) hR hd P hi hj
  rw [← Polarization.pull (distribution hA) hh.aestronglyMeasurable,
    ← Polarization.pull (distribution hG) hh.aestronglyMeasurable] at hz
  simpa only [Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using! hz

end RegularCapacity.Hybrids
end

/-!
# A dimension-only replacement bound tending to zero
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Variation Replacement
open SmallBall (Design)
open scoped Real
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p q k : ℕ} {σ τ : NNReal} {K B R M δ γ ε C : ℝ}
  {A : Ω → Mat p q} {G : Ω' → Mat p q}
  {α : Slot p q → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]

def radius (q : ℝ) := q^((8:ℝ)⁻¹)

theorem radius_pow {q : ℝ} (hq : 0 ≤ q) : (radius q)^8 = q := by
  simpa only [radius,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hq (by decide : 8 ≠ 0)

theorem radius_top : Tendsto radius atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < (8:ℝ)⁻¹)

def fee (σ : NNReal) (B C q : ℝ) :=
  charge σ (radius q) (8*C/radius q) (2*Real.exp (-(radius q))) (B*(radius q)^16)

theorem fee_limit (σ : NNReal) (B C : ℝ) : Tendsto (fee σ B C) atTop (𝓝 0) := by
  let U := 12*(2*Real.exp (2*(σ:ℝ)))
  have h₁ := radius_top.const_div_atTop (48*C)
  have h₂ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).comp radius_top).const_mul
    (2*B*U+4*B)
  have h₃ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 32).comp radius_top).const_mul
    (2*B^2*U)
  have ht := (h₁.add h₂).add h₃
  simp only [mul_zero,add_zero] at ht
  refine ht.congr fun q => ?_
  simp only [Function.comp_apply,fee,charge,cost,U]
  ring

theorem step_small {t : ℝ} (ht : 2 ≤ radius t) (hp : 0 < t) : 2*radius t/√t ≤ 1 := by
  rw [div_le_one (by positivity),Real.le_sqrt (by linarith) hp.le]
  have h₀ : 1 ≤ radius t := by linarith
  have hh := pow_le_pow_right₀ h₀ (show 4 ≤ 8 by decide)
  rw [radius_pow hp.le] at hh
  apply le_trans _ hh
  rw [mul_pow,show (4:ℕ) = 2+2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 2) (sq_nonneg _)

theorem cancellation {t : ℝ} (ht : 0 < t) (C : ℝ) :
    (2*radius t/√t)^3 * (C*t) = 8*C/radius t := by
  have hn : 0 < radius t := Real.rpow_pos_of_pos ht _
  have h : √t = (radius t)^4 := by
    rw [← Real.sqrt_sq (show 0 ≤ (radius t)^4 by positivity),← pow_mul,
      show (4:ℕ)*2 = 8 from rfl,radius_pow ht.le]
  rw [h]
  conv_lhs => rhs; rhs; rw [← radius_pow ht.le]
  field_simp
  ring

theorem charge_le (σ : NNReal) (hp : (p:ℝ) ≤ B*q) (hq : 0 < (q:ℝ))
    (hr : 1 ≤ radius q) (C : ℝ) :
    charge σ (radius q) ((2*radius q/√q)^3 * (C*q)) (Gaussian.tail 1 q) ((p:ℝ)*q) ≤
      fee σ B C q := by
  have hn := cost_nonneg σ (radius q)
  have hm : (p:ℝ)*q ≤ B*(radius q)^16 := by
    refine (mul_le_mul_of_nonneg_right hp hq.le).trans_eq ?_
    rw [show (16:ℕ)=8+8 from rfl,pow_add,radius_pow hq.le,mul_assoc]
  have ht : Gaussian.tail 1 q ≤ 2*Real.exp (-(radius q)) := by
    have hh := le_self_pow₀ hr (by decide : 8 ≠ 0)
    rw [radius_pow hq.le] at hh
    unfold Gaussian.tail
    rw [one_mul]
    gcongr
  rw [cancellation hq,fee,charge,charge]
  have h0 : 0 ≤ B*(radius q)^16 := (by positivity : 0 ≤ (p:ℝ)*q).trans hm
  have h1 : 0 ≤ Gaussian.tail 1 q := by unfold Gaussian.tail; positivity
  gcongr

end RegularCapacity.Hybrids
end
