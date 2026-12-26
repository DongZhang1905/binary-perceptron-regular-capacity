import RegularCapacity.Sampling.History

/-!
# Independent standard Gaussian coordinates for innovations and auxiliary noise
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}
open Smoothing (normal)
variable {n m : ℕ}

theorem step_meas (δ : ℝ) (i : ℕ) : Measurable (step δ i) :=
  (Bridge.meas_delta _ _ _).div_const _

theorem step_law (hd : 0 < δ) (i : ℕ) : MeasurePreserving (step δ i) law normal := by
  have he := tick_mono hd.le (Nat.le_succ i)
  have ht := Smoothing.increment_law observations he
  have hs : (√δ)^2 = ((tick δ (i+1)-tick δ i:NNReal) : ℝ) := by
    rw [NNReal.coe_sub he,tick_step hd.le,Real.sq_sqrt hd.le]
  have hu := Smoothing.scale hs
  have hm : Measurable (fun x : ℝ => x/√δ) := measurable_id.div_const _
  refine ⟨step_meas δ i,?_⟩
  change law.map ((fun x : ℝ => x/√δ) ∘ Bridge.delta observations (tick δ i)
    (tick δ (i+1))) = _
  rw [← Measure.map_map hm (Bridge.meas_delta _ _ _),ht,Smoothing.noise,← hu.map_eq,
    Measure.map_map hm hu.measurable]
  have h : ((fun x : ℝ => x/√δ) ∘ (fun x : ℝ => √δ*x)) = id := by
    ext x; exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hd).ne'
  rw [h,Measure.map_id]

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev gauss (n : ℕ) := Measure.pi fun _ : Fin n => normal

def block (δ : ℝ) (m n : ℕ) (ω : Paths) (i : Fin n) := step δ (m+i.val) ω

theorem block_indep (hd : 0 ≤ δ) (m n : ℕ) :
    iIndepFun (fun i : Fin n => step δ (m+i.val)) law := by
  let t (i : Fin (n+1)) := tick δ (m+i.val)
  have ht : Monotone t := fun _ _ h => tick_mono hd (Nat.add_le_add_left h m)
  have hi := (motion observations).hasIndepIncrements n t ht
  exact hi.comp (fun _ x => x/√δ) (fun _ => measurable_id.div_const _)

theorem block_law (hd : 0 < δ) (m n : ℕ) :
    MeasurePreserving (block δ m n) law (gauss n) := by
  refine ⟨Measurable.of_eval fun _ => step_meas _ _,?_⟩
  have he := (block_indep hd.le m n).map_fun_eq_pi_map
    (fun _ => (step_meas _ _).aemeasurable)
  simp only [(step_law hd _).map_eq] at he
  exact he

theorem block_future (hd : 0 ≤ δ) (m n : ℕ) :
    Measurable[Bridge.sees (future observations (tick δ m))] (block δ m n) := by
  refine @Measurable.of_eval Paths (Fin n) _ (Bridge.sees (future observations (tick δ m))) _ (block δ m n) fun i => ?_
  exact (Bridge.after_after observations (tick_mono hd (Nat.le_add_right m i.val))
    (tick_mono hd (Nat.le_succ _))).div_const _

theorem block_known (hd : 0 ≤ δ) (k : ℕ) :
    Measurable[full δ k] (block δ 0 k) := by
  refine @Measurable.of_eval Paths (Fin k) _ (full δ k) _ (block δ 0 k) fun i => ?_
  simp only [block,zero_add]
  exact (sees_step i.isLt δ).mono (discrete_le hd _) le_rfl

def inputs (δ : ℝ) (k : ℕ) (ω : Paths) := (block δ 0 k ω,block δ k k ω)

theorem inputs_law (hd : 0 < δ) (k : ℕ) :
    MeasurePreserving (inputs δ k) law ((gauss k).prod (gauss k)) := by
  have hu := block_law hd 0 k
  have hv := block_law hd k k
  have hi : IndepFun (block δ 0 k) (block δ k k) law :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (future_indep observations (tick δ k)).symm (block_known hd.le k).comap_le)
        (block_future hd.le k k).comap_le
  refine ⟨hu.measurable.prodMk hv.measurable,?_⟩
  simpa only [hu.map_eq,hv.map_eq] using!
    hi.map_prod_eq_prod_map_map hu.measurable.aemeasurable hv.measurable.aemeasurable

end RegularCapacity.Sampling
end

/-!
# Auxiliary coordinates are orthonormal and orthogonal to the full innovation grid
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}
open Smoothing (normal)
variable {n m : ℕ}

def noise (hd : 0 < δ) (i : ℕ) : Action.L2 :=
  (Smoothing.square.comp_measurePreserving (step_law hd i)).toLp _

theorem noise_ae (hd : 0 < δ) (i : ℕ) : ⇑(noise hd i) =ᵐ[law] step δ i :=
  MemLp.coeFn_toLp _

theorem noise_mem (hd : 0 < δ) (hi : i < k) : noise hd i ∈ seen δ k :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,(sees_step hi δ).stronglyMeasurable,noise_ae hd i⟩

theorem noise_norm (hd : 0 < δ) (i : ℕ) : ‖noise hd i‖^2 = 1 := by
  rw [Projection.norm_sq,← Smoothing.second,← Polarization.pull (g := fun y : ℝ => y^2) (step_law hd i)
    (measurable_id.pow_const (2:ℕ)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [noise_ae hd i] with ω he
  rw [he]

theorem noise_orthogonal (hd : 0 < δ) (hi : k ≤ i) : noise hd i ∈ (seen δ k)ᗮ := by
  apply Submodule.mem_orthogonal _ _ |>.mpr
  intro Y hY
  have hy := mem_lpMeas_iff_aestronglyMeasurable.mp (seen_past hd.le i (seen_mono δ hi hY))
  obtain ⟨f,hf,hf'⟩ := hy
  have hm := hf.measurable.mono (full_le δ i) le_rfl
  have he : IndepFun f (step δ i) law :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (future_indep observations (tick δ i)).symm hf.measurable.comap_le)
      (((Bridge.after_after observations (le_refl (tick δ i))
        (tick_mono hd.le (Nat.le_succ i))).div_const (√δ)).comap_le)
  have hmean : (∫ ω, step δ i ω ∂law) = 0 :=
    (Polarization.pull (step_law hd i) measurable_id.aestronglyMeasurable).trans Smoothing.zero
  rw [MeasureTheory.L2.inner_def,← show (∫ ω, (f*step δ i) ω ∂law) = 0 by
    rw [he.integral_mul_eq_mul_integral hm.aestronglyMeasurable
      (step_meas δ i).aestronglyMeasurable,hmean,mul_zero]]
  apply integral_congr_ae
  filter_upwards [hf',noise_ae hd i] with ω h e
  rw [Real.inner_apply,h,e,Pi.mul_apply,mul_comm]

theorem noise_inner (hd : 0 < δ) (i j : ℕ) :
    ⟪noise hd i,noise hd j⟫_ℝ = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.ne]
    exact ((seen δ j).mem_orthogonal _).mp (noise_orthogonal hd le_rfl) _ (noise_mem hd h)
  · rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,noise_norm]
  rw [ite_eq_right h.ne',real_inner_comm]
  exact ((seen δ i).mem_orthogonal _).mp (noise_orthogonal hd le_rfl) _ (noise_mem hd h)

def extra (hd : 0 < δ) (k i : ℕ) := noise hd (k+i)

theorem extras (hd : 0 < δ) (k : ℕ) :
    Orthonormal ℝ (fun i : Fin k => extra hd k i.val) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simp only [extra,noise_inner,add_right_inj,Fin.ext_iff]

end RegularCapacity.Sampling
end

/-!
# Measurable functions of earlier innovations and auxiliary inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}
open Smoothing (normal)
variable {n m : ℕ}

abbrev Input (k : ℕ) := Vec k × Vec k
abbrev iid (k : ℕ) := (gauss k).prod (gauss k)

def truncate (k i : ℕ) (s : Input k) : Input k :=
  (fun j => if j.val < i then s.1 j else 0,s.2)

def Reads (i : ℕ) (f : Input k → ℝ) :=
  Measurable f ∧ ∀ s t : Input k, s.2 = t.2 →
    (∀ j : Fin k, j.val < i → s.1 j = t.1 j) → f s = f t

theorem truncate_meas (k i : ℕ) : Measurable (truncate k i) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_snd
  by_cases hj : j.val < i <;> simp only [hj,ite_true,ite_false]
  · exact (measurable_pi_apply j).comp measurable_fst
  exact measurable_const

theorem truncate_eq {s t : Input k} (h : s.2 = t.2)
    (he : ∀ j : Fin k, j.val < i → s.1 j = t.1 j) :
    truncate k i s = truncate k i t := by
  refine Prod.ext (funext fun j => ?_) h
  by_cases hj : j.val < i
  · exact (ite_eq_left hj).trans ((he j hj).trans (ite_eq_left hj).symm)
  exact (ite_eq_right hj).trans (ite_eq_right hj).symm

def read (δ : ℝ) (k i : ℕ) := truncate k i ∘ inputs δ k

def accessible (δ : ℝ) (k i : ℕ) : Submodule ℝ Action.L2 :=
  lpMeas ℝ ℝ (Bridge.sees (read δ k i)) 2 law

theorem discrete_access (hi : i ≤ k) (hj : j ≤ i) :
    seen δ j ≤ accessible δ k i := by
  intro X hx
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mono (Measurable.comap_le ?_))
  apply read_samples
  intro l hl
  have he := hl.trans_le hj
  let m : Fin k := ⟨l,he.trans_le hi⟩
  have heq : step δ l = (fun v : Vec k => v m) ∘ Prod.fst ∘ read δ k i := by
    ext ω
    simp [read,inputs,truncate,m,block,he]
  rw [heq]
  exact (measurable_pi_apply _).comp (Bridge.sees_meas _).fst

theorem extra_access (hd : 0 < δ) (hj : j < k) :
    extra hd k j ∈ accessible δ k i := by
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,?_,noise_ae hd (k+j)⟩
  exact ((measurable_pi_apply (⟨j,hj⟩ : Fin k)).comp (Bridge.sees_meas (read δ k i)).snd).stronglyMeasurable

theorem realize (hx : X ∈ accessible δ k i) :
    ∃ f : Input k → ℝ, Reads i f ∧ ⇑X =ᵐ[law] f ∘ inputs δ k := by
  obtain ⟨g,hg,he⟩ := Bridge.factor (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
  exact ⟨g ∘ truncate k i,⟨hg.comp (truncate_meas _ _),
    fun _ _ ht hh => congrArg g (truncate_eq ht hh)⟩,he⟩

end RegularCapacity.Sampling
end
