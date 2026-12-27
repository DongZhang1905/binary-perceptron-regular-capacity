import RegularCapacity.FlowLP.Cell

/-!
# Simultaneous realization on the Gaussian tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {D : ℝ → κ} {p q v : ι → ℝ} {w : Table ι κ} {e : ℝ} {F : ι × (ℝ × ℝ) → ι}
variable {n i j : ℕ} {l : Fin n} {X : Input n → ι}
variable {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ} {S : ℕ → Input n → ι}
  {x₀ : ι} {r : ℕ}

structure Feasible (D : ℝ → κ) (v : ι → ℝ) (x₀ : ι) (e : ℝ) (r : ℕ)
    (P : ℕ → ι → ℝ) (W : Fin n → Table ι κ) : Prop where
  start : ∀ x, P 0 x = if x₀ = x then 1 else 0
  cell : ∀ i, Cell D (P i.val) (P (i.val+1)) (W i)
  drift : ∀ i, r ≤ i.val → Drift v (P i.val) (W i) e

def run (F : Fin n → ι × (ℝ × ℝ) → ι) (x₀ : ι) : ℕ → Input n → ι
  | 0 => fun _ => x₀
  | i+1 => if hi : i < n then step (F ⟨i,hi⟩) ⟨i,hi⟩ (run F x₀ i) else run F x₀ i

omit [DecidableEq ι] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem run_next (F : Fin n → ι × (ℝ × ℝ) → ι) (x₀ : ι) (l : Fin n) :
    run F x₀ (l.val+1) = step (F l) l (run F x₀ l.val) := by
  rw [run,dite_eq_left l.isLt]

abbrev past (n i : ℕ) := Bridge.sees (tape n i)

structure Realizes (D : ℝ → κ) (v : ι → ℝ) (x₀ : ι) (e : ℝ) (r : ℕ)
    (P : ℕ → ι → ℝ) (W : Fin n → Table ι κ) (S : ℕ → Input n → ι) : Prop where
  start : S 0 = fun _ => x₀
  before : ∀ i ≤ n, knows i (S i)
  law : ∀ i ≤ n, mass (iid n) (S i) = P i
  cell : ∀ l : Fin n, joint (iid n) (S l.val) (D ∘ shock l) (S (l.val+1)) = W l
  drift : ∀ i < n, r ≤ i → ∀ᵐ s ∂iid n,
    |(iid n)[v ∘ S (i+1) | past n i] s - v (S i s)| ≤ e

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem initial (x₀ : ι) (n : ℕ) (x : ι) :
    mass (iid n) (fun _ => x₀) x = if x₀ = x then 1 else 0 := by
  by_cases h : x₀ = x <;> simp [mass,h]

omit [DecidableEq ι] in
theorem propagate (hd : Measurable D) (h : Cell D p q w)
    (hf : KernelLaw D p w F) (hx : knows l.val X) (hp : mass (iid n) X = p) :
    knows (l.val+1) (step F l X) ∧ mass (iid n) (step F l X) = q := by
  classical
  have hy := hx.update hf.meas
  refine ⟨hy,funext fun y => ?_⟩
  have hu := right (μ := iid n) hx.1 (hd.comp (shock_law l).measurable) hy.1 y
  rw [hf.realized hd hx hp] at hu
  exact hu.symm.trans (h.target y)

theorem play (h : Feasible D v x₀ e r P W) (hd : Measurable D)
    (F : Fin n → ι × (ℝ × ℝ) → ι) (hf : ∀ l : Fin n, KernelLaw D (P l.val) (W l) (F l))
    (hz : S 0 = fun _ => x₀)
    (hs : ∀ l : Fin n, S (l.val+1) = step (F l) l (S l.val)) :
    Realizes D v x₀ e r P W S := by
  have he (i : ℕ) (hi : i ≤ n) : knows i (S i) ∧ mass (iid n) (S i) = P i := by
    induction i with
    | zero =>
      rw [hz]
      exact ⟨⟨measurable_const,rfl⟩,funext fun x => (initial x₀ n x).trans (h.start x).symm⟩
    | succ i ih =>
      let l : Fin n := ⟨i,hi⟩
      obtain ⟨ha,hb⟩ := ih (Nat.le_of_succ_le hi)
      rw [show S (i+1) = step (F l) l (S i) from hs l]
      exact propagate (l := l) hd (h.cell l) (hf l) ha hb
  refine ⟨hz,fun i hi => (he i hi).1,fun i hi => (he i hi).2,?_,?_⟩
  · intro l
    rw [hs]
    exact (hf l).realized (l := l) hd (he l.val l.isLt.le).1 (he l.val l.isLt.le).2
  intro i hi hr
  let l : Fin n := ⟨i,hi⟩
  rw [show S (i+1) = step (F l) l (S i) from hs l]
  exact (hf l).past (l := l) hd (he i hi.le).1 (he i hi.le).2 (h.drift l hr)

omit [MeasurableSingletonClass ι] in
theorem Feasible.simulate [StandardBorelSpace ι] (h : Feasible D v x₀ e r P W)
    (hd : Measurable D) : ∃ S, Realizes D v x₀ e r P W S := by
  let : Nonempty ι := ⟨x₀⟩
  choose F hF using fun l => (h.cell l).kernel hd
  exact ⟨run F x₀,play h hd F hF (by rw [run]) (run_next F x₀)⟩

end RegularCapacity.FlowLP
end

/-!
# Correcting the simulated process by its terminal conditional expectation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory Sampling
open Smoothing (normal)
open scoped Real
variable {Ω : Type} [a : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω} {f g : Ω → ℝ} {K : ℝ} {n i j : ℕ}

theorem contract (hm : m ≤ a) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ ω ∂μ, |f ω - g ω| ≤ K) :
    ∀ᵐ ω ∂μ, |μ[f | m] ω - μ[g | m] ω| ≤ K := by
  have h₁ : (fun _ => -K) ≤ᵐ[μ] f - g := h.mono fun _ hω => (abs_le.mp hω).1
  have h₂ : f - g ≤ᵐ[μ] (fun _ => K) := h.mono fun _ hω => (abs_le.mp hω).2
  have hl := condExp_mono (m := m) (integrable_const _) (hf.sub hg) h₁
  have hu := condExp_mono (m := m) (hf.sub hg) (integrable_const _) h₂
  rw [condExp_const hm] at hl hu
  filter_upwards [hl,hu,condExp_sub hf hg m] with ω hlo hup he
  rw [he] at hlo hup
  exact abs_le.mpr ⟨hlo,hup⟩

theorem past_le (n i : ℕ) : past n i ≤ (inferInstance : MeasurableSpace (Input n)) := (tape_meas n i).comap_le

theorem past_mono (n : ℕ) (hi : i ≤ j) : past n i ≤ past n j := by
  have ht : knows i (tape n i) := by
    refine ⟨tape_meas n i,?_⟩
    ext s l <;> by_cases h : l.val < i <;> simp [tape,h]
  have he := (ht.mono hi).2
  exact (show Measurable[past n j] (tape n i) from
    he ▸ (ht.1.comp (Bridge.sees_meas (tape n j)))).comap_le

def forecast (T : Input n → ℝ) (i : ℕ) := (iid n)[T | past n i]

theorem forecast_tower {T : Input n → ℝ} (hi : i ≤ j) :
    forecast (forecast T j) i =ᵐ[iid n] forecast T i :=
  condExp_condExp_of_le (past_mono n hi) (past_le n j)

theorem total_error {e : ℝ} {r : ℕ} {Z : ℕ → Input n → ℝ}
    (hz : ∀ i ≤ n, Integrable (Z i) (iid n))
    (ht : Before n (Z n))
    (hd : ∀ i < n, r ≤ i → ∀ᵐ s ∂iid n, |forecast (Z (i+1)) i s - Z i s| ≤ e)
    (hi : i ≤ n) (hr : r ≤ i) :
    ∀ᵐ s ∂iid n, |forecast (Z n) i s - Z i s| ≤ (n - (i : ℝ))*e := by
  revert hr
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _
    have he : forecast (Z n) n = Z n :=
      condExp_of_stronglyMeasurable (past_le n n) ht.known.stronglyMeasurable (hz n le_rfl)
    simp [he]
  | of_succ i hi ih =>
    intro hr
    have hh := contract (past_le n i) integrable_condExp (hz (i+1) hi) (ih (by omega))
    filter_upwards [hh,hd i hi hr,forecast_tower (T := Z n) (Nat.le_succ i)] with s hs hd' he
    change |forecast (forecast (Z n) (i+1)) i s - forecast (Z (i+1)) i s| ≤ _ at hs
    rw [he,Nat.cast_add,Nat.cast_one] at hs
    exact (abs_sub_le _ (forecast (Z (i+1)) i s) _).trans
      ((add_le_add hs hd').trans_eq (by ring))

end RegularCapacity.FlowLP
end
