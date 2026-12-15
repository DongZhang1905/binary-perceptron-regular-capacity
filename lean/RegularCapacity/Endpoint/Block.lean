import RegularCapacity.Endpoint.Integrals

/-!
# Moving row weights and the clock product

Each block is tested with a lower bound for the row weights and
an upper bound for the column weights. The final integrals use the
actual weights along the paths, with no oscillation estimate against
a bracket measure.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix MeasureTheory

variable {ι κ S : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
variable {V : S → Matrix κ (ι × κ) ℝ}
variable {d : ι → ℝ} {e : S → ι → ℝ} {n p δ D K B α β t : ℝ}
variable {A : Matrix ι κ ℝ} {x : κ → ℝ} {Y : S → Matrix ι κ ℝ} {X : S → κ → ℝ}

def unfreezeError (δ D K B α β m T P : ℝ) : ℝ :=
  2*D*((δ*K+α/δ)*T + m*(δ*B+β/δ)*P)

theorem integrated_change (hv : SquareIntegrable μ V) (hn : 0 < n)
    (hp : 0 < p) (hδ : 0 < δ) (hD : 0 ≤ D)
    (hd : ∀ i, d i ∈ Set.Icc 0 D) (he : ∀ᵐ s ∂μ, ∀ i, d i ≤ e s i)
    (ha : Bound A K) (hx : energy x/n ≤ B)
    (ha' : ∀ᵐ s ∂μ, Bound (A-Y s) α) (hx' : ∀ᵐ s ∂μ, energy (x-X s)/n ≤ β)
    (hi : Integrable (fun s => weightedRows n (e s) (Y s) (V s) (X s)) μ) :
    let R := integratedRow μ n V ((√p)⁻¹ • A) ((√p)⁻¹ • x)
    let E := unfreezeError δ D K B α β (Fintype.card ι/n)
      ((integratedGram μ V).trace/n) (μ.real Set.univ)
    avg n (fun i => d i*(p*R i)) -
      (∫ s, weightedRows n (e s) (Y s) (V s) (X s) ∂μ) ≤ E := by
  intro R E
  have hr := row_budget hv hp n d A x
  have h := total_energy hv n
  let c := (Fintype.card ι : ℝ)/n*(δ*B+β/δ)
  let f := fun s => 2*D*((δ*K+α/δ)*(frobSq (V s)/n) + c)
  have hf : Integrable f μ :=
    ((h.1.const_mul _).add (integrable_const _)).const_mul _
  have heq : E = ∫ s, f s ∂μ := by
    unfold E unfreezeError f
    rw [integral_const_mul,integral_add (h.1.const_mul _) (integrable_const _),
      integral_const_mul,h.2,integral_const,smul_eq_mul,mul_comm _ c]
  unfold R
  rw [← hr.2,← integral_sub hr.1 hi,heq]
  apply integral_mono_ae (hr.1.sub hi) hf
  filter_upwards [he,ha',hx'] with s hs hs' hs''
  exact unfreeze hn hδ hD hd hs ha hx hs' hs'' (V s)

omit [DecidableEq ι] [DecidableEq κ] in
theorem weighted_clock {P T γ : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hP : 0 ≤ P) (hT : 0 ≤ T) (hγ : 0 ≤ γ) (ht : t-energy x/n ≤ γ)
    (hd : ∀ i, 0 ≤ d i) :
    avg n (fun i => weight (d i))*((p+P)*(t+T)-p*t) ≤
      avg n (fun i => weight (d i))*(p*(T+energy ((√p)⁻¹ • x)/n*P)) +
      Fintype.card ι/n*P*(T+γ) := by
  have hw : 0 ≤ avg n (fun i => weight (d i)) :=
    avg_nonneg hn.le (fun i => (weight_bounds (hd i)).1)
  have hm := avg_mono hn.le (fun i => (weight_bounds (hd i)).2.le)
  rw [avg_const,mul_one] at hm
  rw [clock_product hp n T t P x,mul_add,mul_assoc ((Fintype.card ι : ℝ)/n)]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hP) hw).trans
      (mul_le_mul_of_nonneg_right hm (mul_nonneg hP (add_nonneg hT hγ)))

def blockError (δ D K B α β γ m p T P : ℝ) :=
  (unfreezeError δ D K B α β m T P + m*P*(T+γ))/p

theorem clock_block {γ : ℝ} {z : κ → ℝ} {Z : S → κ → ℝ}
    (hv : SquareIntegrable μ V) (hn : 0 < n) (hp : 0 < p)
    (hδ : 0 < δ) (hD : 0 ≤ D) (hγ : 0 ≤ γ) (ht : t-energy x/n ≤ γ)
    (hd : ∀ i, d i ∈ Set.Icc 0 D) (he : ∀ᵐ s ∂μ, ∀ i, d i ≤ e s i)
    (hz : ∀ j, 0 < z j) (hZ : ∀ᵐ s ∂μ, ∀ j, 0 < Z s j ∧ Z s j ≤ z j)
    (ha : Bound A K) (hx : energy x/n ≤ B)
    (ha' : ∀ᵐ s ∂μ, Bound (A-Y s) α) (hx' : ∀ᵐ s ∂μ, energy (x-X s)/n ≤ β)
    (hi : Integrable (fun s => weightedRows n (e s) (Y s) (V s) (X s)) μ)
    (hj : Integrable (fun s => avg n (fun j => energy (V s j)/Z s j)) μ)
    (l : ι → ℝ) :
    let P := μ.real Set.univ
    let T := (integratedGram μ V).trace/n
    let b := integratedDrift μ n V
    let Δq := (p+P)*(t+T)-p*t
    let row := ∫ s, weightedRows n (e s) (Y s) (V s) (X s) ∂μ
    let col := ∫ s, avg n (fun j => energy (V s j)/Z s j) ∂μ
    let E := intervalError μ n V ((√p)⁻¹ • A) ((√p)⁻¹ • x)
    avg n (fun i => 2*l i*b i-P*l i^2) +
      (avg n (fun i => weight (d i))*Δq - row)/p ≤
      avg n z * col + E + blockError δ D K B α β γ (Fintype.card ι/n) p T P := by
  intro P T b Δq row col E
  have hd' := fun i => (hd i).1
  have hf := frozen_block hn hp hv ((√p)⁻¹ • A) ((√p)⁻¹ • x) l hd' hz
  have hr := integrated_change hv hn hp hδ hD hd he ha hx ha' hx' hi
  have hz' := mul_le_mul_of_nonneg_left (column_budget hv n hZ hj hn)
    (avg_nonneg hn.le (fun j => (hz j).le))
  have hT : 0 ≤ T := div_nonneg (Finset.sum_nonneg (fun j _ => by
    rw [diag_apply,gram_diag hv]; positivity)) hn.le
  have hw := weighted_clock hn hp (P := P) measureReal_nonneg hT hγ ht hd'
  dsimp only at hr hf
  simp only [avg_sub,avg_mul_right] at hf ⊢
  have hu := div_le_div_of_nonneg_right (add_le_add hw hr) hp.le
  dsimp only [blockError,Δq,row,col,E,b,T,P] at hu ⊢
  simp only [add_div,sub_div] at hu hf ⊢
  linarith only [hf,hu,hz']

end RegularCapacity.Endpoint
end
