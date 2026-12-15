import RegularCapacity.Spectral.InverseChange
import RegularCapacity.Spectral.DeletedTails
import RegularCapacity.Spectral.GapPath

/-!
# Interpolation of deleted quadratic forms

An operator perturbation controls both the tested scalar and the
normalized trace. The mesh can be chosen before sampling the matrix.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A : Matrix ι κ ℝ} {B B' : κ → ℝ} {r r' : ι → ℝ} {η n M δ c ε : ℝ}

theorem abs_transfer {x y u v a b : ℝ} (hx : |x-y| ≤ a) (hy : |u-v| ≤ b)
    (he : |y-v| ≤ ε) : |x-u| ≤ ε + (a+b) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  obtain ⟨h₅,h₆⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def formModulus (M K J : ℝ) := √(M*K*M)+J*√K

theorem form_stability {X Y : Matrix κ κ ℝ} {K J : ℝ}
    (hm : 0 ≤ M) (hA : Bound A M) (hk : 0 ≤ K) (hd : 0 ≤ δ)
    (hn : 0 < n) (hj : (Fintype.card κ : ℝ)/n ≤ J)
    (hdiff : OpDiff X Y δ K) (i : ι) (he : |(A*Y*Aᵀ) i i-Y.trace/n| ≤ ε) :
    |(A*X*Aᵀ) i i-X.trace/n| ≤ ε + formModulus M K J * δ := by
  have h := (hdiff.left hA hm).right (hA.transpose hm) (by positivity)
  rw [formModulus,add_mul]
  exact abs_transfer (h.entry hd (by positivity) i i) (hdiff.normalized hd hk hn hj) he

def deletionModulus (η c M : ℝ) :=
  max (formModulus M (invModulus η c M) 1) (formModulus M (dropModulus η c M) M)

theorem DeletedForms.extend (h : Gaps A n c B r) (h' : Gaps A n c B' r')
    (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hc : 0 < c) (hn : 0 < n) (hd : 0 ≤ δ)
    (hcard : (Fintype.card κ : ℝ) = n) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (hB : Near B B' δ) (hr : Near r r' δ) (hA : Bound A M)
    (hf : DeletedForms A n ε B' r') :
    DeletedForms A n (ε+deletionModulus η c M*δ) B r := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  constructor
  · intro i
    have he := h.inv_diff h' ha hb hp hc hn hd hm hB hr hA i
    have hu := form_stability hm' hA (invModulus_nonneg _ _ hm') hd hn
      (by rw [hcard,div_self hn.ne'] : (Fintype.card κ : ℝ)/n ≤ 1) he i (hf.rows i)
    exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hd) _)
  · intro j
    have he := h.drop_diff h' ha hb hp hc hn hd hm hB hr hA j
    have hu := form_stability (ε := ε) hm' (hA.transpose hm') (dropModulus_nonneg _ _ hm') hd hn
      hm he j (by rw [transpose_transpose]; exact hf.columns j)
    rw [transpose_transpose] at hu
    exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) _)


theorem DeletedForms.mono {ε' : ℝ} (h : DeletedForms A n ε B r) (hle : ε ≤ ε') :
    DeletedForms A n ε' B r :=
  ⟨fun i => (h.rows i).trans hle,fun j => (h.columns j).trans hle⟩

theorem deleted_path {s : Finset ℝ} (hs : TimeMesh s δ)
    (had : Admissible n η B r) (hp : 0 < η) (hc : 0 < c) (hn : 0 < n)
    (hd : 0 ≤ δ) (hcard : (Fintype.card κ : ℝ) = n) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (hA : Bound A M)
    (hδ : deletionModulus η c M * δ ≤ ε/2)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Gaps A n c B (tilt r t))
    (hf : ∀ t ∈ s, InverseBounds A n (fixedBudget η c M) B (tilt r t) →
      DeletedForms A n (ε/2) B (tilt r t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, DeletedForms A n ε B (tilt r t) := by
  intro t ht
  obtain ⟨u,hu,hle,hd'⟩ := hs.cover t ht
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have hu' := hs.inside u hu
  have hga := hg u hu'
  have hfa := hf u hu (hga.bounds (had.tilt hn hu') hp hc hm' hA)
  rw [← abs_of_nonneg (sub_nonneg.mpr hle)] at hd'
  have he := hfa.extend (hg t ht) hga (had.tilt hn ht) (had.tilt hn hu') hp hc hn hd
    hcard hm (Near.refl B hd) (had.time_near hp hd') hA
  exact he.mono (by linarith)

theorem small_mesh {a b : ℝ} (M K : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ δ > 0, M*δ ≤ a ∧ K*δ ≤ b := by
  let δ := min (a/(|M|+1)) (b/(|K|+1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_,?_⟩
  · have ht := (le_div_iff₀ (by positivity : 0 < |M|+1)).mp
      (show δ ≤ a/(|M|+1) from min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_right (le_abs_self M) hδ.le]
  · have ht := (le_div_iff₀ (by positivity : 0 < |K|+1)).mp
      (show δ ≤ b/(|K|+1) from min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_right (le_abs_self K) hδ.le]

end RegularCapacity.Spectral
end
