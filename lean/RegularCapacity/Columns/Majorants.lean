import RegularCapacity.Columns.Laws

/-!
# Upper bounds that localize in time

If two limiting costs each bound every localized integral in the
limit, so does their minimum. This permits measurable choices of a
test without any uniform convergence over the test family.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

def Upper (x : ℕ → ℝ) (b : ℝ) := ∀ r > b, ∀ᶠ n in atTop, x n < r

variable {x y : ℕ → ℝ} {b c : ℝ}

theorem Upper.add (hx : Upper x b) (hy : Upper y c) :
    Upper (fun n => x n+y n) (b+c) := by
  intro r hr
  filter_upwards [hx (b+(r-b-c)/2) (by linarith),
    hy (c+(r-b-c)/2) (by linarith)] with n hn hn'
  linarith

theorem Upper.le (hx : Upper x b) {d : ℝ} (hd : ∀ᶠ n in atTop, d ≤ x n) :
    d ≤ b := by
  by_contra! h
  obtain ⟨n,hn,hn'⟩ := (hd.and (hx d h)).exists
  exact hn.not_gt hn'

structure Majorant (μ : Measure ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f μ
  bound : ∀ S, MeasurableSet S →
    Upper (fun n => ∫ x in S, u n x ∂μ) (∫ x in S, f x ∂μ)

variable {μ : Measure ℝ} {u : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem Majorant.minimum (hu : ∀ n, Integrable (u n) μ)
    (hf : Majorant μ u f) (hg : Majorant μ u g) :
    Majorant μ u (fun x => min (f x) (g x)) := by
  refine ⟨hf.measurable.min hg.measurable,hf.integrable.inf hg.integrable,?_⟩
  intro S hS
  let A := {x | f x ≤ g x}
  have ha : MeasurableSet A := measurableSet_le hf.measurable hg.measurable
  have ht := (hf.bound (S ∩ A) (hS.inter ha)).add (hg.bound (S \ A) (hS.diff ha))
  have hs : Disjoint (S ∩ A) (S \ A) :=
    disjoint_left.mpr fun _ h h' => h'.2 h.2
  have he : S = (S ∩ A) ∪ (S \ A) := by ext; simp
  have split (v : ℝ → ℝ) (hv : Integrable v μ) :
      (∫ x in S, v x ∂μ) = (∫ x in S ∩ A, v x ∂μ)+(∫ x in S \ A, v x ∂μ) :=
    (congrArg (fun T => ∫ x in T, v x ∂μ) he).trans (setIntegral_union hs
      (hS.diff ha) hv.integrableOn hv.integrableOn)
  have hi : Integrable (fun x => min (f x) (g x)) μ := hf.integrable.inf hg.integrable
  rw [split _ hi]
  have h₁ : (∫ x in S ∩ A, min (f x) (g x) ∂μ) = ∫ x in S ∩ A, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hS.inter ha)] with x hx
    exact min_eq_left hx.2
  have h₂ : (∫ x in S \ A, min (f x) (g x) ∂μ) = ∫ x in S \ A, g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hS.diff ha)] with x hx
    exact min_eq_right (le_of_not_ge hx.2)
  rw [h₁,h₂]
  simp only [split _ (hu _)]
  exact ht
end RegularCapacity.Columns
end
