import RegularCapacity.Projection.Nested
import RegularCapacity.Columns.Majorants
import Mathlib.Analysis.Convex.Topology

/-!
# A common limit for closed convex constraints

Intersect the closed convex hulls of the tails of an eventually
bounded sequence. Every closed convex constraint satisfied eventually
holds at the resulting point, even for an uncountable family.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : ℕ → H} {D : H} {B : ℝ}

def TailPoint (X : ℕ → H) (D : H) :=
  ∀ S : Set H, IsClosed S → Convex ℝ S → (∀ᶠ n in atTop, X n ∈ S) → D ∈ S

theorem tail_point [CompleteSpace H] (h : ∀ᶠ n in atTop, ‖X n‖^2 ≤ B) :
    ∃ D, TailPoint X D := by
  let S (n : ℕ) := closure (convexHull ℝ (X '' Ici n))
  have hs : Antitone S := fun _ _ hij => closure_mono (convexHull_mono
    (image_mono (Ici_subset_Ici.mpr hij)))
  have hb : ∀ n, ∃ x ∈ S n, ‖x‖^2 ≤ B := by
    intro n
    obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop n).and h).exists
    exact ⟨X k,subset_closure (subset_convexHull ℝ _ ⟨k,hk,rfl⟩),hk'⟩
  obtain ⟨D,hD⟩ := nested_limit (S := S) (fun _ => isClosed_closure)
    (fun _ => (convex_convexHull ℝ _).closure) hs hb
  refine ⟨D,?_⟩
  intro A hc hv ha
  obtain ⟨n,hn⟩ := eventually_atTop.1 ha
  have he : X '' Ici n ⊆ A := by
    rintro _ ⟨i,hi,rfl⟩
    exact hn i hi
  exact closure_minimal (convexHull_min he hv) hc (hD n)

theorem TailPoint.bound {a : ℝ} {b c : ℕ → ℝ} (h : TailPoint X D)
    (ha : 0 < a) (hb : Tendsto b atTop (𝓝 a)) (hc : Upper c B)
    (f : H → ℝ) (hf : Continuous f)
    (hv : ∀ d : ℝ, Convex ℝ {x | f x ≤ d})
    (hx : ∀ᶠ n in atTop, b n*f (X n) ≤ c n) :
    a*f D ≤ B := by
  by_contra! h'
  obtain ⟨d,hd,hd'⟩ := exists_between ((div_lt_iff₀' ha).mpr h')
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_iff₀' ha).mp hd)
  apply hd'.not_ge
  apply h {x | f x ≤ d} (isClosed_le hf continuous_const) (hv d)
  filter_upwards [hx,hb.eventually_const_lt ha,(hb.mul_const d).eventually_const_lt hr',
    hc r hr] with n hn hn' ht hs
  exact le_of_lt (lt_of_mul_lt_mul_left (hn.trans_lt (hs.trans ht)) hn'.le)
end RegularCapacity.Remaining
end
