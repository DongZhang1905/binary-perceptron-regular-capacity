import RegularCapacity.GaussianPath.Population
import RegularCapacity.Columns.Seeds

/-!
# The continuous column state in its own variance time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}

def level (t : ℝ → ℝ) (b : ℕ × ℕ) := t (node b.1 b.2)
def lawAt (A : ℕ → ℕ → Law) (b : ℕ × ℕ) := A b.1 b.2

variable (h : Sampled a E ω K q p t A)
include h
theorem Sampled.range (b : ℕ × ℕ) : level t b ∈ Icc (t 0) 1 := by
  have h₀ : 0 ≤ node b.1 b.2 := (node_zero _).ge.trans (node_mono _ (Nat.zero_le _))
  exact ⟨h.pair.var.mono h₀,(h.pair.var.mem _).2⟩

theorem Sampled.seeds : Seeds (t 0) (level t) (lawAt A) := by
  refine ⟨h.pair.var.mem _,?_,fun b => h.moment _ _,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2)
      h.pair.var.lip.continuous.continuousOn
      (show y ∈ Icc (t 0) (t 2) from by rwa [h.pair.var.endval])
    obtain ⟨v,hv⟩ := cells_cover hx
    refine ⟨fun k => (k,v k),?_⟩
    rw [← he]
    exact (h.pair.var.lip.continuous.tendsto x).comp hv.shrinks.left
  · rintro ⟨k,j⟩ ⟨m,i⟩ T C hb
    change |2*((A m i).eval T.f-(A k j).eval T.f)| ≤ C*|t (node m i)-t (node k j)|
    rcases le_total (node k j) (node m i) with he|he
    · rw [abs_of_nonneg (sub_nonneg.mpr (h.pair.var.mono he))]
      exact h.estimate he T hb
    rw [abs_mul,abs_sub_comm ((A m i).eval _),← abs_mul,abs_sub_comm (t _),
      abs_of_nonneg (sub_nonneg.mpr (h.pair.var.mono he))]
    exact h.estimate he T hb
  · rintro ⟨k,j⟩ ⟨m,i⟩ ht T hT
    have he : node k j ≤ node m i := le_of_not_gt fun hi =>
      ht.not_ge (h.pair.var.mono hi.le)
    exact h.monotone he T hT

theorem Sampled.curve : ∃ M, Curve (t 0) M ∧ Extends (level t) (lawAt A) M :=
  h.seeds.extend h.range

theorem Sampled.read {M : ℝ → Law} (hM : Curve (t 0) M)
    (ha : Extends (level t) (lawAt A) M) (hv : Shrinks v x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (readCol E ω v f) refineLimit (𝓝 ((M (t x)).eval f)) := by
  refine iterated_limit (g := fun k => (M (t (node k (v k)))).eval f) ?_
    ((hM.cont f hf).tendsto _ |>.comp ((h.pair.var.lip.continuous.tendsto x).comp hv.left))
  refine .of_forall fun k => ?_
  have he := h.nodes k (v k) f hf
  exact (ha (k,v k) f hf) ▸ he

end RegularCapacity.GaussianPath
end
