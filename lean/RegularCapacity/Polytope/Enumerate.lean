import RegularCapacity.Polytope.Pivot
import RegularCapacity.Lattice.Scheme

/-!
# Finite elimination and comparison against all real feasible points
-/
set_option autoImplicit false
section
namespace RegularCapacity.Polytope

open MeasureTheory Filter Topology Set
open Form
variable {α : Type} [Fintype α] [DecidableEq α]
  {H : Constraints α} {i : α} {f p c : Form α} {x : α → ℝ} {js : List α}

/-- Enumerate a superset of the required candidates. Feasibility is tested on the
original list. A zero pivot on an unused branch cannot affect the answer. -/
def candidates : List α → Constraints α → List (α → ℚ)
  | [],_ => [fun _ => 0]
  | i::js,H => H.flatMap fun p => (candidates js (projected i p H)).map (restore i p)

theorem branch (hjs : js.Nodup) (hb : BoundedAt H js) (hx : Meets H x)
    (hh : ∀ f ∈ H, Covers js f) (hc : Covers js c) :
    ∃ y ∈ candidates js H, Meets H (fun j => (y j:ℝ)) ∧ (c.run y:ℝ) ≤ c.ev x := by
  induction js generalizing H x c with
  | nil =>
    refine ⟨fun _ => 0,by simp [candidates],?_,?_⟩
    · intro f hf
      rw [empty_ev (hh f hf),← empty_ev (hh f hf) x]
      exact hx f hf
    rw [run_eq,empty_ev hc,empty_ev hc]
  | cons i js ih =>
    obtain ⟨hn,hjs⟩ := List.nodup_cons.mp hjs
    obtain ⟨p,hp,hnz,u,hu,h0,hmin⟩ := boundary hb hx c
    have hs : Meets (projected i p H) u := by rw [projected_iff,fixes h0];exact hu
    have hk : ∀ f ∈ projected i p H, Covers js f := by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact remove (hh g hg) (hh p hp) hnz
    obtain ⟨y,hy,hv,he⟩ := ih hjs (stays_bounded hb hn p) hs hk
      (remove hc (hh p hp) hnz)
    refine ⟨restore i p y,?_,?_,?_⟩
    · rw [candidates]
      exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    · rw [restore_eq]
      exact projected_iff.mp hv
    rw [run_eq,ev_eliminate,ev_eliminate,fixes h0] at he
    rw [run_eq,restore_eq]
    exact he.trans hmin

end RegularCapacity.Polytope
end

/-!
# An executable exact solver for finite rational programs on the unit cube
-/
set_option autoImplicit false
section
namespace RegularCapacity.Polytope

open MeasureTheory Filter Topology Set
open Form
variable {α : Type} [Fintype α] [DecidableEq α]
  {H : Constraints α} {i : α} {f p c : Form α} {x : α → ℝ} {js : List α}

def least (c : Form α) : List (α → ℚ) → α → ℚ
  | [] => fun _ => 0
  | x::xs =>
    let y := least c xs
    if xs.isEmpty ∨ c.run x ≤ c.run y then x else y

omit [DecidableEq α] in
theorem least_spec (c : Form α) (ys : List (α → ℚ)) (hne : ys ≠ []) :
    least c ys ∈ ys ∧ ∀ z ∈ ys, c.run (least c ys) ≤ c.run z := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : ys = []
    · subst ys
      simp [least]
    have hi := ih h
    rw [least]
    simp only [List.isEmpty_iff,h,false_or]
    split
    · rename_i hle
      refine ⟨List.mem_cons_self,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact le_rfl
      exact hle.trans (hi.2 z hz)
    rename_i hle
    refine ⟨List.mem_cons_of_mem _ hi.1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact le_of_not_ge hle
    exact hi.2 z hz

def accepts (H : Constraints α) (y : α → ℚ) := H.all fun f => decide (0 ≤ f.run y)

omit [DecidableEq α] in
theorem accepts_iff {y : α → ℚ} :
    accepts H y = true ↔ Meets H (fun i => (y i:ℝ)) := by
  simp only [accepts,List.all_eq_true,decide_eq_true_eq,Meets]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro _
  rw [← run_eq]
  norm_cast

def solve : FlowMatrix.Solver := fun {α} [_] [_] [_] H c =>
  let K := H ++ cube α
  least c ((candidates (keys α) K).filter (accepts K))

theorem correctness : FlowMatrix.Sound solve := by
  intro α _ _ _ H c hex
  let K := H ++ cube α
  let ys := (candidates (keys α) K).filter (accepts K)
  have ht (f : Form α) : Covers (keys α) f := fun j hj => (hj (mem_keys j)).elim
  have hb : BoundedAt K (keys α) :=
    fun _ hx j _ => meets_cube.mp (meets_append.mp hx).2 j
  have ha (x : α → ℝ) (hx : Meets K x) :
      ∃ y ∈ ys, (c.run y:ℝ) ≤ c.ev x := by
    obtain ⟨y,hy,hf,he⟩ := branch (show (keys α).Nodup from Catalog.distinct)
      hb hx (fun f _ => ht f) (ht c)
    exact ⟨y,List.mem_filter.mpr ⟨hy,accepts_iff.mpr hf⟩,he⟩
  obtain ⟨x,hx⟩ := hex
  obtain ⟨y,hy,_⟩ := ha x hx
  have hl := least_spec c ys (List.ne_nil_of_mem hy)
  refine ⟨accepts_iff.mp (List.mem_filter.mp hl.1).2,fun z hz => ?_⟩
  obtain ⟨u,hu,he⟩ := ha z hz
  exact (Rat.cast_le.mpr (hl.2 u hu)).trans he

end RegularCapacity.Polytope
end
