import RegularCapacity.Static.Separation

/-!
# One probability law meeting all test constraints
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open Filter Topology Set
variable {ι α β : Type*}

def Mixable (F : α → β → ℝ) : Prop :=
  ∀ x y : α, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∃ z : α, ∀ i, F z i = a*F x i+b*F y i

theorem range_convex {F : α → β → ℝ} (h : Mixable F) : Convex ℝ (range F) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha hb hs
  obtain ⟨z,hz⟩ := h x y a b ha hb hs
  exact ⟨z,funext hz⟩

variable [TopologicalSpace α] [CompactSpace α] [Nonempty α] {F : β → α → ℝ}

theorem finite [Fintype ι] (k : ι → β) (hc : ∀ i, Continuous (F i)) (hr : Mixable F)
    (hs : Mixable (fun x i => F i x)) (h : ∀ i, ∃ x, 0 ≤ F i x) :
    ∃ x, ∀ i, 0 ≤ F (k i) x := by
  let G : α → ι → ℝ := fun x i => F (k i) x
  have hk : IsCompact (range G) := isCompact_range (continuous_pi fun i => hc (k i))
  have hv : Convex ℝ (range G) := by
    apply range_convex
    intro x y a b ha hb hab
    obtain ⟨z,hz⟩ := hs x y a b ha hb hab
    exact ⟨z,fun i => hz (k i)⟩
  by_contra! hn
  have hd : Disjoint (range G) (Ici 0) := by
    apply Set.disjoint_left.2
    rintro _ ⟨x,rfl⟩ hx
    obtain ⟨i,hi⟩ := hn x
    exact hi.not_ge ((mem_Ici.1 hx) i)
  obtain ⟨w,hw,hw',hw''⟩ := weights (range_nonempty G) hv hk hd
  obtain ⟨j,hj⟩ := (range_convex hr).sum_mem (fun i _ => hw i) hw'
    (fun i _ => mem_range_self (k i))
  obtain ⟨x,hx⟩ := h j
  rw [hj,Finset.sum_apply] at hx
  exact (hw'' (G x) (mem_range_self _)).not_ge hx

theorem simultaneous (hc : ∀ i, Continuous (F i)) (hr : Mixable F)
    (hs : Mixable (fun x i => F i x)) (h : ∀ i, ∃ x, 0 ≤ F i x) :
    ∃ x, ∀ i, 0 ≤ F i x := by
  classical
  let S := fun i => {x | 0 ≤ F i x}
  have hS (i : β) : IsClosed (S i) := isClosed_le continuous_const (hc i)
  have hf (u : Finset β) : (univ ∩ ⋂ i ∈ u, S i).Nonempty := by
    obtain ⟨x,hx⟩ := finite (fun i : u => i.val) hc hr hs h
    exact ⟨x,mem_univ _,mem_iInter₂.mpr fun i hi => hx ⟨i,hi⟩⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty S hS hf
  exact ⟨x,mem_iInter.mp hx⟩

end RegularCapacity.Static
end
