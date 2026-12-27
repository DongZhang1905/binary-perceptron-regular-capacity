import RegularCapacity.Probe.Compare

/-!
# Interpolation of arbitrary functions on a finite cube
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
variable {E : Type} [DecidableEq E] {x D : ℝ} {i j : E} {l : List E}
  {f g : Finset E → ℝ} {S : Finset E}

def step (i : E) (f : Finset E → ℝ) (S : Finset E) := f (insert i S) - f (S.erase i)

def mix : List E → (Finset E → ℝ) → ℝ → Finset E → ℝ
  | [],f,_,S => f S
  | i::l,f,x,S => (1-x)*mix l f x (S.erase i) + x*mix l f x (insert i S)

theorem mix_zero (l : List E) (f : Finset E → ℝ) (S : Finset E) :
    mix l f 0 S = f (S \ l.toFinset) := by
  induction l generalizing S with
  | nil => simp [mix]
  | cons i l ih =>
    simp only [mix,ih,sub_zero,one_mul,zero_mul,add_zero,List.toFinset_cons]
    congr 1
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
    tauto

theorem mix_one (l : List E) (f : Finset E → ℝ) (S : Finset E) :
    mix l f 1 S = f (S ∪ l.toFinset) := by
  induction l generalizing S with
  | nil => simp [mix]
  | cons i l ih =>
    simp only [mix,ih,sub_self,zero_mul,one_mul,zero_add,List.toFinset_cons]
    congr 1
    ext j
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

theorem mix_add (l : List E) (f g : Finset E → ℝ) (x : ℝ) (S : Finset E) :
    mix l (fun s => f s + g s) x S = mix l f x S + mix l g x S := by
  induction l generalizing S with
  | nil => rfl
  | cons i l ih =>
    simp only [mix,ih]
    ring

theorem mix_step (hi : i ∉ l) (f : Finset E → ℝ) (x : ℝ) (S : Finset E) :
    mix l (step i f) x S = step i (mix l f x) S := by
  induction l generalizing S with
  | nil => rfl
  | cons j l ih =>
    have hne : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hn : i ∉ l := fun h => hi (List.mem_cons.mpr (Or.inr h))
    have he : insert i (S.erase j) = (insert i S).erase j := by
      ext b
      simp only [Finset.mem_erase,Finset.mem_insert]
      by_cases h : b = i
      · simp [h,hne]
      simp [h]
    have ht : (insert j S).erase i = insert j (S.erase i) := by
      ext b
      simp only [Finset.mem_erase,Finset.mem_insert]
      by_cases h : b = j
      · simp [h,hne.symm]
      simp [h]
    rw [mix,ih hn,ih hn]
    unfold step
    rw [mix,mix,he,ht,Finset.erase_right_comm,Finset.insert_comm i j]
    ring

theorem mix_fresh (hi : i ∉ l) (f : Finset E → ℝ) (x : ℝ) (S : Finset E) :
    mix (i::l) (step i f) x S = step i (mix l f x) S := by
  rw [mix,mix_step hi,mix_step hi]
  simp only [step,Finset.insert_erase_eq_insert,Finset.erase_idem,Finset.insert_idem,Finset.erase_insert_eq_erase]
  ring

theorem mix_le (l : List E) (S : Finset E) (hx : x ∈ Icc (0:ℝ) 1)
    (hf : ∀ s, |f s| ≤ D) : |mix l f x S| ≤ D := by
  induction l generalizing S with
  | nil => exact hf S
  | cons i l ih =>
    rw [mix]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_left (ih _) hx.1)).trans_eq (by ring)

end RegularCapacity.Hybrids
end

/-!
# From joint estimates at a common hybrid to a difference of expectations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
variable {E : Type} [DecidableEq E] {x D : ℝ} {i j : E} {l : List E}
  {f g : Finset E → ℝ} {S : Finset E}

def drift (l : List E) (f : Finset E → ℝ) (S : Finset E) :=
  ∑ i ∈ l.toFinset, step i f S

theorem derivative (hl : l.Nodup) (f : Finset E → ℝ) (x : ℝ) (S : Finset E) :
    HasDerivAt (fun t => mix l f t S) (mix l (drift l f) x S) x := by
  induction l generalizing S with
  | nil =>
    simpa only [drift,List.toFinset_nil,Finset.sum_empty,mix] using hasDerivAt_const x (f S)
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    have he : drift (i::l) f = fun s => step i f s + drift l f s := by
      ext s
      simp [drift,hi]
    rw [he,mix_add,mix_fresh hi]
    have ht := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).mul
      (ih h (S.erase i))).add ((hasDerivAt_id' x).mul (ih h (insert i S)))
    conv => arg 2; rhs; rw [mix]
    convert ht using 1
    · rfl
    simp only [step,Pi.sub_apply]
    ring

variable [Fintype E]

theorem compare (hf : ∀ S, |∑ i, step i f S| ≤ D) : |f Finset.univ - f ∅| ≤ D := by
  let l := (Finset.univ : Finset E).toList
  have hu : l.toFinset = Finset.univ := Finset.toList_toFinset _
  have hd := fun x => derivative (show l.Nodup from Finset.nodup_toList _) f x ∅
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun t => mix l f t ∅)
    (fun t => mix l (drift l f) t ∅) zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn (fun t _ => hd t)
  have hm : ∀ s, |drift l f s| ≤ D := by
    intro s
    rw [drift,hu]
    exact hf s
  have ht := mix_le l ∅ (Ioo_subset_Icc_self hx) hm
  rw [he,mix_one,mix_zero,hu,Finset.empty_union,Finset.empty_sdiff,sub_zero,div_one] at ht
  exact ht

end RegularCapacity.Hybrids
end
