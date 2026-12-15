import RegularCapacity.Connector.Line

/-!
# Pasting variable speed arcs without requiring their rates to match
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open scoped Real
variable {x y r t s : ℝ}
open Retiming
variable {M N R : Law} {a b u : ℝ} {P Q : Columns.Path} {v w : ℝ → ℝ}

def paste (s : ℝ) (v w : ℝ → ℝ) (t : ℝ) := if s < t then w t else v t

theorem paste_density (hs : s ∈ Icc (0:ℝ) 1) (hv : Density v 0 s) (hw : Density w s 1) :
    Density (paste s v w) 0 1 := by
  refine ⟨fun x => ?_,Measurable.ite (measurableSet_lt measurable_const measurable_id)
    hw.measurable hv.measurable,?_⟩
  · unfold paste
    split
    · exact hw.nonneg _
    exact hv.nonneg _
  rw [← Ioc_union_Ioc_eq_Ioc hs.1 hs.2]
  exact (hv.integrable.congr_fun (g := paste s v w)
    (fun x hx => by simp [paste,hx.2.not_gt]) measurableSet_Ioc).union
    (hw.integrable.congr_fun (fun x hx => by simp [paste,hx.1]) measurableSet_Ioc)

theorem paste_left (h : Meets P Q s) (ht : t ≤ s) (p : ℝ → ℝ) :
    (∫ x in Ioc 0 t, paste s v w x * ((Columns.join h).rate x).eval p) =
      ∫ x in Ioc 0 t, v x * (P.rate x).eval p := by
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h' := hx.2.trans_le ht
  simp only [Columns.join,paste,ite_eq_right h'.not_ge,ite_eq_right h'.not_gt]

theorem paste_right (h : Meets P Q s) (t : ℝ) (p : ℝ → ℝ) :
    (∫ x in Ioc s t, paste s v w x * ((Columns.join h).rate x).eval p) =
      ∫ x in Ioc s t, w x * (Q.rate x).eval p := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [Columns.join,paste,ite_eq_left hx.1.le,ite_eq_left hx.1]

theorem append (hs : s ∈ Icc (0:ℝ) 1) (h : Meets P Q s)
    (hp : Arc P v 0 s) (hq : Arc Q w s 1) :
    Arc (Columns.join h) (paste s v w) 0 1 := by
  have hd := paste_density hs hp.toDensity hq.toDensity
  refine ⟨hd,fun T t ht => ?_⟩
  rw [h.before hs.1 T.cont]
  rcases le_total t s with he|he
  · rw [h.before he T.cont,paste_left h he]
    exact hp.evolves T t ⟨ht.1,he⟩
  rw [← Ioc_union_Ioc_eq_Ioc hs.1 he,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (weighted_integrable _ hd le_rfl hs.2 T.continuous)
    (weighted_integrable _ hd hs.1 ht.2 T.continuous),paste_left h le_rfl,paste_right h]
  rw [show (Columns.join h).state t = Q.state t by simp [Columns.join,he]]
  linarith only [h _ T.cont,hp.evolves T s ⟨hs.1,le_rfl⟩,hq.evolves T t ⟨he,ht.2⟩]

end RegularCapacity.Connector
end
