import RegularCapacity.Mesh.Edge
import RegularCapacity.Bridge.RightLimit

/-!
# Stationarity between the prescribed grid states
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Mesh

open MeasureTheory Filter Topology Set
open Columns Projection Retiming Flow
open Smoothing (normal)
open scoped Real
variable {n i j : ℕ} {a b c s x y : ℝ} {M N : Law} {t g : ℕ → ℝ} {L : ℕ → Law}
  {P Q R : Columns.Path} {v : ℝ → ℝ}

theorem preserve (hp : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : Meets P Q a) (hr : Meets Q P b) (hq : Evolves Q 1 a b) :
    ∃ R, (∀ x, x ≤ a ∨ b ≤ x → R.state x = P.state x) ∧ Patch P Q R a b := by
  have hm : Meets P (Columns.join hr) a := by
    intro f hf
    exact (hl f hf).trans (hr.before hab hf).symm
  have he : Evolves (Columns.join hr) 1 a 1 :=
    hr.evolves ⟨hab,hb⟩ hq (subinterval hp (ha.trans hab) le_rfl)
  refine ⟨Columns.join hm,?_,hm.full ⟨ha,hab.trans hb⟩ (subinterval hp le_rfl (hab.trans hb)) hp.2 he,?_,?_,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · exact law_eq fun f hf => hm.before hx hf
    simp only [Columns.join,ite_eq_left (hab.trans hx),ite_eq_left hx]
  · intro x hx
    simp only [Columns.Path.h,Columns.join,ite_eq_right hx.not_ge]
  · intro x hx
    rw [hm.after hx.1]
    simp only [Columns.Path.h,Columns.join,ite_eq_right hx.2.not_ge]
  intro x hx
  rw [hm.after (hab.trans hx),hr.after hx]

variable {θ : ℝ}

theorem exchange (h : Alternative P Q v a b) (hθ : θ ∈ Ioo (0:ℝ) 1) (hp : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ R, (∀ x, x ≤ a ∨ b ≤ x → R.state x = P.state x) ∧
      Patch P (candidate P Q h.toDensity hθ) R a b := by
  have hc := clock_change h hθ hp ha hab hb
  have hf := mix_arc h.toDensity hθ (subinterval hp ha hb) h.toArc
  apply preserve hp ha hab hb _ _ (normalize hf hc)
  · intro f hm
    have he := (clock h.toDensity hθ).symm_apply_eq.2 hc.start.symm
    simp only [reindex,he,mixed,Law.mix_eval _ _ _ hm,← h.left _ hm]
    ring
  intro f hm
  have he := (clock h.toDensity hθ).symm_apply_eq.2 hc.finish.symm
  simp only [reindex,he,mixed,Law.mix_eval _ _ _ hm,h.right _ hm]
  ring

theorem optimal (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hh : ∀ Q v, ∀ h : Alternative P Q v a b,
      (∫ x in Ioc a b, gain P Q h.toDensity hθ x) ≤ spent P a b) : Stationary P a b := by
  intro Q v h
  have hv := h.toDensity
  have hi := linear_int P Q hv θ
  have hj := gain_integrable P Q hv hθ le_rfl le_rfl
  have h₀ := integral_mono_ae hi hj (tangent P Q hv hθ)
  have ht := hh Q v h
  have he : (∫ x in Ioc a b, linearPart P Q θ v x) =
      spent P a b + 2*θ*((∫ x in Ioc a b, cross P Q v x)-spent P a b) := by
    unfold linearPart spent
    erw [integral_add (P.integrable_sq a b)
      (((cross_int P Q hv).sub (P.integrable_sq _ _)).const_mul _),
      integral_const_mul,integral_sub' (cross_int P Q hv) (P.integrable_sq _ _)]
  have hp : 0 < 2*θ := mul_pos two_pos hθ.1
  have hu : ∫ x in Ioc a b, cross P Q v x ≤ spent P a b := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ hp
    linarith only [h₀,ht,he]
  refine ⟨hu,fun h' => ?_⟩
  rw [hu.antisymm h',sub_self,mul_zero,add_zero] at he
  have ha := (integral_eq_iff_of_ae_le hi hj (tangent P Q hv hθ)).mp
    (h₀.antisymm (ht.trans he.ge))
  filter_upwards [ha] with x hx
  have hz := lower P Q hv hθ x
  rw [hx] at hz
  have hh' : θ*(amplitude Q v x-P.h x) = 0 := sq_eq_zero_iff.1
    (le_antisymm (by linarith only [hz]) (sq_nonneg _))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hθ.1.ne')).symm

theorem cell_optimal (ht : Times n t) (hi : i < n) (hp : Through n t L P)
    (hmax : ∀ Q, Through n t L Q → capacityAt Q.h 0 ≤ capacityAt P.h 0) :
    Stationary P (t i) (t (i+1)) := by
  have ha := (ht.range hi.le).1
  have hb := (ht.range hi).2
  have hab := ht.ordered _ _ (Nat.le_succ i) hi
  have hθ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  apply optimal hθ
  intro Q v h
  obtain ⟨R,hr,hr'⟩ := exchange h hθ hp.1 ha hab hb
  have hR : Through n t L R := by
    refine ⟨hr'.full,fun j hj => (hr _ ?_).trans (hp.2 j hj)⟩
    rcases le_or_gt j i with hji|hij
    · exact Or.inl (ht.ordered _ _ hji hi.le)
    exact Or.inr (ht.ordered _ _ hij hj)
  have he := hmax R hR
  have hz := new_tail h hθ hp.1 ha hab hb hr' (left_mem_Icc.mpr hab)
  rw [(clock_change h hθ hp.1 ha hab hb).start] at hz
  rw [hr'.prefix ha (hab.trans hb),split_at P ha (hab.trans hb),hz,split_at P hab hb] at he
  linarith only [he]

end RegularCapacity.Mesh
end

/-!
# Exact interpolation and resampling for every list of column laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Mesh

open MeasureTheory Filter Topology Set
open Columns Projection Retiming Flow
open Smoothing (normal)
open scoped Real
variable {n i j : ℕ} {a b c s x y : ℝ} {M N : Law} {t g : ℕ → ℝ} {L : ℕ → Law}
  {P Q R : Columns.Path} {v : ℝ → ℝ}

theorem reverse_edge (hab : a ≤ b)
    (hs : Stationary P a b) (h : Edge (P.state a) (P.state b) c) :
    c^2 ≤ spent P a b := by
  rcases hab.eq_or_lt with rfl|hlt
  · rw [(h.frozen rfl).2]
    simp [spent]
  obtain ⟨ρ,hρ,he⟩ := h.2
  have he' : |c| ≤ mass P a b := he.cov ▸ (plan_joint he).reverse hs hlt
  exact (sq_le_sq.mpr (he'.trans (le_abs_self _))).trans_eq (mass_sq P a b)

theorem Chain.interpolate (h : Chain n t g L) :
    ∃ P, Through n t L P ∧ ∀ i < n, g i ^ 2 ≤ spent P (t i) (t (i+1)) := by
  obtain ⟨P,hp,hm⟩ := extremum h.toTimes h.through
  refine ⟨P,hp,fun i hi => ?_⟩
  apply reverse_edge (h.ordered i (i+1) (Nat.le_succ _) hi) (cell_optimal h.toTimes hi hp hm)
  rw [hp.2 i hi.le,hp.2 _ hi]
  exact h.edge _ hi

theorem sample (ht : Times n t) (hp : Full P) (hg : ∀ i < n,
    0 ≤ g i ∧ g i ^ 2 ≤ spent P (t i) (t (i+1))) : Chain n t g (P.state ∘ t) := by
  refine ⟨ht,fun i hi => hp.moment (ht.range hi),fun i hi => ?_⟩
  exact edge_of_path hp (ht.range hi.le).1 (ht.ordered _ _ (Nat.le_succ i) hi) (ht.range hi).2
    ⟨(hg i hi).1,Real.le_sqrt_of_sq_le (hg i hi).2⟩

theorem iff_path (ht : Times n t) :
    Chain n t g L ↔ ∃ P, Through n t L P ∧ ∀ i < n, 0 ≤ g i ∧
      g i ^ 2 ≤ spent P (t i) (t (i+1)) := by
  constructor
  · intro h
    obtain ⟨P,hP,hg⟩ := h.interpolate
    exact ⟨P,hP,fun i hi => ⟨(h.edge i hi).1,hg i hi⟩⟩
  rintro ⟨P,⟨hP,hm⟩,hg⟩
  have hc := sample ht hP hg
  refine ⟨ht,fun i hi => ?_,fun i hi => ?_⟩
  · rw [← hm _ hi]
    exact hc.moment _ hi
  rw [← hm _ hi.le,← hm _ hi]
  exact hc.edge _ hi

theorem Chain.energy (h : Chain n t g L) (hi : i < n) : g i ^ 2 ≤ t (i+1) - t i := by
  obtain ⟨P,_,hg⟩ := h.interpolate
  exact (hg _ hi).trans (spent_le P (h.ordered _ _ (Nat.le_succ i) hi))

def weights (P : Columns.Path) (t : ℕ → ℝ) (i : ℕ) := mass P (t i) (t (i+1))

theorem realize (ht : Times n t) (hp : Full P) :
    Chain n t (weights P t) (P.state ∘ t) :=
  sample ht hp (fun _ _ => ⟨Real.sqrt_nonneg _,(mass_sq _ _ _).le⟩)

theorem clock_of (P : Columns.Path) : Clock (capacityAt P.h) := by
  refine ⟨Bridge.capacity_continuous P,?_,by simp [capacityAt]⟩
  intro s hs u hu hsu
  rw [split_at P hsu hu.2]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

end RegularCapacity.Mesh
end
