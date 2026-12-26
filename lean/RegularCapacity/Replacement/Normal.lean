import RegularCapacity.Sampling.Moments
import RegularCapacity.Gaussian.Standard
import RegularCapacity.Flow.Rotation

/-!
# Gaussian replacement of one scalar component in each row
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {n m k : ℕ} {u v : Vec n}

def weights (L : StrongDual ℝ (Vec n)) (i : Fin n) : ℝ := L (Pi.single i 1)

theorem sum_weights (L : StrongDual ℝ (Vec n)) (x : Vec n) :
    x ⬝ᵥ weights L = L x := by
  refine Eq.trans (b := ∑ i, L.comp (.single ℝ (fun _ : Fin n => ℝ) i) (x i))
    (Finset.sum_congr rfl fun i _ => ?_) (L.sum_comp_single ℝ _ x)
  have h := (L.comp (.single ℝ (fun _ : Fin n => ℝ) i)).map_smul (x i) 1
  simp only [smul_eq_mul,mul_one] at h
  exact h.symm

theorem char (L : StrongDual ℝ (Vec n)) :
    charFunDual (gauss n) L = Complex.exp (-(energy (weights L):ℂ)/2) := by
  rw [gauss,charFunDual_pi]
  simp_rw [Flow.char,← Complex.exp_sum]
  simp only [energy,Complex.ofReal_sum,Complex.ofReal_pow,← Finset.sum_div,Finset.sum_neg_distrib]
  rfl

def refresh (u w : Vec n) (z : ℝ) := w + (z-w ⬝ᵥ u) • u

def linear (u : Vec n) : (Vec n × ℝ) →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => refresh u p.1 p.2
    map_add' := by
      intro p q
      simp only [refresh,Prod.fst_add,Prod.snd_add,add_dotProduct]
      ext j; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    map_smul' := by
      intro r p
      simp only [refresh,Prod.smul_fst,Prod.smul_snd,smul_dotProduct,smul_eq_mul,RingHom.id_apply]
      ext j; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  }

theorem refresh_energy (hu : energy u = 1) (L : StrongDual ℝ (Vec n)) :
    energy (weights ((L.comp (linear u)).comp (.inl ℝ (Vec n) ℝ))) + (L u)^2 =
      energy (weights L) := by
  have he : weights ((L.comp (linear u)).comp (.inl ℝ (Vec n) ℝ)) =
      weights L - (L u) • u := by
    ext i
    change L (refresh u (Pi.single i 1) 0) = L (Pi.single i 1) - L u*u i
    rw [refresh,map_add,map_smul,smul_eq_mul,single_dotProduct,one_mul]
    ring
  rw [he,energy_dot,energy_dot (weights L),sub_dotProduct,dotProduct_sub,dotProduct_sub,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    dotProduct_comm (weights L) u,sum_weights L u,← energy_dot u,hu]
  simp only [smul_eq_mul]; ring

theorem law (hu : energy u = 1) :
    MeasurePreserving (linear u) ((gauss n).prod normal) (gauss n) := by
  refine ⟨(linear u).continuous.measurable,Measure.ext_of_charFunDual ?_⟩
  ext L
  rw [charFunDual_map,charFunDual_prod,char,Flow.char,char,← Complex.exp_add]
  have he : (L.comp (linear u)).comp (.inr ℝ (Vec n) ℝ) 1 = L u := by
    change L (refresh u 0 1) = _
    simp [refresh]
  rw [he,← refresh_energy hu L,Complex.ofReal_add,Complex.ofReal_pow]
  congr 1
  ring

end RegularCapacity.Replacement
end

/-!
# Regrouping a rectangular Gaussian array by either coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {m n k : ℕ} {u v : Vec n}

abbrev Rect (m n : ℕ) := Fin m → Vec n
abbrev matrixLaw (m n : ℕ) := Measure.pi fun _ : Fin m => gauss n

def flatten (A : Rect m n) (p : Fin m × Fin n) := A p.1 p.2
def flip (A : Rect m n) : Rect n m := fun j i => A i j

theorem flip_flip (A : Rect m n) : flip (flip A) = A := rfl

theorem flatten_meas (m n : ℕ) : Measurable (@flatten m n) :=
  Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

theorem flip_meas (m n : ℕ) : Measurable (@flip m n) :=
  Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem flattened (m n : ℕ) :
    MeasurePreserving (@flatten m n) (matrixLaw m n)
      (Measure.pi fun _ : Fin m × Fin n => normal) := by
  refine ⟨flatten_meas m n,(Measure.pi_eq ?_).symm⟩
  intro S hS
  have he : flatten ⁻¹' (univ.pi S) =
      univ.pi (fun i : Fin m => univ.pi fun j : Fin n => S (i,j)) := by
    ext x
    simp [Set.mem_pi,flatten]
  rw [Measure.map_apply (flatten_meas m n) (MeasurableSet.univ_pi hS),he,matrixLaw,
    Measure.pi_pi,Fintype.prod_prod_type]
  simp only [gauss,Measure.pi_pi]

theorem transposed (m n : ℕ) :
    MeasurePreserving (@flip m n) (matrixLaw m n) (matrixLaw n m) := by
  let g (x : Fin n × Fin m → ℝ) := fun (j : Fin n) (i : Fin m) => x (j,i)
  have hg : Measurable g := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (j,i)
  have hi : MeasurePreserving g (Measure.pi fun _ : Fin n × Fin m => normal)
      (matrixLaw n m) := by
    refine ⟨hg,?_⟩
    rw [← (flattened n m).map_eq,Measure.map_map hg (flatten_meas n m)]
    exact Measure.map_id
  have ht := measurePreserving_piCongrLeft (fun _ : Fin n × Fin m => normal)
    (Equiv.prodComm (Fin m) (Fin n))
  exact hi.comp (ht.comp (flattened m n))

end RegularCapacity.Replacement
end

/-!
# Replacing a full matrix response without changing the Gaussian design law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {m n k : ℕ} {u v : Vec n}
variable {Ω : Type*} [MeasurableSpace Ω]

def axis (v : Vec n) := (length v)⁻¹ • v

theorem axis_length (v : Vec n) (hv : length v ≠ 0) : energy (axis v) = 1 := by
  rw [axis,energy_smul,inv_pow,length_sq,inv_mul_cancel₀]
  rw [← length_sq]
  exact pow_ne_zero _ hv

theorem axis_meas (n : ℕ) : Measurable (@axis n) := by
  unfold axis length energy
  fun_prop

theorem axis_law (v : Vec n) :
    MeasurePreserving (linear (axis v)) ((gauss n).prod normal) (gauss n) := by
  by_cases hv : length v = 0
  · have he : ⇑(linear (axis v)) = Prod.fst := by
      ext p j
      change refresh (axis v) p.1 p.2 j = _
      simp [refresh,axis,hv]
    rw [he]
    exact measurePreserving_fst
  exact law (axis_length v hv)

def overwrite (v : Vec n) (A : Rect m n) (z : Vec m) : Rect m n :=
  fun i => refresh (axis v) (A i) (z i)

def overwriteT (u : Vec m) (A : Rect m n) (z : Vec n) :=
  flip (overwrite u (flip A) z)

theorem overwrite_law (v : Vec n) (m : ℕ) :
    MeasurePreserving (fun p => overwrite v p.1 p.2)
      ((matrixLaw m n).prod (gauss m)) (matrixLaw m n) := by
  have he := (measurePreserving_arrowProdEquivProdArrow (Vec n) ℝ (Fin m)
    (fun _ => gauss n) (fun _ => normal)).symm
  exact (measurePreserving_pi _ _ (fun _ : Fin m => axis_law v)).comp he

theorem overwriteT_law (u : Vec m) (n : ℕ) :
    MeasurePreserving (fun p => overwriteT u p.1 p.2)
      ((matrixLaw m n).prod (gauss n)) (matrixLaw m n) :=
  (transposed n m).comp ((overwrite_law u n).comp
    ((transposed m n).prod (MeasurePreserving.id _)))

theorem meas {v : Ω → Vec n} {A : Ω → Rect m n} {z : Ω → Vec m}
    (hv : Measurable v) (ha : Measurable A) (hz : Measurable z) :
    Measurable (fun ω => overwrite (v ω) (A ω) (z ω)) := by
  have hm := (axis_meas n).comp hv
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun ω => refresh (axis (v ω)) (A ω i) (z ω i))
  have he := (measurable_pi_apply i).comp ha
  unfold refresh dotProduct
  simp only [Function.comp_def] at hm he
  fun_prop

theorem measT {u : Ω → Vec m} {A : Ω → Rect m n} {z : Ω → Vec n}
    (hu : Measurable u) (ha : Measurable A) (hz : Measurable z) :
    Measurable (fun ω => overwriteT (u ω) (A ω) (z ω)) :=
  (flip_meas n m).comp (meas hu ((flip_meas m n).comp ha) hz)

end RegularCapacity.Replacement
end
