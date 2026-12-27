import RegularCapacity.Variation.Smooth

/-!
# An aggregate error for all replacement values on one common matrix
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Variation

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout
open scoped Real
variable {E : Type} [Fintype E] {m n p q k : ℕ}
variable {N B C K M h : ℝ} {U V W : E → Vec n}
variable {x y : Vec n} {X Y : E → ℝ → Vec n} {r : E → ℝ}

def avg (x : Vec n) := (x ⬝ᵥ fun _ => 1) / n

theorem avg_repeat (c : ℝ) (hn : 0 < (n : ℝ)) : avg (fun _ : Fin n => c) = c := by
  simp only [avg,dotProduct,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn.ne'

theorem Fan.total {U : Slot p q → Vec q} (hu : Fan N B U) (hq : 0 < (q : ℝ)) :
    ∑ e, |avg (U e)| ≤ p + N*B := by
  simp only [avg,abs_div,abs_of_pos hq,← Finset.sum_div,div_le_iff₀ hq]
  have h₁ (z : ℝ) : |z| ≤ 1+z^2 := by
    nlinarith [sq_nonneg (|z|-1),sq_abs z]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    h₁ (U e ⬝ᵥ fun _ => 1))).trans ?_
  rw [Finset.sum_add_distrib,add_mul]
  have hh := hu.test (fun _ => 1)
  rw [energy_repeat,one_pow,mul_one] at hh
  simpa [Slot] using add_le_add (le_refl ((p:ℝ)*q)) hh

def Quadratic (D b : ℝ) (Y : E → ℝ → ℝ) : Prop :=
  ∃ u v : E → ℝ, ∀ r : E → ℝ, (∀ e, |r e| ≤ 1) →
    ∑ e, |Y e (r e) - (b + u e*r e + v e*(r e)^2)| ≤ D

theorem avg_taylor (x u v w : Vec n) (t h : ℝ) :
    avg (x+h • (t • u+h • (t^2 • v + h • w))) -
      (avg x + h*avg u*t + h^2*avg v*t^2) = h^3*avg w := by
  simp only [avg,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem Jet.quadratic {x : Vec q} {X : Slot p q → ℝ → Vec q}
    (hx : Jet N h B x X) (hq : 0 < (q : ℝ)) (hh : 0 ≤ h) :
    Quadratic (h^3*(p+N*B)) (avg x) (fun e t => avg (X e t)) := by
  obtain ⟨U,V,_,_,hw⟩ := hx
  refine ⟨fun e => h*avg (U e),fun e => h^2*avg (V e),fun r hr => ?_⟩
  obtain ⟨W,hW,he⟩ := hw r hr
  simp only [he,avg_taylor,abs_mul,abs_of_nonneg (pow_nonneg hh 3),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hW.total hq) (pow_nonneg hh _)

theorem Jet.scalar {b : ℝ} {Y : Slot p q → ℝ → ℝ}
    (hx : Jet N h B (fun _ : Fin q => b) (fun e t _ => Y e t))
    (hq : 0 < (q : ℝ)) (hh : 0 ≤ h) :
    Quadratic (h^3*(p+N*B)) b Y := by
  simpa only [avg_repeat _ hq] using hx.quadratic hq hh

end RegularCapacity.Variation
end

/-!
# Three measurable evaluations suffice for moment matching
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Variation

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout
open scoped Real
variable {E : Type} [Fintype E] {m n p q k : ℕ}
variable {N B C K M h : ℝ} {U V W : E → Vec n}
variable {x y : Vec n} {X Y : E → ℝ → Vec n} {r : E → ℝ}

def interp (a b c t : ℝ) := a + (b-c)/2*t + ((b+c)/2-a)*t^2

theorem interp_err (a b c z t u v : ℝ) (ht : |t| ≤ 1) :
    |z - interp a b c t| ≤ |z-(a+u*t+v*t^2)| + |b-(a+u*1+v*1^2)| +
      |c-(a+u*(-1)+v*(-1)^2)| := by
  have hs : |t^2| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h₁ : |(t+t^2)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le t (t^2),ht,hs]
  have h₂ : |(-t+t^2)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le (-t) (t^2),abs_neg t,ht,hs]
  have aux (x y s : ℝ) (h : |s| ≤ 1) : |x-s*y| ≤ |x|+|y| := by
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h
  rw [show z - interp a b c t = z-(a+u*t+v*t^2) -
      ((t+t^2)/2)*(b-(a+u*1+v*1^2)) - ((-t+t^2)/2)*(c-(a+u*(-1)+v*(-1)^2))
      by unfold interp; ring]
  exact (aux _ _ _ h₂).trans (add_le_add (aux _ _ _ h₁) le_rfl)

theorem Quadratic.replace {D b : ℝ} {Y : E → ℝ → ℝ}
    (hy : Quadratic D b Y) (hr : ∀ e, |r e| ≤ 1) :
    ∑ e, |Y e (r e) - interp b (Y e 1) (Y e (-1)) (r e)| ≤ 3*D := by
  obtain ⟨u,v,h⟩ := hy
  refine (Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    interp_err b (Y e 1) (Y e (-1)) (Y e (r e)) (r e) (u e) (v e) (hr e))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [h r hr,h (fun _ => 1) (by simp),h (fun _ => -1) (by simp)]

theorem interp_bound {a b c z : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hz : |z| ≤ 1) (t : ℝ) : |z - interp a b c t| ≤ 4*(1+t^2) := by
  have h₁ : |(b-c)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_sub b c,hb,hc]
  have h₂ : |(b+c)/2-a| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le b c,ha,hb,hc]
  refine (abs_sub _ _).trans ((add_le_add hz
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
  nlinarith only [ha,mul_le_mul_of_nonneg_right h₁ (abs_nonneg t),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg t),sq_nonneg (|t|-1),sq_abs t,sq_nonneg t]

end RegularCapacity.Variation
end
