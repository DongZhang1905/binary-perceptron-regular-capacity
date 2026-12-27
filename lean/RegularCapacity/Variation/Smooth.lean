import RegularCapacity.Variation.Jet

/-!
# The quadratic and cubic terms in a coordinatewise transformation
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

def sqBudget (M B : ℝ) :=
  M*B*B + (2*(M*(2*(10*B)+2*B)*(4*B))+2*(M*(10*B)*(10*B*(10*B))))

theorem cubic_expansion (g : ℝ → ℝ) (a b c x u v w t h : ℝ)
    : let z := t^2*v+h*w
      let d := t*u+h*z
      ∀ (_he : g (x+h*d) = g x + a*(h*d) + b*(h*d)^2 + c*(h*d)^3),
    g (x+h*d) - g x - a*(x+h*d-x) =
      h*(t*0+h*(t^2*(b*u*u)+h*(b*z*(d+t*u)+c*(d*d)*d))) := by
  intro z d he
  rw [he]
  simp only [d,z]
  ring

theorem Jet.remainder (hx : Jet N h B x X) (hh : |h| ≤ 1)
    {g : ℝ → ℝ} {a b : Vec n} (hm : 0 ≤ M) (hb : ∀ i, (b i)^2 ≤ M)
    (hg : ∀ i y, ∃ c : ℝ, c^2 ≤ M ∧ g (x i+y) =
      g (x i) + a i*y + b i*y^2 + c*y^3) :
    Jet N h (sqBudget M B) (0 : Vec n)
      (fun e t i => g (X e t i) - g (x i) - a i*(X e t i - x i)) := by
  obtain ⟨U,V,hu,hv,hw⟩ := hx
  have hn := hu.nonneg
  have hvv := hu.product hu (r := fun _ => b) hm (fun _ => hb)
  refine ⟨_,_,Fan.zero hu.size (by unfold sqBudget; positivity),hvv.mono
    (by unfold sqBudget; exact le_add_of_nonneg_right (by positivity)),fun r hr => ?_⟩
  obtain ⟨W,hW,he⟩ := hw r hr
  let D := changeAt h r U V W
  choose c hc hc' using fun (e : E) i => hg i (h*D e i)
  have hd := hu.changeAt hv hW hh hr
  have h₁ := (hv.tail hW hh hr).product (hd.add (hu.weight hr))
    (r := fun _ => b) hm (fun _ => hb)
  have h₂ := (hd.mul hd).product hd hm hc
  refine ⟨_,(h₁.add h₂).mono (le_add_of_nonneg_left (by positivity)),fun e => ?_⟩
  ext i
  dsimp only
  rw [he]
  simp only [D,changeAt,tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hc' ⊢
  rw [zero_add]
  exact cubic_expansion g (a i) (b i) (c e i) (x i) (U e i) (V e i) (W e i) (r e) h
    (hc' e i)

end RegularCapacity.Variation
end

/-!
# Smooth transformations with dimension-free derivative bounds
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

theorem Jet.offset (hx : Jet N h B x X) (v : Vec n) :
    Jet N h B (x+v) (fun e t => X e t+v) := by
  obtain ⟨U,V,hu,hv,hw⟩ := hx
  refine ⟨U,V,hu,hv,fun r hr => ?_⟩
  obtain ⟨W,hW,he⟩ := hw r hr
  exact ⟨W,hW,fun e => by dsimp only; rw [he]; abel⟩

theorem Jet.center (hx : Jet N h B x X) :
    Jet N h B (0 : Vec n) (fun e t => X e t-x) := by
  simpa only [← sub_eq_add_neg,sub_self] using hx.offset (-x)

theorem Jet.shift (hx : Jet N h B (0 : Vec n) X) (v : Vec n) :
    Jet N h B v (fun e t => X e t+v) := by simpa only [zero_add] using hx.offset v

structure Smooth (g : ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  expansion : ∀ x, ∃ a b : ℝ, a^2 ≤ M ∧ b^2 ≤ M ∧
    ∀ y, ∃ c : ℝ, c^2 ≤ M ∧ g (x+y) = g x + a*y + b*y^2 + c*y^3

def mapBudget (M B : ℝ) := 2*sqBudget M B + 2*(M*B)

theorem Jet.map (hx : Jet N h B x X) (hh : |h| ≤ 1)
    {g : ℝ → ℝ} (hg : Smooth g M) :
    Jet N h (mapBudget M B) (g ∘ x) (fun e t => g ∘ X e t) := by
  choose a b ha hb hc using fun i => hg.expansion (x i)
  have h₁ := hx.remainder hh hg.nonneg hb hc
  have h₂ := hx.center.linear hg.nonneg (bound_diag ha)
  rw [mulVec_zero] at h₂
  have h₃ := h₁.add h₂
  rw [zero_add] at h₃
  have he (e : E) (t : ℝ) :
      (fun i => g (X e t i) - g (x i) - a i*(X e t i - x i)) +
          Matrix.diagonal a *ᵥ (X e t-x) + (g ∘ x) = g ∘ X e t := by
    ext i
    simp only [Pi.add_apply,mulVec_diagonal,Pi.sub_apply,Function.comp_apply]
    ring
  simpa only [he,mapBudget] using h₃.shift (g ∘ x)

theorem Smooth.mono {g : ℝ → ℝ} (hg : Smooth g M) (hm : M ≤ K) :
    Smooth g K := by
  refine ⟨hg.nonneg.trans hm,fun x => ?_⟩
  obtain ⟨a,b,ha,hb,hc⟩ := hg.expansion x
  refine ⟨a,b,ha.trans hm,hb.trans hm,fun y => ?_⟩
  obtain ⟨c,h₁,h₂⟩ := hc y
  exact ⟨c,h₁.trans hm,h₂⟩

end RegularCapacity.Variation
end

/-!
# Mean square loss even when the unperturbed coordinates are unbounded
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

def project (q : ℕ) (x : Vec n) : Mat q n := Matrix.of fun _ j => x j / q

theorem project_apply (q : ℕ) (x y : Vec n) (i : Fin q) :
    (project q x *ᵥ y) i = (x ⬝ᵥ y) / q := by
  simp only [project,mulVec,dotProduct,of_apply,div_mul_eq_mul_div,Finset.sum_div]

theorem energy_repeat (c : ℝ) (q : ℕ) :
    energy (fun _ : Fin q => c) = q*c^2 := by simp [energy]

theorem project_bound (hq : 0 < (q : ℝ)) (hx : energy x ≤ K*q) :
    Bound (project q x) K := by
  intro y
  rw [show project q x *ᵥ y = fun _ => (x ⬝ᵥ y)/q from funext (project_apply _ _ _),
    energy_repeat,div_pow,mul_div_assoc',div_le_iff₀ (by positivity)]
  have ht := (sq_dot_le x y).trans (mul_le_mul_of_nonneg_right hx (energy_nonneg y))
  linarith only [mul_le_mul_of_nonneg_left ht hq.le]

theorem Jet.square (hx : Jet N h B x X) (hh : |h| ≤ 1) :
    Jet N h (sqBudget 1 B) (0 : Vec n) (fun e t i => (X e t i-x i)^2) := by
  have ht := hx.center.remainder hh (g := (·^2)) (a := fun _ => 0) (b := fun _ => 1)
    zero_le_one (by simp) (fun _ _ => ⟨0,by norm_num,by simp⟩)
  simpa only [Pi.zero_apply,Pi.sub_apply,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using ht

def spread (q : ℕ) (x : Vec n) : Vec q := fun _ => energy x / q

theorem spread_expansion (q : ℕ) (x y : Vec n) :
    project q (fun _ => 1) *ᵥ (fun i => (y i-x i)^2) +
      project q ((2 : ℝ) • x) *ᵥ (y-x) + spread q x = spread q y := by
  ext i
  simp only [Pi.add_apply,project_apply,spread,← add_div]
  congr 1
  simp only [energy,dotProduct,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

def meanBudget (M K B : ℝ) := 2*(M*sqBudget 1 B)+2*(4*K*B)

theorem Jet.spread (hx : Jet N h B x X) (hh : |h| ≤ 1) (hq : 0 < (q : ℝ))
    (hm : 0 ≤ M) (hn : (n : ℝ) ≤ M*q) (hk : 0 ≤ K) (hc : energy x ≤ K*q) :
    Jet N h (meanBudget M K B) (Variation.spread q x) (fun e t => Variation.spread q (X e t)) := by
  have h₁ := (hx.square hh).linear hm
    (project_bound (x := fun _ : Fin n => 1) hq (by simpa [energy] using hn))
  have h₂ := hx.center.linear (show 0 ≤ 4*K by positivity)
    (project_bound (x := (2:ℝ) • x) hq (by rw [energy_smul]; linarith only [hc]))
  have ht := h₁.add h₂
  simp only [mulVec_zero,zero_add] at ht
  simpa only [spread_expansion,meanBudget] using ht.shift (Variation.spread q x)

end RegularCapacity.Variation
end
