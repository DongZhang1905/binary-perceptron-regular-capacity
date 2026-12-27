import RegularCapacity.Variation.Fan

/-!
# Uniform quadratic expansions under single-entry perturbations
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

/-- The two coefficients must work simultaneously for all replacement values.
The remainder can depend on them. All three arrays obey the same two estimates. -/
def Jet (N h B : ℝ) (x : Vec n) (X : E → ℝ → Vec n) : Prop :=
  ∃ U V : E → Vec n, Fan N B U ∧ Fan N B V ∧
    ∀ r : E → ℝ, (∀ e, |r e| ≤ 1) → ∃ W : E → Vec n, Fan N B W ∧
      ∀ e, X e (r e) = x + h • (r e • U e + h • ((r e)^2 • V e + h • W e))

theorem Jet.nonneg (hx : Jet N h B x X) : 0 ≤ B := by
  obtain ⟨_,_,hu,_⟩ := hx
  exact hu.nonneg

theorem Jet.mono (hx : Jet N h B x X) (hc : B ≤ C) : Jet N h C x X := by
  obtain ⟨U,V,hu,hv,hw⟩ := hx
  refine ⟨U,V,hu.mono hc,hv.mono hc,fun r hr => ?_⟩
  obtain ⟨W,hW,he⟩ := hw r hr
  exact ⟨W,hW.mono hc,he⟩

theorem Jet.const (hn : 0 ≤ N) (x : Vec n) : Jet N h 0 x (fun (_ : E) _ => x) :=
  ⟨_,_,Fan.zero hn le_rfl,Fan.zero hn le_rfl,fun _ _ =>
    ⟨_,Fan.zero hn le_rfl,by simp⟩⟩

theorem Jet.add (hx : Jet N h B x X) (hy : Jet N h C y Y) :
    Jet N h (2*B+2*C) (x+y) (fun e t => X e t + Y e t) := by
  obtain ⟨U,V,hu,hv,hw⟩ := hx
  obtain ⟨U',V',hu',hv',hw'⟩ := hy
  refine ⟨_,_,hu.add hu',hv.add hv',fun r hr => ?_⟩
  obtain ⟨W,hW,he⟩ := hw r hr
  obtain ⟨W',hW',he'⟩ := hw' r hr
  refine ⟨_,hW.add hW',fun e => ?_⟩
  dsimp only
  rw [he,he']
  simp only [smul_add]
  abel

theorem Jet.linear (hx : Jet N h B x X) {A : Matrix (Fin m) (Fin n) ℝ}
    (hk : 0 ≤ K) (ha : Bound A K) :
    Jet N h (K*B) (A *ᵥ x) (fun e t => A *ᵥ X e t) := by
  obtain ⟨U,V,hu,hv,hw⟩ := hx
  refine ⟨_,_,hu.linear hk ha,hv.linear hk ha,fun r hr => ?_⟩
  obtain ⟨W,hW,he⟩ := hw r hr
  exact ⟨_,hW.linear hk ha,fun e => by dsimp only; rw [he]; simp only [mulVec_add,mulVec_smul]⟩

theorem Jet.smul (hx : Jet N h B x X) (c : ℝ) :
    Jet N h (c^2*B) (c • x) (fun e t => c • X e t) := by
  have ha : Bound (Matrix.diagonal (fun _ : Fin n => c)) (c^2) := bound_diag (fun _ => le_rfl)
  have he (v : Vec n) : Matrix.diagonal (fun _ : Fin n => c) *ᵥ v = c • v := by
    ext i; rw [mulVec_diagonal]; rfl
  simpa only [he] using hx.linear (sq_nonneg _) ha

def tail (h : ℝ) (r : E → ℝ) (V W : E → Vec n) (e : E) : Vec n :=
  (r e)^2 • V e + h • W e

def changeAt (h : ℝ) (r : E → ℝ) (U V W : E → Vec n) (e : E) : Vec n :=
  r e • U e + h • tail h r V W e

theorem Fan.tail (hv : Fan N B V) (hw : Fan N B W) (hh : |h| ≤ 1) (hr : ∀ e, |r e| ≤ 1) :
    Fan N (4*B) (Variation.tail h r V W) := by
  have hs (e : E) : |(r e)^2| ≤ 1 := by
    rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hr e) 2
  exact ((hv.weight hs).add (hw.weight (r := fun _ => h) (fun _ => hh))).mono
    (by linarith only)

theorem Fan.changeAt (hu : Fan N B U) (hv : Fan N B V) (hw : Fan N B W)
    (hh : |h| ≤ 1) (hr : ∀ e, |r e| ≤ 1) :
    Fan N (10*B) (Variation.changeAt h r U V W) :=
  ((hu.weight hr).add ((hv.tail hw hh hr).weight (r := fun _ => h) (fun _ => hh))).mono
    (by linarith only)

end RegularCapacity.Variation
end

/-!
# Product rule for a matrix and a vector that depends on the same matrix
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

theorem Jet.single (hx : Jet N h B x X) (hh : |h| ≤ 1) (hm : 0 ≤ M) (hc : ∀ i, (x i)^2 ≤ M)
    (ι : E → Fin m) (j : E → Fin n)
    (hι : ∀ v : Vec m, ∑ e, (v (ι e))^2 ≤ N*energy v) :
    Jet N h (M+4*B) (0 : Vec m)
      (fun e t => Matrix.single (ι e) (j e) (h*t) *ᵥ X e t) := by
  obtain ⟨U,V,hu,hv,hw⟩ := hx
  have hb := hu.nonneg
  refine ⟨_,_,(inject hu.size hm hι (z := fun e => x (j e)) fun _ => hc _).mono
    (by linarith only [hb]),(inject hu.size hb hι (z := fun e => U e (j e))
      fun _ => hu.coord _ _).mono (by linarith only [hb,hm]),fun r hr => ?_⟩
  obtain ⟨W,hW,he⟩ := hw r hr
  have ht := hv.tail hW hh hr
  have hd := inject hu.size ht.nonneg hι (z := fun e => tail h r V W e (j e))
    (fun _ => ht.coord _ _)
  refine ⟨_,(hd.weight hr).mono (by linarith only [hm]),fun e => ?_⟩
  dsimp only
  rw [single_mulVec,he]
  change Pi.single (ι e) _ = _
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Pi.zero_apply,tail]
  split <;> ring

def matBudget (K M B : ℝ) := 2*(K*B)+2*(M+4*B)

theorem Jet.action (hx : Jet N h B x X) {A : Matrix (Fin m) (Fin n) ℝ}
    (hk : 0 ≤ K) (ha : Bound A K) (hh : |h| ≤ 1) (hm : 0 ≤ M) (hc : ∀ i, (x i)^2 ≤ M)
    (ι : E → Fin m) (j : E → Fin n) (hι : ∀ v : Vec m, ∑ e, (v (ι e))^2 ≤ N*energy v) :
    Jet N h (matBudget K M B) (A *ᵥ x)
      (fun e t => (A + Matrix.single (ι e) (j e) (h*t)) *ᵥ X e t) := by
  simpa only [add_zero,add_mulVec,matBudget] using
    (hx.linear hk ha).add (hx.single hh hm hc ι j hι)

abbrev Slot (p q : ℕ) := Fin p × Fin q
abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ

def change (A : Mat p q) (h : ℝ) (e : Slot p q) (t : ℝ) :=
  A + Matrix.single e.1 e.2 (h*t)

theorem row_slots (hq : (q : ℝ) ≤ N) (v : Vec p) :
    ∑ e : Slot p q, (v e.1)^2 ≤ N*energy v := by
  simpa [Fintype.sum_prod_type,energy,← Finset.mul_sum] using
    mul_le_mul_of_nonneg_right hq (energy_nonneg v)

theorem col_slots (hp : (p : ℝ) ≤ N) (v : Vec q) :
    ∑ e : Slot p q, (v e.2)^2 ≤ N*energy v := by
  simpa [Fintype.sum_prod_type,energy] using
    mul_le_mul_of_nonneg_right hp (energy_nonneg v)

end RegularCapacity.Variation
end
