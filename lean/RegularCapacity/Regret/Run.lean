import RegularCapacity.Regret.Bounds

/-!
# A trajectory with the prescribed mesh, step size and number of rounds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regret

open MeasureTheory Filter Topology Set
open GridGame
open scoped Real
variable {n j k : ℕ} {α β γ K R D ε δ : ℝ}
  {x y z v w g p q : Fin n → ℝ} {C : Set (Fin n → ℝ)}
  {X G : ℕ → Fin n → ℝ}
open ScaleGame
variable {h b : ℝ}
variable {S W E G : Fin n → ℝ} {s w e u : ℕ → Fin n → ℝ}

def rounds (n : ℕ) (ε D : ℝ) := ⌈(radius n D)^2 * (Kmax n ε D)^2 / ε^2⌉₊
def nextScale (b ε D : ℝ) (S W E : Fin n → ℝ) :=
  clip ε D (S-rate n ε D • quant (tick n ε D) (b • slopes S W E))
def nextWeight (b ε D : ℝ) (S W E G : Fin n → ℝ) :=
  water (W-rate n ε D • quant (tick n ε D) (-costVector b S E G))

structure Run (j : ℕ) (b ε D : ℝ) (s w e u : ℕ → Fin n → ℝ) : Prop where
  initialScale : s 0 ∈ scales n ε D
  initialWeight : w 0 ∈ simplex n
  scale : ∀ k < j, s (k+1) = nextScale b ε D (s k) (w k) (e k)
  weight : ∀ k < j, w (k+1) = nextWeight b ε D (s k) (w k) (e k) (u k)

theorem valid (hp : Setting ε D h) (hn : 0 < n) (hr : Run j b ε D s w e u) (hk : k ≤ j) :
    s k ∈ scales n ε D ∧ w k ∈ simplex n := by
  cases k with
  | zero => exact ⟨hr.initialScale,hr.initialWeight⟩
  | succ k =>
    rw [hr.scale k hk,hr.weight k hk]
    exact ⟨(clip_projects (hp.small.trans hp.large) _).1,(water_projects hn _).1⟩

theorem planned (hp : Setting ε D h) (hn : 0 < n) :
    Schedule (rounds n ε D) (rate n ε D) (Kmax n ε D) (radius n D) ε := by
  have he := hp.pos
  have hD := zero_lt_one.trans_le hp.large
  have hK : 0 < Kmax n ε D := by unfold Kmax majorant;positivity
  have hR : 0 < radius n D := by unfold radius;positivity
  exact schedule he hK hR (Nat.le_ceil _)

theorem guarantees (hp : Setting ε D h) (hn : 0 < n) (hb : b ∈ Icc (0:ℝ) 2)
    (hr : Run (rounds n ε D) b ε D s w e u)
    (he : ∀ k < rounds n ε D, ∀ i, e k i ∈ Icc 0 (D^2))
    (hu : ∀ k < rounds n ε D, ∀ i, |u k i| ≤ 2) :
    Guarantee (scales n ε D) (rounds n ε D) ε s (fun k => b • slopes (s k) (w k) (e k)) ∧
    Guarantee (simplex n) (rounds n ε D) ε w (fun k => -costVector b (s k) (e k) (u k)) := by
  have hS := scales_side (n := n) (D := D) hp.pos.le
  have hW := simplex_side (n := n) hp.large
  constructor
  · apply total (planned hp hn) (fun z hz => diameter hS hr.initialScale hz hp.large)
    intro k hk
    obtain ⟨hs,hw⟩ := valid hp hn hr hk.le
    rw [hr.scale k hk]
    exact update hp hn hS hs (bound_down hp hb hs hw (he k hk))
      (clip_projects (hp.small.trans hp.large) _)
  · apply total (planned hp hn) (fun z hz => diameter hW hr.initialWeight hz hp.large)
    intro k hk
    obtain ⟨hs,_⟩ := valid hp hn hr hk.le
    rw [hr.weight k hk]
    exact update hp hn hW (valid hp hn hr hk.le).2 (bound_up hp hb hs (he k hk) (hu k hk))
      (water_projects hn _)

end RegularCapacity.Regret
end

/-!
# The two linear optimizations are the only inputs to the projected algorithm
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regret

open MeasureTheory Filter Topology Set
open GridGame
open scoped Real
variable {n j k : ℕ} {α β γ K R D ε δ : ℝ}
  {x y z v w g p q : Fin n → ℝ} {C : Set (Fin n → ℝ)}
  {X G : ℕ → Fin n → ℝ}
open ScaleGame
variable {h b : ℝ}
variable {S W E G : Fin n → ℝ} {s w e u : ℕ → Fin n → ℝ}

open Mesh Truncated
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ladder n (Lp ℝ 2 μ)} {t : ℕ → ℝ} {Z : Lp ℝ 2 μ} {L : ℝ}
  {T : Set (Fin n → ℝ)}

/-- The row cost is minimized with the linear weights. The column output
is a support maximizer to tolerance, with one nearby feasible vector. -/
structure Programs (t : ℕ → ℝ) (T : Set (Fin n → ℝ)) (ε : ℝ) (S W E G : Fin n → ℝ) : Prop where
  feasible : E ∈ T
  minimum : ∀ E' ∈ T, weights S W ⬝ᵥ E ≤ weights S W ⬝ᵥ E'
  column : Column t ε W G
  size : ∀ i, |G i| ≤ 2

theorem reports (hel : ε ∈ Ioc (0:ℝ) 1) (hD : 1 ≤ D) (hn : 0 < n)
    (hb : b ∈ Icc (0:ℝ) 2) (hd : Components F Z L D)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ ε^4/(16*(4*n+3)*D^3))
    (hT : Controlled F Z L D δ T)
    (hr : Run (rounds n ε D) b ε D s w e u)
    (hc : ∀ k < rounds n ε D, Programs t T ε (s k) (w k) (e k) (u k)) :
    Reports F t Z (rounds n ε D) b L ε D (mix ε D) s w e u := by
  have hp := setting hel hD
  have he : ∀ k < rounds n ε D, ∀ i, e k i ∈ Icc 0 (D^2) :=
    fun k hk => hT.bounds _ (hc k hk).feasible
  obtain ⟨h1,h2⟩ := guarantees hp hn hb hr he (fun k hk => (hc k hk).size)
  refine ⟨fun k hk => (valid hp hn hr hk.le).1,fun k hk => (valid hp hn hr hk.le).2,?_,
    fun k hk => (hc k hk).column,h1,h2⟩
  intro k hk
  obtain ⟨hs,hw⟩ := valid hp hn hr hk.le
  exact transfer F hp hd hs hw hδ (chosen_delta hD hδ') hT
    (hc k hk).feasible (hc k hk).minimum

theorem precise (ht : Times n t) (hel : ε ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 2) (hL : 0 ≤ L) (hz : ‖Z‖ ≤ 3)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ ε^4/(16*(4*n+3)*(L+3)^3))
    (hT : Controlled F Z L (L+3) δ T)
    (hr : Run (rounds n ε (L+3)) b ε (L+3) s w e u)
    (hc : ∀ k < rounds n ε (L+3), Programs t T ε (s k) (w k) (e k) (u k)) :
    |returned (rounds n ε (L+3)) b s w e u - Θ F t Z b L| ≤ 7*ε := by
  have hD : 1 ≤ L+3 := by linarith
  have hp := setting hel hD
  have hd := components F hL hz
  exact ScaleGame.error ht hb hL hp hd (planned hp ht.positive).iterations
    (reports hel hD ht.positive hb hd hδ hδ' hT hr hc)

end RegularCapacity.Regret
end
