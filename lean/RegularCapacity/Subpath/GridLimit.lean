import RegularCapacity.Subpath.Mesh

/-!
# Passing the cellwise bounds to arbitrary intervals before differentiation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Subpath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Retiming
open Sampling (Uniform)
open Panel (edge)
open ScalarClock (timeMeasure)
variable {L : ℝ → Law} {m : ℝ → ℝ} {P Q : Path} {s t c δ : ℝ} {n k i j : ℕ}
open Slack (tail tail_drop tail_continuous tail_deriv_ae)
variable {x y : ℝ} {F : ℕ → Path} {d : ℕ → ℝ} {N : ℕ → ℕ}

theorem around (hd : Uniform δ n) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ i : Fin n, t ∈ Panel.cell δ i ∧
      dist (edge δ i) t ≤ δ ∧ dist (edge δ (i.val+1)) t ≤ δ := by
  obtain ⟨i,hi⟩ := Panel.piece hd ⟨ht.1,ht.2.le⟩
  refine ⟨i,hi,?_,?_⟩
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hi.1.le),neg_sub]
    exact (sub_le_sub hi.2 le_rfl).trans_eq (Panel.length hd _)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hi.2)]
  exact (sub_le_sub le_rfl hi.1.le).trans_eq (Panel.length hd _)

theorem approx {a : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, dist (a n) t ≤ d n) : Tendsto a atTop (𝓝 t) :=
  tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hd (fun _ => dist_nonneg) h)

theorem slope_limit (hi : Integrable m timeMeasure) {a : ℕ → ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : Tendsto a atTop (𝓝 t)) (hb : ∀ n, a n ∈ Icc (0:ℝ) 1) (c : ℝ) :
    Tendsto (fun n => slope m c (a n)) atTop (𝓝 (slope m c t)) := by
  have he := (tail_continuous (interval hi) t ht).tendsto.comp
    (tendsto_inf.mpr ⟨ha,tendsto_principal.mpr (Eventually.of_forall hb)⟩)
  exact (he.const_mul _).add (ha.const_mul _)

theorem spend_upper (hc : Converges F Q) (hs : 0 ≤ s) (ht : t ≤ 1) :
    Upper (fun k => spent (F k) s t) (spent Q s t) := by
  have he := hc.weak.upper (measurableSet_Ioc (a := s) (b := t))
  rw [Columns.time,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hs ht)] at he
  exact he

theorem converge (hd : ∀ n, Uniform (d n) (N n)) (hl : Tendsto d atTop (𝓝 0))
    (hc : Converges F Q) (hi : Integrable m timeMeasure)
    (hh : ∀ n, ∀ l < N n, blocks (d n) m l ^ 2 ≤
      spent (F n) (edge (d n) l) (edge (d n) (l+1))) :
    ∀ᵐ t ∂timeMeasure, m t ^ 2 ≤ Q.h t ^ 2 := by
  apply recover hi
  intro s t hs ht hst c
  choose i hi' _ h₁ using fun n => around (hd n) hs
  choose j hj h₂ _ using fun n => around (hd n) ht
  let a n := edge (d n) ((i n).val+1)
  let b n := edge (d n) (j n)
  have ha : Tendsto a atTop (𝓝 s) := approx hl h₁
  have hb : Tendsto b atTop (𝓝 t) := approx hl h₂
  have ha' n : a n ∈ Icc (0:ℝ) 1 := (hd n).range (i n).isLt
  have hb' n : b n ∈ Icc (0:ℝ) 1 := (hd n).range (j n).isLt.le
  have hx := (slope_limit hi (Ioo_subset_Icc_self hs) ha ha' c).sub
    (slope_limit hi (Ioo_subset_Icc_self ht) hb hb' c)
  rw [slope_diff hi hs.1.le hst.le ht.2.le] at hx
  by_contra! hu
  obtain ⟨r,hr,hr'⟩ := exists_between hu
  obtain ⟨n,hn,hw,he⟩ := ((hx.eventually (lt_mem_nhds hr')).and
    (((spend_upper hc hs.1.le ht.2.le) _ hr).and (ha.eventually_lt hb hst))).exists
  have hij : (i n).val+1 ≤ (j n).val :=
    le_of_not_gt (fun h => he.not_ge (Panel.ordered (hd n).1.le h.le))
  have hsum := sum (hd n) hi (hh n) hij (j n).isLt.le c
  have hm : spent (F n) (a n) (b n) ≤ spent (F n) s t :=
    setIntegral_mono_set ((F n).integrable_sq s t) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc (hi' n).2 (hj n).1.le))
  change r < slope m c (a n) - slope m c (b n) at hn
  rw [slope_diff hi (ha' n).1 he.le (hb' n).2] at hn
  exact hn.not_ge (hsum.trans (hm.trans hw.le))

end RegularCapacity.Subpath
end

/-!
# Recovering the entire prescribed curve together with a dominating affinity
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Subpath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Retiming
open Sampling (Uniform)
open Panel (edge)
open ScalarClock (timeMeasure)
variable {L : ℝ → Law} {m : ℝ → ℝ} {P Q : Path} {s t c δ : ℝ} {n k i j : ℕ}
open Slack (tail tail_drop tail_continuous tail_deriv_ae)
variable {x y : ℝ} {F : ℕ → Path} {d : ℕ → ℝ} {N : ℕ → ℕ}

theorem Curve.modulus (h : Curve L m) {φ : ℝ → ℝ} (hφ : Pulse.Test φ)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |(L s).eval φ - (L t).eval φ| ≤ √|s-t| := by
  have hh (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x < y) :
      |(L x).eval φ - (L y).eval φ| ≤ √(y-x) := by
    obtain ⟨_,hρ,hp⟩ := (h.transition x y hx.1 hxy hy.2).2
    have he := Panel.law_bound (Mesh.plan_joint hp) hφ
    rwa [h.moment x hx,h.moment y hy] at he
  rcases lt_trichotomy s t with hst|hst|hst
  · rw [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr hst.le)]
    exact hh _ _ hs ht hst
  · simp [hst]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst.le)]
  exact hh _ _ ht hs hst

theorem Curve.estimate (h : Curve L m) (hd : Uniform δ n)
    (hp : Mesh.Through n (edge δ) (L ∘ edge δ) P)
    (ht : t ∈ Icc (0:ℝ) 1) {φ : ℝ → ℝ} (hφ : Pulse.Test φ) :
    |(P.state t).eval φ - (L t).eval φ| ≤ √δ + √δ := by
  obtain ⟨i,hi,hx⟩ := Panel.short hd ht
  have he : P.state (edge δ i) = L (edge δ i) := hp.2 i hi
  have hi' : edge δ i ∈ Icc (0:ℝ) 1 := hd.range hi
  have hh := Panel.close hp.1 hφ ht hi'
  rw [he] at hh
  have hz := h.modulus hφ ht hi'
  rw [abs_sub_comm ((L t).eval φ)] at hz
  exact (abs_sub_le _ ((L (edge δ i)).eval φ) _).trans
    (add_le_add (hh.trans (Real.sqrt_le_sqrt hx)) (hz.trans (Real.sqrt_le_sqrt hx)))

theorem Curve.identify (h : Curve L m) (hd : ∀ n, Uniform (d n) (N n))
    (hl : Tendsto d atTop (𝓝 0)) (hc : Converges F Q)
    (hp : ∀ n, Mesh.Through (N n) (edge (d n)) (L ∘ edge (d n)) (F n))
    (ht : t ∈ Icc (0:ℝ) 1) : Q.state t = L t := by
  have he : Tendsto (fun n => ((F n).state t).prob) atTop (𝓝 (L t).prob) := by
    apply Weave.weak
    intro φ hφ
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz : Tendsto (fun n => √(d n)+√(d n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,add_zero] using hl.sqrt.add hl.sqrt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => dist_nonneg)
    intro n
    simp only [Real.dist_eq]
    exact h.estimate (hd n) (hp n) ht hφ
  have hu := tendsto_nhds_unique (Weave.weak (F := fun n => (F n).state t)
    (M := Q.state t) (fun φ hφ => hc.state t ht φ hφ.cont)) he
  have hv : (Q.state t).μ = (L t).μ := congrArg Subtype.val hu
  exact Mesh.law_eq fun f _ => by rw [Law.eval,Law.eval,hv]

theorem Curve.realize (h : Curve L m) :
    ∃ P : Path, Full P ∧ (∀ t ∈ Icc (0:ℝ) 1, P.state t = L t) ∧
      ∀ᵐ t ∂timeMeasure, m t ^ 2 ≤ P.h t ^ 2 := by
  choose N d hd hb using fun n => Weave.fine (Slide.fraction_pos n)
  have hl : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto Slide.fraction atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n => (hd n).1.le) hb
  choose F hp hh using fun n => (h.chain (hd n)).interpolate
  obtain ⟨r,Q,hr,hc⟩ := Columns.sequential F fun n => (hp n).1
  have hs := hl.comp hr.tendsto_atTop
  refine ⟨Q,hc.full (fun n => (hp (r n)).1),fun t ht => ?_,?_⟩
  · exact h.identify (fun n => hd (r n)) hs hc (fun n => hp (r n)) ht
  exact converge (fun n => hd (r n)) hs hc h.int (fun n => hh (r n))

end RegularCapacity.Subpath
end
