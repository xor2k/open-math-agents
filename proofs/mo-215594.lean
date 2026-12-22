import OMAStatements.S_mo_215594
import Mathlib

open Filter
open scoped Topology
open OMA.S_mo_215594

namespace OMA.Mo215594

private theorem toTendsto {ω : Ultrafilter ℕ} {a : ℕ → ℝ} {L : ℝ}
    (h : IsUltralim ω a L) : Tendsto a (ω : Filter ℕ) (𝓝 L) := by
  simpa only [Metric.tendsto_nhds, Real.dist_eq] using
    (show ∀ ε > 0, ∀ᶠ i in (ω : Filter ℕ), |a i - L| < ε from h)

private theorem realLimit (ω : Ultrafilter ℕ) (a : ℕ → ℝ)
    (lo hi : ℝ) (hl : ∀ i, lo ≤ a i) (hh : ∀ i, a i ≤ hi) :
    IsUltralim ω a (ultralimReal ω a) := by
  let S : Set ℝ := {t | {i | t ≤ a i} ∈ (ω : Filter ℕ)}
  have hlo : lo ∈ S := Filter.Eventually.of_forall hl
  have hb : BddAbove S := by
    refine ⟨hi, fun t ht => ?_⟩
    obtain ⟨i, hti⟩ := Filter.Eventually.exists
      (show ∀ᶠ i in (ω : Filter ℕ), t ≤ a i from ht)
    exact hti.trans (hh i)
  change IsUltralim ω a (sSup S)
  intro ε hε
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup ⟨lo, hlo⟩
    (show sSup S - ε < sSup S by linarith)
  have hu : ∀ᶠ i in (ω : Filter ℕ), a i < sSup S + ε := by
    have hn : sSup S + ε ∉ S := fun h => by
      have := le_csSup hb h
      linarith
    have hc := Ultrafilter.compl_mem_iff_notMem.mpr hn
    filter_upwards [hc] with i hi'
    exact lt_of_not_ge hi'
  filter_upwards [show ∀ᶠ i in (ω : Filter ℕ), t ≤ a i from ht, hu] with i hti hui
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

variable {M : ℕ → Type*} [∀ i, MetricSpace (M i)] {p : ∀ i, M i}
  {ω : Ultrafilter ℕ}

private noncomputable def sd (ω : Ultrafilter ℕ) (x y : BoundedSeq M p) : ℝ :=
  ultralimReal ω (fun i => dist (x.1 i) (y.1 i))

private theorem sdLimit (x y : BoundedSeq M p) :
    IsUltralim ω (fun i => dist (x.1 i) (y.1 i)) (sd ω x y) := by
  obtain ⟨A, hA⟩ := x.property
  obtain ⟨B, hB⟩ := y.property
  apply realLimit ω _ 0 (A + B) (fun _ => dist_nonneg)
  intro i
  calc
    _ ≤ dist (x.1 i) (p i) + dist (y.1 i) (p i) := dist_triangle_right ..
    _ ≤ _ := add_le_add (hA i) (hB i)

private theorem sdNonneg (x y : BoundedSeq M p) : 0 ≤ sd ω x y :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (toTendsto (sdLimit x y))
    (fun _ => dist_nonneg)

private theorem sdSelf (x : BoundedSeq M p) : sd ω x x = 0 := by
  have h := toTendsto (ω := ω) (sdLimit x x)
  simp only [dist_self] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private theorem sdSymm (x y : BoundedSeq M p) : sd ω x y = sd ω y x := by
  unfold sd
  congr 1
  funext i
  exact dist_comm ..

private theorem sdTriangle (x y z : BoundedSeq M p) :
    sd ω x z ≤ sd ω x y + sd ω y z :=
  le_of_tendsto_of_tendsto' (toTendsto (sdLimit x z))
    ((toTendsto (sdLimit x y)).add (toTendsto (sdLimit y z)))
    (fun _ => dist_triangle ..)

private theorem relZero {x y : BoundedSeq M p} :
    UltralimRel M p ω x y ↔ sd ω x y = 0 := by
  constructor
  · intro h
    exact tendsto_nhds_unique (toTendsto (sdLimit x y)) (toTendsto h)
  · intro h
    simpa only [UltralimRel, h] using (sdLimit (ω := ω) x y)

private theorem sdCongr {x y : BoundedSeq M p} (h : UltralimRel M p ω x y)
    (z : BoundedSeq M p) : sd ω x z = sd ω y z := by
  have hz := relZero.mp h
  have h₁ := sdTriangle (ω := ω) x y z
  have h₂ := sdTriangle (ω := ω) y x z
  rw [sdSymm y x, hz, zero_add] at h₂
  rw [hz, zero_add] at h₁
  exact le_antisymm h₁ h₂

private noncomputable def lifted (ω : Ultrafilter ℕ)
    (x y : UltralimSpace M p ω) : ℝ :=
  Quot.liftOn₂ x y (sd ω)
    (fun a b c h => by rw [sdSymm a b, sdSymm a c, sdCongr h a])
    (fun a b c h => sdCongr h c)

private theorem distMk (x y : BoundedSeq M p) :
    ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y) = sd ω x y := by
  change lifted ω (Quot.mk _ (Quot.out (Quot.mk _ x)))
      (Quot.mk _ (Quot.out (Quot.mk _ y))) = _
  rw [Quot.out_eq, Quot.out_eq]
  rfl

private theorem metric : IsMetricOn (ultralimDist M p ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with | mk x => rw [distMk]; exact sdSelf x
  · intro x y
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y => rw [distMk]; exact sdNonneg x y
  · intro x y
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y => simp only [distMk]; exact sdSymm x y
  · intro x y z
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y =>
        induction z using Quot.ind with
        | mk z => simp only [distMk]; exact sdTriangle x y z
  · intro x y
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y =>
        rw [distMk]
        exact fun h => Quot.sound (relZero.mpr h)

private def bp (p : ∀ i, M i) : BoundedSeq M p :=
  ⟨p, 0, fun i => (dist_self (p i)).le⟩

private theorem netApprox {ι : Type*} [Finite ι] (b : ι)
    (c : ι → BoundedSeq M p) (hbase : c b = bp p)
    {T δ : ℝ} (hδ : 0 < δ)
    (hnet : ∀ i x, dist x (p i) ≤ T → ∃ j, dist x ((c j).1 i) ≤ δ)
    {i : ℕ} (hi : ∀ j l, |sd ω (c j) (c l) - dist ((c j).1 i) ((c l).1 i)| < δ)
    {R ε : ℝ} (hRT : R ≤ T) (hε : 4 * δ ≤ ε) :
    ∃ f : M i → UltralimSpace M p ω,
      IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω) R ε f := by
  classical
  let d := ultralimDist M p ω
  let Q : ι → UltralimSpace M p ω := fun j => Quot.mk _ (c j)
  have hQ : Q b = ultralimBasepoint M p ω := by
    change Quot.mk _ (c b) = Quot.mk _ (bp p)
    rw [hbase]
  have hb (k : ℕ) : (c b).1 k = p k := by rw [hbase]; rfl
  have cmp (j l : ι) :
      |d (Q j) (Q l) - dist ((c j).1 i) ((c l).1 i)| < δ := by
    simpa only [d, Q, distMk] using hi j l
  let pick (x : M i) : ι :=
    if x = p i then b else
      if h : dist x (p i) ≤ T then (hnet i x h).choose else b
  have pickDist (x : M i) (hx : dist x (p i) ≤ T) :
      dist x ((c (pick x)).1 i) ≤ δ := by
    by_cases h : x = p i
    · simp [pick, h, hb, hδ.le]
    · simpa only [pick, if_neg h, dif_pos hx] using (hnet i x hx).choose_spec
  refine ⟨fun x => Q (pick x), ?_, ?_, ?_⟩
  · simpa only [pick, if_pos rfl] using hQ
  · intro x y hx hy
    have Hx := pickDist x (hx.trans hRT)
    have Hy := pickDist y (hy.trans hRT)
    have h₁ := abs_le.mp (abs_dist_sub_le ((c (pick x)).1 i) x ((c (pick y)).1 i))
    have h₂ := abs_le.mp (abs_dist_sub_le ((c (pick y)).1 i) y x)
    have h₃ := abs_lt.mp (cmp (pick x) (pick y))
    rw [dist_comm ((c (pick x)).1 i) x] at h₁
    rw [dist_comm ((c (pick y)).1 i) x, dist_comm ((c (pick y)).1 i) y,
      dist_comm y x] at h₂
    change |d (Q (pick x)) (Q (pick y)) - dist x y| ≤ ε
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.1, h₃.1], by linarith [h₁.2, h₂.2, h₃.2]⟩
  · intro q hq
    have htri := (metric (M := M) (p := p) (ω := ω)).2.2.2.1
    have hsym := (metric (M := M) (p := p) (ω := ω)).2.2.1
    let a := Quot.out q
    have ha : Quot.mk (UltralimRel M p ω) a = q := Quot.out_eq q
    have haq : sd ω a (c b) = d q (ultralimBasepoint M p ω) := by
      calc
        sd ω a (c b) = d (Quot.mk _ a) (Q b) := (distMk a (c b)).symm
        _ = _ := by rw [ha, hQ]
    have hrad : ∀ᶠ k in (ω : Filter ℕ), dist (a.1 k) (p k) ≤ T := by
      filter_upwards [sdLimit (ω := ω) a (c b) δ hδ] with k hk
      change |dist (a.1 k) ((c b).1 k) - sd ω a (c b)| < δ at hk
      rw [hb, haq] at hk
      have hh := (abs_lt.mp hk).2
      change d q (ultralimBasepoint M p ω) ≤ R - ε at hq
      linarith
    have hn : ∀ᶠ k in (ω : Filter ℕ), ∃ j, dist (a.1 k) ((c j).1 k) ≤ δ :=
      hrad.mono fun k hk => hnet k (a.1 k) hk
    obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp hn
    have hjd : d q (Q j) ≤ δ := by
      rw [← ha]
      change ultralimDist M p ω (Quot.mk _ a) (Quot.mk _ (c j)) ≤ δ
      rw [distMk]
      exact le_of_tendsto_of_tendsto (toTendsto (sdLimit a (c j))) tendsto_const_nhds hj
    have hjr : dist ((c j).1 i) (p i) ≤ R := by
      have h := htri (Q j) q (ultralimBasepoint M p ω)
      rw [hsym (Q j) q, ← hQ] at h
      have hc := (abs_lt.mp (cmp j b)).1
      rw [hb] at hc
      have hq' : d q (Q b) ≤ R - ε := by simpa only [hQ] using hq
      change d (Q j) (Q b) ≤ d q (Q j) + d q (Q b) at h
      linarith
    refine ⟨(c j).1 i, hjr, ?_⟩
    have H := pickDist ((c j).1 i) (hjr.trans hRT)
    have hc := (abs_lt.mp (cmp j (pick ((c j).1 i)))).2
    have ht := htri q (Q j) (Q (pick ((c j).1 i)))
    change d q (Q (pick ((c j).1 i))) ≤ ε
    change d q (Q (pick ((c j).1 i))) ≤
      d q (Q j) + d (Q j) (Q (pick ((c j).1 i))) at ht
    linarith

private theorem goodIndices (H : UniformlyTotallyBoundedBalls M p)
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∀ᶠ i in (ω : Filter ℕ), ∀ R ε : ℝ, R ≤ T → 4 * δ ≤ ε →
      ∃ f : M i → UltralimSpace M p ω,
        IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω) R ε f := by
  classical
  obtain ⟨N, hN⟩ := H T hT δ hδ
  choose centers hbounded hcover using hN
  let c : Option (Fin N) → BoundedSeq M p
    | none => bp p
    | some j => ⟨fun i => centers i j, T, fun i => hbounded i j⟩
  have hn : ∀ i x, dist x (p i) ≤ T → ∃ j, dist x ((c j).1 i) ≤ δ := by
    intro i x hx
    obtain ⟨j, hj⟩ := hcover i x hx
    exact ⟨some j, hj⟩
  have hc : ∀ᶠ i in (ω : Filter ℕ), ∀ j l,
      |sd ω (c j) (c l) - dist ((c j).1 i) ((c l).1 i)| < δ := by
    refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun l => ?_
    filter_upwards [sdLimit (ω := ω) (c j) (c l) δ hδ] with i hi
    change |dist ((c j).1 i) ((c l).1 i) - sd ω (c j) (c l)| < δ at hi
    rwa [abs_sub_comm]
  exact hc.mono fun _ hi _ _ hR hε => netApprox none c rfl hδ hn hi hR hε

private theorem thin {n : ℕ → ℕ}
    (hn : PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) n) :
    ∃ m : ℕ → ℕ,
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) m ∧
      Set.range m ∉ (ω : Filter ℕ) := by
  classical
  have hsub (b : ℕ) :
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω)
        (fun k => n (2 * k + b)) := by
    have hm : StrictMono (fun k : ℕ => 2 * k + b) := by
      intro a c hac
      change 2 * a + b < 2 * c + b
      omega
    refine ⟨hn.1.comp hm, ?_⟩
    intro R hR ε hε
    obtain ⟨K, hK⟩ := hn.2 R hR ε hε
    exact ⟨K, fun k hk => hK (2 * k + b) (by omega)⟩
  by_cases h : Set.range (fun k : ℕ => n (2 * k + 0)) ∈ (ω : Filter ℕ)
  · refine ⟨_, hsub 1, fun h' => ?_⟩
    obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Filter.Eventually.exists (Filter.inter_mem h h')
    have hab := hn.1.injective (ha.trans hb.symm)
    omega
  · exact ⟨_, hsub 0, h⟩

private theorem converges (hω : IsNonPrincipal ω) (H : UniformlyTotallyBoundedBalls M p) :
    ∃ n : ℕ → ℕ,
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) n ∧
      Set.range n ∉ (ω : Filter ℕ) := by
  classical
  let T (k : ℕ) : ℝ := k + 1
  let δ (k : ℕ) : ℝ := 1 / T k
  have hT (k : ℕ) : 0 < T k := by dsimp [T]; positivity
  have hδ (k : ℕ) : 0 < δ k := one_div_pos.mpr (hT k)
  have hle : (ω : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop, le_cofinite_iff_compl_singleton_mem]
    exact fun k => Ultrafilter.compl_mem_iff_notMem.mpr (hω k)
  let Good (k i : ℕ) := ∀ R ε : ℝ, R ≤ T k → 4 * δ k ≤ ε →
    ∃ f : M i → UltralimSpace M p ω,
      IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω) R ε f
  have hex (k b : ℕ) : ∃ i, b < i ∧ Good k i := by
    have hb : ∀ᶠ i in (ω : Filter ℕ), b < i := hle (eventually_gt_atTop b)
    exact (hb.and (goodIndices H (hT k) (hδ k))).exists
  let n : ℕ → ℕ := Nat.rec (hex 0 0).choose (fun k i => (hex (k + 1) i).choose)
  have hm : StrictMono n := strictMono_nat_of_lt_succ fun k => (hex (k + 1) (n k)).choose_spec.1
  have hg (k : ℕ) : Good k (n k) := by
    cases k with
    | zero => exact (hex 0 0).choose_spec.2
    | succ k => exact (hex (k + 1) (n k)).choose_spec.2
  apply thin (n := n)
  refine ⟨hm, ?_⟩
  intro R hR ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max R (4 / ε))
  refine ⟨K, fun k hk => ?_⟩
  have hKk : (K : ℝ) ≤ T k := by
    have hc : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [T]
    linarith
  apply hg k R ε
  · exact ((le_max_left _ _).trans hK.le).trans hKk
  · have Hε : 4 / ε ≤ T k := ((le_max_right _ _).trans hK.le).trans hKk
    have hp := (div_le_iff₀ hε).mp Hε
    rw [show 4 * δ k = 4 / T k by simp [δ, div_eq_mul_inv, mul_comm]]
    exact (div_le_iff₀ (hT k)).mpr (by simpa only [mul_comm] using hp)

end OMA.Mo215594

open OMA.Mo215594

theorem OMA.solution : type_of% @OMA.S_mo_215594.main := by
  intro M _ p ω hω H
  refine ⟨metric, ?_, converges hω H⟩
  intro x y
  rw [distMk]
  exact sdLimit x y
