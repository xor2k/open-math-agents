import OMAStatements.S_mo_444535
import Mathlib

namespace OMA.S_mo_444535.SolutionHelper

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

private abbrev X := (square : Type)
private abbrev P := X × X

private lemma zero_mem : (0 : Point) ∈ square := by
  intro i
  simp

private def origin : X := ⟨0, zero_mem⟩

private lemma compact_square : IsCompact square := by
  have he : square = (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
      (Set.pi univ fun _ => Icc (0 : ℝ) 1) := by
    ext x
    simp only [square, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
    rfl
  rw [he]
  exact (PiLp.homeomorph 2 _).isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)

private instance : CompactSpace X := isCompact_iff_compactSpace.mp compact_square
private instance : Nonempty X := ⟨origin⟩

private lemma convex_square : Convex ℝ square := by
  intro x hx y hy a b ha hb hab i
  change a * x i + b * y i ∈ Icc (0 : ℝ) 1
  exact (convex_Icc 0 1) (hx i) (hy i) ha hb hab

private lemma norm_bound (x : X) : ‖(x : Point)‖ ≤ 2 := by
  have hc (i : Fin 2) := x.property i
  have hn := norm_nonneg (x : Point)
  have he := EuclideanSpace.real_norm_sq_eq (x : Point)
  rw [Fin.sum_univ_two] at he
  have h0 := mul_le_mul (hc 0).2 (hc 0).2 (hc 0).1 (by norm_num : (0 : ℝ) ≤ 1)
  have h1 := mul_le_mul (hc 1).2 (hc 1).2 (hc 1).1 (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [hc 0, hc 1]

private noncomputable def ip (x y : X) : ℝ := inner ℝ (y : Point) (x : Point)

private lemma ip_comm (x y : X) : ip x y = ip y x := real_inner_comm _ _

private lemma ip_cont : Continuous (fun p : P => ip p.1 p.2) := by
  unfold ip
  fun_prop

private lemma ip_lip (x z y : X) : |ip x y - ip z y| ≤ 2 * dist x z := by
  unfold ip
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_bound y) (norm_nonneg _))

private abbrev B := X →ᵇ ℝ

private def candidates : Set B := {u | u origin = 0 ∧ LipschitzWith 2 u}

private lemma dist_two (u : B) (h : u ∈ candidates) (x z : X) :
    dist (u x) (u z) ≤ 2 * dist x z := by
  simpa using h.2.dist_le_mul x z

private lemma candidates_compact : IsCompact candidates := by
  refine BoundedContinuousFunction.arzela_ascoli₂ (Icc (-4 : ℝ) 4) isCompact_Icc _ ?_ ?_ ?_
  · have he (x : X) : Continuous (fun u : B => u x) := (show LipschitzWith 1 (fun u : B => u x) from
        lipschitzWith_iff_dist_le_mul.mpr fun _ _ => by
          simpa using BoundedContinuousFunction.dist_coe_le_dist x).continuous
    have hh : candidates = {u : B | u origin = 0} ∩
        ⋂ x : X, ⋂ z : X, {u : B | dist (u x) (u z) ≤ 2 * dist x z} := by
      ext u
      simp only [candidates, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact and_congr_right (fun _ => by
        rw [lipschitzWith_iff_dist_le_mul]
        norm_num)
    rw [hh]
    exact (isClosed_eq (he _) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun z =>
        isClosed_le ((he x).dist (he z)) continuous_const)
  · intro u x hu
    have h := dist_two u hu x origin
    rw [hu.1, Real.dist_eq, sub_zero] at h
    have hx : dist x origin ≤ 2 := by
      change dist (x : Point) 0 ≤ 2
      simpa [dist_eq_norm] using norm_bound x
    exact abs_le.mp (by linarith : |u x| ≤ 4)
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    intro z hz u
    apply (dist_two u u.property _ _).trans_lt
    rw [dist_comm x z]
    linarith

private lemma candidates_nonempty : candidates.Nonempty :=
  ⟨BoundedContinuousFunction.const X 0, rfl, (LipschitzWith.const _).weaken (by norm_num)⟩


private noncomputable def dualRaw (u : B) (y : X) : ℝ :=
  sSup (range fun x : X => ip x y - u x)

private lemma dualRaw_spec (u : B) (y : X) :
    (∀ x : X, ip x y - u x ≤ dualRaw u y) ∧
      ∃ x : X, ip x y - u x = dualRaw u y := by
  have hc : Continuous (fun x : X => ip x y - u x) :=
    (ip_cont.comp (continuous_id.prodMk continuous_const)).sub u.continuous
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have h x' := hx (mem_univ x')
  have he : dualRaw u y = ip x y - u x := by
    exact (show IsGreatest (range fun x' : X => ip x' y - u x') (ip x y - u x) from
      ⟨mem_range_self x, by rintro _ ⟨z, rfl⟩; exact h z⟩).csSup_eq
  exact ⟨fun z => he ▸ h z, x, he.symm⟩

private lemma dualRaw_lip (u : B) : LipschitzWith 2 (dualRaw u) := by
  have h (y z : X) : dualRaw u y - dualRaw u z ≤ 2 * dist y z := by
    obtain ⟨x, hx⟩ := (dualRaw_spec u y).2
    have hz := (dualRaw_spec u z).1 x
    have hi := (abs_le.mp (ip_lip y z x)).2
    rw [ip_comm y x, ip_comm z x] at hi
    linarith
  refine lipschitzWith_iff_dist_le_mul.mpr fun y z => ?_
  rw [Real.dist_eq]
  apply abs_le.mpr
  simpa only [NNReal.coe_ofNat, dist_comm z y] using
    (show -(2 * dist y z) ≤ dualRaw u y - dualRaw u z ∧
        dualRaw u y - dualRaw u z ≤ 2 * dist y z from
      ⟨by linarith [h z y, dist_comm z y], h y z⟩)

private noncomputable def dual (u : B) : B :=
  BoundedContinuousFunction.mkOfCompact ⟨dualRaw u, (dualRaw_lip u).continuous⟩

private lemma dual_ge (u : B) (x y : X) : ip x y - u x ≤ dual u y :=
  (dualRaw_spec u y).1 x

private lemma dual_attains (u : B) (y : X) : ∃ x : X, ip x y - u x = dual u y :=
  (dualRaw_spec u y).2

private lemma dual_dist (u v : B) : dist (dual u) (dual v) ≤ dist u v := by
  have h (u v : B) (y : X) : dual u y - dual v y ≤ dist u v := by
    obtain ⟨x, hx⟩ := dual_attains u y
    have hy := dual_ge v x y
    have hb := BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) x
    rw [Real.dist_eq, abs_le] at hb
    linarith [hb.1]
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun y => ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [h v u y, dist_comm v u], h u v y⟩

private lemma dual_dual_le (u : B) (x : X) : dual (dual u) x ≤ u x := by
  obtain ⟨y, hy⟩ := dual_attains (dual u) x
  have h := dual_ge u x y
  rw [ip_comm y x] at hy
  linarith

private noncomputable def potential (u : B) (x : Point) : ℝ := by
  classical
  exact if hx : x ∈ square then dual (dual u) ⟨x, hx⟩ - dual (dual u) origin else 0

private lemma potential_eval (u : B) (x : X) :
    potential u x = dual (dual u) x - dual (dual u) origin := by
  simp [potential, x.property]

private lemma supports_of_eq (u : B) (x y : X)
    (h : dual (dual u) x = ip x y - dual u y) : Supports (potential u) x y := by
  intro z hz
  let z' : X := ⟨z, hz⟩
  have hb := dual_ge (dual u) y z'
  rw [ip_comm y z'] at hb
  rw [potential_eval u x, show z = (z' : Point) from rfl, potential_eval u z',
    inner_sub_right, h]
  change ip x y - dual u y - dual (dual u) origin + (ip z' y - ip x y) ≤ _
  linarith

private lemma potential_valid (u : B) : IsSquarePotential (potential u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [origin] using potential_eval u origin
  · refine ⟨convex_square, ?_⟩
    intro x hx z hz a b ha hb hab
    let x' : X := ⟨x, hx⟩
    let z' : X := ⟨z, hz⟩
    let w : X := ⟨a • x + b • z, convex_square hx hz ha hb hab⟩
    obtain ⟨y, hy⟩ := dual_attains (dual u) w
    have hx' := dual_ge (dual u) y x'
    have hz' := dual_ge (dual u) y z'
    have he : ip y w = a * ip y x' + b * ip y z' := by
      unfold ip
      change inner ℝ (a • x + b • z) _ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    change potential u (w : Point) ≤ a * potential u (x' : Point) + b * potential u (z' : Point)
    rw [potential_eval, potential_eval, potential_eval]
    rw [he] at hy
    nlinarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hz' hb,
      congrArg (fun r : ℝ => r * dual u y) hab,
      congrArg (fun r : ℝ => r * dual (dual u) origin) hab]
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : X => potential u x)
    simp_rw [potential_eval]
    exact (dual (dual u)).continuous.sub continuous_const
  · intro x hx
    let x' : X := ⟨x, hx⟩
    obtain ⟨y, hy⟩ := dual_attains (dual u) x'
    exact ⟨y, y.property, supports_of_eq u x' y (by simpa only [ip_comm y x'] using hy.symm)⟩
  · intro y hy
    let y' : X := ⟨y, hy⟩
    obtain ⟨x, hx⟩ := dual_attains u y'
    refine ⟨x, x.property, supports_of_eq u x y' ?_⟩
    have h₁ := dual_dual_le u x
    have h₂ := dual_ge (dual u) y' x
    rw [ip_comm y' x] at h₂
    linarith

private noncomputable def gap (u : B) : P →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => u p.1 + dual u p.2 - ip p.1 p.2,
      ((u.continuous.comp continuous_fst).add
        ((dual u).continuous.comp continuous_snd)).sub ip_cont⟩

private lemma gap_nonneg (u : B) (p : P) : 0 ≤ gap u p := by
  change 0 ≤ u p.1 + dual u p.2 - ip p.1 p.2
  linarith [dual_ge u p.1 p.2]

private lemma potential_represents (π : Plan) (u : B)
    (h : ∀ᵐ p ∂π.toMeasure, gap u p = 0) : RepresentsPlan (potential u) π := by
  filter_upwards [h] with p hp
  change u p.1 + dual u p.2 - ip p.1 p.2 = 0 at hp
  apply supports_of_eq
  have h₁ := dual_dual_le u p.1
  have h₂ := dual_ge (dual u) p.2 p.1
  rw [ip_comm p.2 p.1] at h₂
  linarith

private lemma gap_dist (u v : B) (p : P) : |gap u p - gap v p| ≤ 2 * dist u v := by
  have h₁ := BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) p.1
  have h₂ := (BoundedContinuousFunction.dist_coe_le_dist (f := dual u) (g := dual v)
    p.2).trans (dual_dist u v)
  rw [Real.dist_eq, abs_le] at h₁ h₂
  change |(u p.1 + dual u p.2 - ip p.1 p.2) - (v p.1 + dual v p.2 - ip p.1 p.2)| ≤ _
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma potential_dist (u v : B) (x : X) :
    |potential u x - potential v x| ≤ 2 * dist u v := by
  simp_rw [potential_eval]
  have h (z : X) := (BoundedContinuousFunction.dist_coe_le_dist
    (f := dual (dual u)) (g := dual (dual v)) z).trans
      ((dual_dist (dual u) (dual v)).trans (dual_dist u v))
  simp only [Real.dist_eq, abs_le] at h ⊢
  constructor <;> linarith [(h x).1, (h x).2, (h origin).1, (h origin).2]

private noncomputable def cost (p : P) : ℝ :=
  ‖(p.1 : Point) - (p.2 : Point)‖ ^ 2

private lemma cost_cont : Continuous cost := by
  unfold cost
  fun_prop

private def CycleOK (s : Set P) : Prop :=
  ∀ (n : ℕ) (q : Fin n → P), (∀ i, q i ∈ s) →
    ∀ e : Equiv.Perm (Fin n),
      ∑ i, cost (q i) ≤ ∑ i, cost ((q (e i)).1, (q i).2)

private lemma cycle_inner {s : Set P} (hs : CycleOK s) {n : ℕ}
    (q : Fin n → s) (e : Equiv.Perm (Fin n)) :
    ∑ i, (ip (q (e i)).1.1 (q i).1.2 - ip (q i).1.1 (q i).1.2) ≤ 0 := by
  have h := hs n (fun i => (q i : P)) (fun i => (q i).property) e
  have key (x y : X) : cost (x, y) =
      ‖(x : Point)‖ ^ 2 - 2 * ip x y + ‖(y : Point)‖ ^ 2 := by
    simp only [cost, norm_sub_sq_real, ip, real_inner_comm (x : Point) (y : Point)]
  have hc (p : P) : cost p =
      ‖(p.1 : Point)‖ ^ 2 - 2 * ip p.1 p.2 + ‖(p.2 : Point)‖ ^ 2 := key p.1 p.2
  simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have he := Equiv.sum_comp e (fun i => ‖((q i).1.1 : Point)‖ ^ 2)
  rw [he] at h
  rw [Finset.sum_sub_distrib]
  linarith

private noncomputable def step (p : P) (x : X) : ℝ := ip x p.2 - ip p.1 p.2

private noncomputable def walk {s : Set P} {n : ℕ} (q : Fin (n + 1) → s) (x : X) : ℝ :=
  (∑ i : Fin n, step (q i.castSucc) (q i.succ).1.1) + step (q (Fin.last n)) x

private lemma walk_closed {s : Set P} (hs : CycleOK s) {n : ℕ} (q : Fin (n + 1) → s) :
    walk q (q 0).1.1 ≤ 0 := by
  have h := cycle_inner hs q (finRotate (n + 1))
  rw [Fin.sum_univ_castSucc, finRotate_last] at h
  have he (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  simpa only [walk, step, he] using h

private lemma walk_snoc {s : Set P} {n : ℕ} (q : Fin (n + 1) → s) (p : s) (x : X) :
    walk (Fin.snoc q p) x = walk q p.1.1 + step p x := by
  unfold walk
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.succ_last, Fin.snoc_last]

private def scores {s : Set P} (base : s) (x : X) : Set ℝ :=
  {r | ∃ (n : ℕ) (q : Fin (n + 1) → s), q 0 = base ∧ r = walk q x}

private lemma scores_nonempty {s : Set P} (base : s) (x : X) : (scores base x).Nonempty :=
  ⟨_, 0, fun _ => base, rfl, rfl⟩

private lemma scores_bdd {s : Set P} (hs : CycleOK s) (base : s) (x : X) :
    BddAbove (scores base x) := by
  refine ⟨2 * dist x base.1.1, ?_⟩
  rintro r ⟨n, q, hq, rfl⟩
  have hc := walk_closed hs q
  rw [hq] at hc
  have hd := (abs_le.mp (ip_lip x base.1.1 (q (Fin.last n)).1.2)).2
  simp only [walk, step] at hc ⊢
  linarith

private noncomputable def pathValue {s : Set P} (base : s) (x : X) : ℝ :=
  sSup (scores base x)

private lemma path_le {s : Set P} (hs : CycleOK s) (base : s) {n : ℕ}
    (q : Fin (n + 1) → s) (hq : q 0 = base) (x : X) : walk q x ≤ pathValue base x :=
  le_csSup (scores_bdd hs base x) ⟨n, q, hq, rfl⟩

private lemma path_lip {s : Set P} (hs : CycleOK s) (base : s) :
    LipschitzWith 2 (pathValue base) := by
  have h (x z : X) : pathValue base x ≤ pathValue base z + 2 * dist x z := by
    apply csSup_le (scores_nonempty base x)
    rintro r ⟨n, q, hq, rfl⟩
    have hc := path_le hs base q hq z
    have hd := (abs_le.mp (ip_lip x z (q (Fin.last n)).1.2)).2
    simp only [walk, step] at hc ⊢
    linarith
  refine lipschitzWith_iff_dist_le_mul.mpr fun x z => ?_
  rw [Real.dist_eq, abs_le]
  push_cast
  constructor <;> linarith [h x z, h z x, dist_comm z x]

private lemma path_support {s : Set P} (hs : CycleOK s) (base p : s) (x : X) :
    pathValue base p.1.1 + step p x ≤ pathValue base x := by
  rw [← le_sub_iff_add_le]
  apply csSup_le (scores_nonempty base p.1.1)
  rintro r ⟨n, q, hq, rfl⟩
  have he : (Fin.snoc q p : Fin (n + 2) → s) 0 = base := by
    rw [Fin.snoc_apply_zero, hq]
  have h := path_le hs base (Fin.snoc q p) he x
  rw [walk_snoc] at h
  linarith

private lemma cycle_has_candidate (π : Plan) (hs : CycleOK π.toMeasure.support) :
    ∃ u ∈ candidates, ∀ᵐ p ∂π.toMeasure, gap u p = 0 := by
  have hae : ∀ᵐ p ∂π.toMeasure, p ∈ π.toMeasure.support := Measure.support_mem_ae
  obtain ⟨p₀, hp₀⟩ := hae.exists
  let base : π.toMeasure.support := ⟨p₀, hp₀⟩
  let u : B := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => pathValue base x - pathValue base origin,
      (path_lip hs base).continuous.sub continuous_const⟩
  have hu (x : X) : u x = pathValue base x - pathValue base origin := rfl
  refine ⟨u, ⟨by simp [hu], ?_⟩, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    simp only [hu, Real.dist_eq, sub_sub_sub_cancel_right]
    simpa only [Real.dist_eq] using (path_lip hs base).dist_le_mul x z
  · filter_upwards [hae] with p hp
    obtain ⟨x, hx⟩ := dual_attains u p.2
    have hc := path_support hs base (⟨p, hp⟩ : π.toMeasure.support) x
    change pathValue base p.1 + (ip x p.2 - ip p.1 p.2) ≤ pathValue base x at hc
    have hb := dual_ge u p.1 p.2
    change u p.1 + dual u p.2 - ip p.1 p.2 = 0
    rw [hu x] at hx
    rw [hu p.1] at hb ⊢
    linarith

private noncomputable def costBC : P →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨cost, cost_cont⟩

private noncomputable def costInt (μ : Measure P) : ℝ := ∫ p, costBC p ∂μ

private lemma costInt_add (μ ν : Measure P) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    costInt (μ + ν) = costInt μ + costInt ν :=
  integral_add_measure (costBC.integrable (μ := μ)) (costBC.integrable (μ := ν))

private lemma costInt_sum_smul {n : ℕ} (a : ℝ≥0∞) (ν : Fin n → Measure P)
    [∀ i, IsProbabilityMeasure (ν i)] :
    costInt (a • (∑ i, ν i)) = a.toReal * ∑ i, costInt (ν i) := by
  unfold costInt
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ =>
    costBC.integrable (μ := ν i))]
  rfl

private lemma finite_sum {n : ℕ} (ν : Fin n → Measure P) [∀ i, IsProbabilityMeasure (ν i)] :
    IsFiniteMeasure (∑ i, ν i : Measure P) := by
  constructor
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _

private lemma replace_parts {f g : Point → ℝ≥0∞} {π : Plan} (hπ : IsOptimalPlan π f g)
    {n : ℕ} (ν κ : Fin n → Measure P) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (κ i)] (e : Equiv.Perm (Fin n))
    (hf : ∀ i, (κ i).map Prod.fst = (ν (e i)).map Prod.fst)
    (hg : ∀ i, (κ i).map Prod.snd = (ν i).map Prod.snd)
    (a : ℝ≥0∞) (ha₀ : a ≠ 0) (ha₁ : a ≠ ∞)
    (hsub : a • (∑ i, ν i) ≤ π.toMeasure) :
    ∑ i, costInt (ν i) ≤ ∑ i, costInt (κ i) := by
  let μ := π.toMeasure
  let ν₀ := ∑ i, ν i
  let κ₀ := ∑ i, κ i
  let : IsFiniteMeasure ν₀ := finite_sum ν
  let : IsFiniteMeasure κ₀ := finite_sum κ
  let : IsFiniteMeasure (a • ν₀) := ν₀.smul_finite ha₁
  let : IsFiniteMeasure (a • κ₀) := κ₀.smul_finite ha₁
  let R := μ - a • ν₀
  let σ₀ := R + a • κ₀
  have he : R + a • ν₀ = μ := Measure.sub_add_cancel_of_le hsub
  have mapSum (m : Fin n → Measure P) (p : P → X) (hp : Measurable p) :
      (∑ i, m i).map p = ∑ i, (m i).map p := by
    simp only [← Measure.mapₗ_apply_of_measurable hp, map_sum]
  have hfst : κ₀.map Prod.fst = ν₀.map Prod.fst := by
    rw [mapSum _ _ measurable_fst, mapSum _ _ measurable_fst]
    simp only [hf]
    exact Equiv.sum_comp e (fun i => (ν i).map Prod.fst)
  have hsnd : κ₀.map Prod.snd = ν₀.map Prod.snd := by
    rw [mapSum _ _ measurable_snd, mapSum _ _ measurable_snd]
    simp only [hg]
  have hmap (p : P → X) (hp : Measurable p) (h : κ₀.map p = ν₀.map p) :
      σ₀.map p = μ.map p := by
    rw [← he, Measure.map_add _ _ hp, Measure.map_add _ _ hp,
      Measure.map_smul, Measure.map_smul, h]
  have h₁ := hmap Prod.fst measurable_fst hfst
  have h₂ := hmap Prod.snd measurable_snd hsnd
  have hm : IsProbabilityMeasure σ₀ := by
    constructor
    have hu := congrArg (fun m : Measure X => m univ) h₁
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      measure_univ] using hu
  let σ : Plan := ⟨σ₀, hm⟩
  have hcoe : Measurable (fun x : X => (x : Point)) := continuous_subtype_val.measurable
  have hor : HasDensities σ f g := by
    constructor
    · change σ₀.map (Subtype.val ∘ Prod.fst) = _
      rw [← Measure.map_map hcoe measurable_fst, h₁, Measure.map_map hcoe measurable_fst]
      exact hπ.1.1
    · change σ₀.map (Subtype.val ∘ Prod.snd) = _
      rw [← Measure.map_map hcoe measurable_snd, h₂, Measure.map_map hcoe measurable_snd]
      exact hπ.1.2
  have hi := hπ.2 σ hor
  change costInt μ ≤ costInt σ₀ at hi
  rw [← he, costInt_add, costInt_add, add_le_add_iff_left] at hi
  exact le_of_mul_le_mul_left
    (by simpa only [ν₀, κ₀, costInt_sum_smul] using hi)
    (ENNReal.toReal_pos ha₀ ha₁)

private lemma costInt_lower (μ : Measure P) [IsProbabilityMeasure μ] {r : ℝ}
    (h : ∀ᵐ p ∂μ, r ≤ cost p) : r ≤ costInt μ := by
  simpa [costInt] using integral_mono_ae (integrable_const r)
    (costBC.integrable (μ := μ)) h

private lemma costInt_upper (μ : Measure P) [IsProbabilityMeasure μ] {r : ℝ}
    (h : ∀ᵐ p ∂μ, cost p ≤ r) : costInt μ ≤ r := by
  simpa [costInt] using integral_mono_ae (costBC.integrable (μ := μ))
    (integrable_const r) h

private lemma optimal_cycle {f g : Point → ℝ≥0∞} {π : Plan} (hπ : IsOptimalPlan π f g) :
    CycleOK π.toMeasure.support := by
  classical
  intro n q hq e
  by_contra! hbad
  let d := ((∑ i, cost (q i)) - ∑ i, cost ((q (e i)).1, (q i).2)) /
    (2 * (n + 1 : ℝ))
  have hd : 0 < d := by
    dsimp [d]
    positivity
  obtain ⟨r, hr, hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cost_cont) d hd
  let μ := π.toMeasure
  let U (i : Fin n) := Metric.ball (q i) r
  have hU (i : Fin n) : μ (U i) ≠ 0 := by
    exact ne_of_gt ((Measure.mem_support_iff_forall (q i)).mp (hq i)
      (U i) (Metric.ball_mem_nhds _ hr))
  let ν (i : Fin n) : Measure P := (μ (U i))⁻¹ • μ.restrict (U i)
  let (i : Fin n) : IsProbabilityMeasure (ν i) := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hU i) (measure_ne_top μ _)⟩
  let cross (p : P × P) : P := (p.1.1, p.2.2)
  have hm : Measurable cross := by fun_prop
  let κ (i : Fin n) := ((ν (e i)).prod (ν i)).map cross
  let (i : Fin n) : IsProbabilityMeasure (κ i) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hfst (i : Fin n) : (κ i).map Prod.fst = (ν (e i)).map Prod.fst := by
    dsimp only [κ]
    rw [Measure.map_map measurable_fst hm]
    change (((ν (e i)).prod (ν i)).map (Prod.fst ∘ Prod.fst)) = _
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hsnd (i : Fin n) : (κ i).map Prod.snd = (ν i).map Prod.snd := by
    dsimp only [κ]
    rw [Measure.map_map measurable_snd hm]
    change (((ν (e i)).prod (ν i)).map (Prod.snd ∘ Prod.snd)) = _
    rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  let C : ℝ≥0∞ := 1 + ∑ i, (μ (U i))⁻¹
  have hC₀ : C ≠ 0 := by simp [C]
  have hC₁ : C ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.inv_ne_top.mpr (hU i)⟩
  have hsum : (∑ i, ν i) ≤ C • μ := by
    intro S
    simp only [ν, C, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      add_mul, one_mul, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) le_add_self
    gcongr
    exact Measure.restrict_le_self
  have hsub : C⁻¹ • (∑ i, ν i) ≤ π.toMeasure := calc
    _ ≤ C⁻¹ • (C • μ) := by
      intro S
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
      exact hsum S
    _ = _ := by rw [smul_smul, ENNReal.inv_mul_cancel hC₀ hC₁, one_smul]
  have hi := replace_parts hπ ν κ e hfst hsnd C⁻¹
    (ENNReal.inv_ne_zero.mpr hC₁) (ENNReal.inv_ne_top.mpr hC₀) hsub
  have hnear (i : Fin n) : ∀ᵐ p ∂ν i, dist p (q i) < r :=
    Measure.ae_smul_measure (ae_restrict_mem Metric.isOpen_ball.measurableSet) _
  have horig (i : Fin n) : cost (q i) - d ≤ costInt (ν i) := by
    apply costInt_lower
    filter_upwards [hnear i] with p hp
    have h := hc hp
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have hnew (i : Fin n) : costInt (κ i) ≤ cost ((q (e i)).1, (q i).2) + d := by
    apply costInt_upper
    have hMeas : MeasurableSet {p : P | cost p ≤ cost ((q (e i)).1, (q i).2) + d} :=
      isClosed_le cost_cont continuous_const |>.measurableSet
    apply (ae_map_iff hm.aemeasurable hMeas).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hnear (e i)),
      Measure.quasiMeasurePreserving_snd.ae (hnear i)] with p hp₁ hp₂
    have hp : dist (cross p) ((q (e i)).1, (q i).2) < r := by
      exact max_lt ((le_max_left _ _).trans_lt hp₁) ((le_max_right _ _).trans_lt hp₂)
    have h := hc hp
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]
  have hb := (Finset.sum_le_sum fun i _ => horig i).trans
    (hi.trans (Finset.sum_le_sum fun i _ => hnew i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have hde : (2 * (n + 1 : ℝ)) * d =
      (∑ i, cost (q i)) - ∑ i, cost ((q (e i)).1, (q i).2) := by
    dsimp [d]
    field_simp
  nlinarith

private noncomputable def loss (π : Plan) (u : B) : ℝ :=
  ∫ p, gap u p ∂π.toMeasure

private lemma loss_nonneg (π : Plan) (u : B) : 0 ≤ loss π u :=
  integral_nonneg (gap_nonneg u)

private lemma loss_dist (π : Plan) (u v : B) : dist (loss π u) (loss π v) ≤ 2 * dist u v := by
  rw [Real.dist_eq, loss, loss, ← integral_sub ((gap u).integrable (μ := π.toMeasure)) ((gap v).integrable (μ := π.toMeasure))]
  change ‖∫ p, (gap u p - gap v p) ∂π.toMeasure‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : P, 2 * dist u v ∂π.toMeasure := by
      exact integral_mono (((gap u).integrable (μ := π.toMeasure)).sub ((gap v).integrable (μ := π.toMeasure))).norm
        (integrable_const _) (gap_dist u v)
    _ = _ := by simp

private lemma loss_cont (π : Plan) : Continuous (loss π) := by
  apply (show LipschitzWith 2 (loss π) from lipschitzWith_iff_dist_le_mul.mpr ?_).continuous
  intro u v
  simpa using loss_dist π u v

private lemma loss_zero (π : Plan) (u : B) :
    loss π u = 0 ↔ ∀ᵐ p ∂π.toMeasure, gap u p = 0 :=
  integral_eq_zero_iff_of_nonneg (gap_nonneg u) ((gap u).integrable (μ := π.toMeasure))

private lemma loss_tendsto {a : ℕ → Plan} {u : ℕ → B} {π : Plan} {v : B}
    (hπ : Tendsto a atTop (𝓝 π)) (hv : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => loss (a n) (u n)) atTop (𝓝 (loss π v)) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ (gap v)
  change Tendsto (fun n => loss (a n) v) atTop (𝓝 (loss π v)) at h
  rw [Metric.tendsto_nhds] at h hv ⊢
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), hv (ε / 4) (by positivity)] with n hn hm
  exact (dist_triangle _ (loss (a n) v) _).trans_lt (by linarith [loss_dist (a n) (u n) v])

private noncomputable def chosen (π : Plan) : B :=
  (candidates_compact.exists_isMinOn candidates_nonempty (loss_cont π).continuousOn).choose

private lemma chosen_spec (π : Plan) :
    chosen π ∈ candidates ∧ ∀ u ∈ candidates, loss π (chosen π) ≤ loss π u :=
  (candidates_compact.exists_isMinOn candidates_nonempty (loss_cont π).continuousOn).choose_spec

private lemma recovery (π : Plan) (hex : ∃ v ∈ candidates, loss π v = 0) :
    RepresentsPlan (potential (chosen π)) π ∧
      ∀ a : ℕ → Plan, Tendsto a atTop (𝓝 π) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∃ φ : Point → ℝ, IsSquarePotential φ ∧ RepresentsPlan φ π ∧
          ∀ x ∈ square, |potential (chosen (a n)) x - φ x| < ε := by
  obtain ⟨v, hv, hzero⟩ := hex
  refine ⟨potential_represents π (chosen π) ((loss_zero _ _).mp ?_), ?_⟩
  · exact le_antisymm ((chosen_spec π).2 v hv |>.trans_eq hzero) (loss_nonneg _ _)
  intro a ha ε hε
  by_contra h
  rw [not_eventually] at h
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop h
  obtain ⟨w, hw, ms, hms, hconv⟩ := candidates_compact.isSeqCompact
    (fun n => (chosen_spec (a (ns n))).1)
  have han := ha.comp (hns.comp hms).tendsto_atTop
  have hr := loss_tendsto han hconv
  have hs := loss_tendsto han (tendsto_const_nhds (x := v))
  have hz : loss π w = 0 := by
    refine le_antisymm ?_ (loss_nonneg _ _)
    rw [← hzero]
    exact le_of_tendsto_of_tendsto hr hs
      (Eventually.of_forall fun n => (chosen_spec (a (ns (ms n)))).2 v hv)
  have hclose := (Metric.tendsto_nhds.mp hconv) (ε / 2) (by positivity)
  obtain ⟨k, hk⟩ := hclose.exists
  change dist (chosen (a (ns (ms k)))) w < ε / 2 at hk
  apply hbad (ms k)
  refine ⟨potential w, potential_valid w, potential_represents π w ((loss_zero _ _).mp hz), ?_⟩
  intro x hx
  exact (potential_dist (chosen (a (ns (ms k)))) w ⟨x, hx⟩).trans_lt (by linarith)

end OMA.S_mo_444535.SolutionHelper

open OMA.S_mo_444535 OMA.S_mo_444535.SolutionHelper in
theorem OMA.solution : type_of% @OMA.S_mo_444535.main := by
  refine ⟨fun π => potential (chosen π), fun π => potential_valid (chosen π), ?_⟩
  intro f g π _ _ hπ
  obtain ⟨u, hu, hz⟩ := cycle_has_candidate π (optimal_cycle hπ)
  exact recovery π ⟨u, hu, (loss_zero π u).mpr hz⟩
