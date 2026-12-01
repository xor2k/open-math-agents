import OMAStatements.S_mo_191486
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory
open scoped BigOperators NNReal Topology unitInterval

namespace OMA.S_mo_191486

local instance : MeasurableSpace WalkPath := borel WalkPath
local instance : BorelSpace WalkPath := ⟨rfl⟩

private lemma sum_range_translate {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (q : ℕ) :
    (∑ k ∈ Finset.range q, f (k + 1)) + f 0 =
      (∑ k ∈ Finset.range q, f k) + f q := by
  calc
    _ = ∑ k ∈ Finset.range (q + 1), f k := by
      rw [Finset.sum_range_succ']
    _ = _ := Finset.sum_range_succ f q

private lemma shift_int {F : ℝ → ℤ} {s : ℝ} {a : ℤ}
    (h : ∀ x, F (x + s) = F x + a) (x : ℝ) (m : ℤ) :
    F (x + (m : ℝ) * s) = F x + m * a := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show x + ((i : ℝ) + 1) * s = (x + i * s) + s by ring, h, ih]
    ring
  | pred i ih =>
    push_cast at ih ⊢
    have hh := h (x + (-(i : ℝ) - 1) * s)
    rw [show x + (-(i : ℝ) - 1) * s + s = x + -(i : ℝ) * s by ring, ih] at hh
    calc
      _ = F x + -(i : ℤ) * a - a := by omega
      _ = _ := by ring

private noncomputable def floorSum (r : ℚ) (x : ℝ) : ℤ :=
  ∑ k ∈ Finset.range r.den, ⌊x + (k : ℝ) * (r : ℝ)⌋

-- The two shifts by the rotation angle and by one combine by Bézout's identity.
private lemma floorSum_shift (r : ℚ) (x : ℝ) (m : ℤ) :
    floorSum r (x + (m : ℝ) / r.den) = floorSum r x + m := by
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hr : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def]
    field_simp
  have hangle (y : ℝ) : floorSum r (y + (r : ℝ)) = floorSum r y + r.num := by
    have h := sum_range_translate (fun k => ⌊y + (k : ℝ) * (r : ℝ)⌋) r.den
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, hr,
      Int.floor_add_intCast] at h
    have hs (k : ℕ) : y + ((k : ℝ) + 1) * (r : ℝ) =
        (y + (r : ℝ)) + (k : ℝ) * (r : ℝ) := by ring
    simp only [hs] at h
    unfold floorSum
    omega
  have hone (y : ℝ) : floorSum r (y + 1) = floorSum r y + r.den := by
    unfold floorSum
    simp only [add_right_comm y 1, Int.floor_add_one, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  let a := Int.gcdA r.num r.den
  let b := Int.gcdB r.num r.den
  have hg := Int.gcd_eq_gcd_ab r.num r.den
  have hcop : Int.gcd r.num r.den = 1 := by simpa [Int.gcd] using r.reduced
  rw [hcop] at hg
  have hab : a * r.num + b * (r.den : ℤ) = 1 := by
    dsimp [a, b]
    simpa only [Int.natCast_one, mul_comm] using hg.symm
  have he : 1 / (r.den : ℝ) = (a : ℝ) * (r : ℝ) + (b : ℝ) * 1 := by
    have hc : (a : ℝ) * (r.num : ℝ) + (b : ℝ) * (r.den : ℝ) = 1 := by
      exact_mod_cast hab
    apply (div_eq_iff hd).2
    rw [add_mul, mul_assoc, mul_comm (r : ℝ), hr, mul_one, hc]
  have hstep (y : ℝ) : floorSum r (y + 1 / r.den) = floorSum r y + 1 := by
    rw [he, ← add_assoc, shift_int hone, shift_int hangle, add_assoc, hab]
  simpa [div_eq_mul_inv] using shift_int hstep x m

private noncomputable def negativeStep (y : ℝ) : ℤ :=
  if Int.fract y ≤ 1 / 2 then 0 else 1

private lemma negativeStep_bounds (y δ : ℝ) (hδ : 0 < δ) :
    ⌊y + 1 / 2 - δ⌋ - ⌊y⌋ ≤ negativeStep y ∧
      negativeStep y ≤ ⌊y + 1 / 2⌋ - ⌊y⌋ := by
  unfold negativeStep
  split_ifs with h
  · rw [Int.fract] at h
    constructor
    · have hh : ⌊y + 1 / 2 - δ⌋ < ⌊y⌋ + 1 :=
        Int.floor_lt.mpr (by push_cast; linarith)
      omega
    · have := Int.floor_mono (show y ≤ y + 1 / 2 by linarith)
      omega
  · rw [Int.fract] at h
    push Not at h
    constructor
    · have hh : ⌊y + 1 / 2 - δ⌋ < ⌊y⌋ + 2 :=
        Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one y])
      omega
    · have hh : ⌊y⌋ + 1 ≤ ⌊y + 1 / 2⌋ :=
        Int.le_floor.mpr (by push_cast; linarith)
      omega

private lemma close_orbit {α : ℝ} {r : ℚ}
    (hr : |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2)
    {k : ℕ} (hk : k < r.den) :
    |(k : ℝ) * α - (k : ℝ) * (r : ℝ)| ≤ 1 / (r.den : ℝ) := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hk' : (k : ℝ) ≤ r.den := by exact_mod_cast hk.le
  calc
    _ = (k : ℝ) * |α - (r : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    _ ≤ (r.den : ℝ) * (1 / (r.den : ℝ) ^ 2) :=
      mul_le_mul hk' hr.le (abs_nonneg _) hd.le
    _ = _ := by field_simp

-- The closed semicircle count is squeezed between two sums of floor differences.
private lemma good_block {α : ℝ} {r : ℚ}
    (hr : |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2) (x : ℝ) :
    |∑ k ∈ Finset.range r.den, increment (x + (k : ℝ) * α)| ≤ 7 := by
  let d : ℤ := (r.den : ℤ) / 2
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hdiv : 2 * d ≤ (r.den : ℤ) ∧ (r.den : ℤ) ≤ 2 * d + 1 := by
    dsimp [d]
    omega
  have hdivR : 2 * (d : ℝ) ≤ r.den ∧ (r.den : ℝ) ≤ 2 * (d : ℝ) + 1 := by
    exact ⟨by exact_mod_cast hdiv.1, by exact_mod_cast hdiv.2⟩
  have hl : (d : ℝ) / r.den ≤ 1 / 2 := (div_le_iff₀ hd).2 (by linarith)
  have hu : (1 / 2 : ℝ) ≤ ((d : ℝ) + 1) / r.den :=
    (le_div_iff₀ hd).2 (by linarith)
  let C := ∑ k ∈ Finset.range r.den, negativeStep (x + (k : ℝ) * α)
  have lower : d - 3 ≤ C := by
    have hs : floorSum r (x + ((d - 2 : ℤ) : ℝ) / r.den) -
        floorSum r (x + 1 / r.den) ≤ C := by
      unfold floorSum C
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro k hk
      have h := abs_le.mp (close_orbit hr (Finset.mem_range.mp hk))
      have hc := (negativeStep_bounds (x + (k : ℝ) * α) (1 / r.den)
        (one_div_pos.mpr hd)).1
      refine le_trans (sub_le_sub (Int.floor_mono ?_) (Int.floor_mono ?_)) hc
      · push_cast
        rw [sub_div, show (2 : ℝ) / r.den = 2 * (1 / (r.den : ℝ)) by ring]
        linarith only [h.1, hl]
      · linarith only [h.2]
    rw [floorSum_shift, ← Int.cast_one (R := ℝ), floorSum_shift] at hs
    omega
  have upper : C ≤ d + 3 := by
    have hs : C ≤ floorSum r (x + ((d + 2 : ℤ) : ℝ) / r.den) -
        floorSum r (x + ((-1 : ℤ) : ℝ) / r.den) := by
      unfold floorSum C
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro k hk
      have h := abs_le.mp (close_orbit hr (Finset.mem_range.mp hk))
      have hc := (negativeStep_bounds (x + (k : ℝ) * α) (1 / r.den)
        (one_div_pos.mpr hd)).2
      refine hc.trans (sub_le_sub (Int.floor_mono ?_) (Int.floor_mono ?_))
      · push_cast
        rw [show (d : ℝ) + 2 = ((d : ℝ) + 1) + 1 by ring, add_div]
        linarith only [h.2, hu]
      · push_cast
        rw [neg_div]
        linarith only [h.1]
    rw [floorSum_shift, floorSum_shift] at hs
    omega
  have hi (y : ℝ) : increment y = 1 - 2 * (negativeStep y : ℝ) := by
    unfold increment negativeStep
    split_ifs <;> norm_num
  have hsum : (∑ k ∈ Finset.range r.den, increment (x + (k : ℝ) * α)) =
      (r.den : ℝ) - 2 * (C : ℝ) := by
    simp only [hi, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, C, Int.cast_sum]
  have hlC : (d : ℝ) - 3 ≤ C := by exact_mod_cast lower
  have huC : (C : ℝ) ≤ (d : ℝ) + 3 := by exact_mod_cast upper
  rw [hsum, abs_le]
  constructor <;> linarith [hdivR.1, hdivR.2]

private lemma good_blocks {α : ℝ} {r : ℚ}
    (hr : |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2) (m : ℕ) (x : ℝ) :
    |∑ k ∈ Finset.range (m * r.den), increment (x + (k : ℝ) * α)| ≤ 7 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have hshift (k : ℕ) : x + ((m * r.den + k : ℕ) : ℝ) * α =
        (x + ((m * r.den : ℕ) : ℝ) * α) + (k : ℝ) * α := by
      push_cast
      ring
    simp only [hshift, Nat.cast_succ]
    exact (abs_add_le ..).trans (by linarith [good_block hr (x + ((m * r.den : ℕ) : ℝ) * α)])

private lemma unbounded_good_denominators {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ∃ r : ℚ, n < r.den ∧ |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (|α| + 1)
  let T := (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2) ''
    (Set.Icc (-(M * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ) ×ˢ {d : ℕ | d ≤ n})
  have hT : T.Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_le_nat n)).image _
  obtain ⟨r, hr, hnot⟩ :=
    (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα).exists_notMem_finite hT
  change |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 at hr
  refine ⟨r, lt_of_not_ge ?_, hr⟩
  intro hn
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hclose : |α - (r : ℝ)| ≤ 1 :=
    hr.le.trans (div_le_one (by positivity) |>.mpr (by nlinarith))
  have hrM : |(r : ℝ)| ≤ M := by
    have hh := abs_sub_le (r : ℝ) α 0
    rw [sub_zero, sub_zero, abs_sub_comm (r : ℝ) α] at hh
    linarith
  have hnum : |(r.num : ℝ)| ≤ ((M * n : ℕ) : ℝ) := by
    have he : (r.num : ℝ) = (r : ℝ) * (r.den : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
    rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg r.den : (0 : ℝ) ≤ r.den), Nat.cast_mul]
    exact mul_le_mul hrM (by exact_mod_cast hn) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlo : (-(M * n : ℕ) : ℤ) ≤ r.num := by exact_mod_cast (abs_le.mp hnum).1
  have hhi : r.num ≤ ((M * n : ℕ) : ℤ) := by exact_mod_cast (abs_le.mp hnum).2
  exact hnot ⟨(r.num, r.den), ⟨⟨hlo, hhi⟩, hn⟩, Rat.num_div_den r⟩

private noncomputable def rationalTime (s : ℚ) : ℝ≥0 := (|(s : ℝ)|).toNNReal

private lemma rationalTime_coe (s : ℚ) :
    (rationalTime s : ℝ) = (s.num.natAbs : ℝ) / s.den := by
  unfold rationalTime
  rw [Real.coe_toNNReal _ (abs_nonneg _), Rat.cast_def, abs_div,
    abs_of_nonneg (Nat.cast_nonneg s.den : (0 : ℝ) ≤ s.den)]
  congr 1
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma dense_rationalTime : DenseRange rationalTime := by
  let f : ℝ → ℝ≥0 := fun x => (|x|).toNNReal
  have hf : Function.Surjective f := by
    intro t
    refine ⟨(t : ℝ), ?_⟩
    apply Subtype.ext
    exact (Real.coe_toNNReal _ (abs_nonneg _)).trans (abs_of_nonneg t.coe_nonneg)
  exact hf.denseRange.comp Rat.denseRange_cast
    (continuous_real_toNNReal.comp continuous_abs)

-- Sampling at a multiple of the denominator of the time gives an integral number of blocks.
private lemma evaluation_ae_zero {α : ℝ} (hα : Irrational α)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (haTop : Tendsto a atTop atTop)
    {P : ℕ → ProbabilityMeasure WalkPath} (hP : ∀ n, IsWalkLaw α n (a n) (P n))
    {μ : ProbabilityMeasure WalkPath} (hμ : Tendsto P atTop (𝓝 μ)) (s : ℚ) :
    ∀ᵐ γ ∂(μ : Measure WalkPath), γ (rationalTime s) = 0 := by
  classical
  choose r hden hgood using unbounded_good_denominators hα
  let N (n : ℕ) := s.den * (r n).den
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    exact hn.trans ((hden n).le.trans (Nat.le_mul_of_pos_left _ s.pos))
  let m := s.num.natAbs
  have hw (n : ℕ) (x : ℝ) :
      |walk α x ((rationalTime s : ℝ) * N n)| ≤ (7 : ℝ) * m := by
    have htime : (rationalTime s : ℝ) * N n = ((m * (r n).den : ℕ) : ℝ) := by
      rw [rationalTime_coe]
      dsimp [N]
      push_cast
      have hsd : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_nz
      dsimp [m]
      field_simp
    rw [htime]
    simpa only [walk, Nat.floor_natCast, sub_self, zero_mul, add_zero] using good_blocks (hgood n) m x
  let G (ε : ℝ) : Set WalkPath := {γ | ε < |γ (rationalTime s)|}
  have hnull (ε : ℝ) (hε : 0 < ε) : (μ : Measure WalkPath) (G ε) = 0 := by
    have hopen : IsOpen (G ε) := isOpen_lt continuous_const (continuous_eval_const _).abs
    have hev : ∀ᶠ n in atTop, (P (N n) : Measure WalkPath) (G ε) = 0 := by
      filter_upwards [tendsto_atTop.mp (haTop.comp hN) ((7 : ℝ) * m / ε)] with n hn
      obtain ⟨B, hB, hvalue, hmap⟩ := hP (N n)
      have hempty : B ⁻¹' G ε = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        change ε < |B x (rationalTime s)| at hx
        rw [hvalue, abs_div, abs_of_pos (ha _)] at hx
        have hbound := (div_le_iff₀ hε).1 hn
        change (7 : ℝ) * m ≤ a (N n) * ε at hbound
        exact (not_lt_of_ge ((div_le_iff₀ (ha _)).2
          ((hw n x).trans (by simpa only [mul_comm] using hbound)))) hx
      rw [hmap, Measure.map_apply hB hopen.measurableSet, hempty, measure_empty]
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (hμ.comp hN) hopen
    change (μ : Measure WalkPath) (G ε) ≤
      atTop.liminf (fun n => (P (N n) : Measure WalkPath) (G ε)) at hlim
    simpa only [liminf_congr hev, liminf_const, nonpos_iff_eq_zero] using hlim
  rw [ae_iff]
  apply measure_mono_null (t := ⋃ j : ℕ, G (1 / ((j : ℝ) + 1))) ?_
    (measure_iUnion_null fun j => hnull _ (by positivity))
  intro γ hγ
  have hγ' : 0 < |γ (rationalTime s)| := abs_pos.mpr hγ
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / |γ (rationalTime s)|)
  refine Set.mem_iUnion.2 ⟨j, ?_⟩
  exact (one_div_lt_one_div_of_lt (one_div_pos.mpr hγ')
    (hj.trans (lt_add_one _))).trans_eq (one_div_one_div _)

private theorem no_nontrivial_limit (α : ℝ) (hα : Irrational α) :
    ¬ HasNontrivialLimit α := by
  classical
  rintro ⟨a, ha, _, haTop, P, hP, μ, hμ, hnon⟩
  have hae : ∀ᵐ γ ∂(μ : Measure WalkPath), γ ∈ ({0} : Set WalkPath) := by
    filter_upwards [ae_all_iff.2 (evaluation_ae_zero hα ha haTop hP hμ)] with γ hγ
    apply Set.mem_singleton_iff.2
    have he := dense_rationalTime.equalizer γ.continuous continuous_const (funext hγ)
    ext t
    exact congrFun he t
  have hone : (μ : Measure WalkPath) {0} = 1 := by
    rw [← measure_univ (μ := (μ : Measure WalkPath))]
    exact measure_congr (hae.mono fun γ hγ => propext (iff_of_true hγ (Set.mem_univ γ)))
  apply hnon 0
  rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_singleton, hone, one_smul]

end OMA.S_mo_191486

theorem OMA.solution : type_of% @OMA.S_mo_191486.main :=
  S_mo_191486.no_nontrivial_limit
