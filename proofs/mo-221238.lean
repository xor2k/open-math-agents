import OMAStatements.S_mo_221238
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.DenselyOrdered

namespace OMA.Mo221238

open S_mo_221238
open scoped BigOperators Topology

private noncomputable def signBit (a : ℝ) : Bool :=
  if 0 ≤ a then true else false

private def cornerCoord (s : Bool) : ℝ :=
  if s then 2 else -2

private theorem abs_cornerCoord (s : Bool) : |cornerCoord s| = 2 := by
  cases s <;> norm_num [cornerCoord]

/-- A corner whose sign differs from the center in one coordinate is already
at squared distance at least four in that coordinate. -/
private theorem four_le_sq_of_mismatch {s : Bool} {a : ℝ} (h : s ≠ signBit a) :
    4 ≤ (cornerCoord s - a)^2 := by
  by_cases ha : 0 ≤ a
  · have hs : s = false := by cases s <;> simp_all [signBit]
    rw [hs]
    simp only [cornerCoord, Bool.false_eq_true, if_false]
    nlinarith [sq_nonneg a]
  · have hs : s = true := by cases s <;> simp_all [signBit]
    rw [hs]
    simp only [cornerCoord, if_true]
    nlinarith [sq_nonneg a]

private theorem corner_far {ι : Type} [Fintype ι] (s : ι → Bool) (a : ι → ℝ)
    {j k : ι} (hjk : j ≠ k) (hm : s j ≠ signBit (a j)) (hk : |a k| < 2) :
    4 < horizontalSq (fun i => cornerCoord (s i)) a := by
  classical
  let d : ι → ℝ := fun i => (cornerCoord (s i) - a i)^2
  have hne : cornerCoord (s k) ≠ a k := by
    intro h
    rw [← h, abs_cornerCoord] at hk
    exact (lt_irrefl _ hk)
  have hkpos : 0 < d k := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  calc
    4 < d j + d k := lt_add_of_le_of_pos (four_le_sq_of_mismatch hm) hkpos
    _ = ∑ i ∈ ({j, k} : Finset ι), d i := (Finset.sum_pair hjk).symm
    _ ≤ horizontalSq (fun i => cornerCoord (s i)) a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)

private theorem exists_missing_signs {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : κ → ι → ℝ) (h : Fintype.card κ < 2 ^ Fintype.card ι) :
    ∃ s : ι → Bool, ∀ i, ∃ j, s j ≠ signBit (a i j) := by
  classical
  let signs : κ → ι → Bool := fun i j => signBit (a i j)
  have hn : ¬ Function.Surjective signs := by
    intro hsurj
    have hc := Fintype.card_le_of_surjective signs hsurj
    rw [Fintype.card_fun, Fintype.card_bool] at hc
    exact h.not_ge hc
  obtain ⟨s, hs⟩ := not_forall.mp hn
  refine ⟨s, fun i => ?_⟩
  by_contra! hEq
  exact hs ⟨i, funext fun j => (hEq j).symm⟩

/-- A small inward scaling preserves strict distance inequalities for finitely many rows. -/
private theorem move_inside {ι κ : Type} [Fintype ι] [Fintype κ]
    {c : ι → ℝ} {a : κ → ι → ℝ} (hc : ∀ j, |c j| = 2)
    (hfar : ∀ i, 4 < horizontalSq c (a i)) :
    ∃ x : ι → ℝ, (∀ j, |x j| < 2) ∧ ∀ i, 4 < horizontalSq x (a i) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ),
      ∀ i, 4 < horizontalSq (fun j => r * c j) (a i) := by
    apply Filter.eventually_all.mpr
    intro i
    have hcont : Continuous (fun r : ℝ => horizontalSq (fun j => r * c j) (a i)) := by
      unfold horizontalSq
      fun_prop
    exact continuousAt_const.eventually_lt hcont.continuousAt (by simpa using hfar i)
  have hpos : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 0 < r := eventually_gt_nhds zero_lt_one
  have hlt : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, hrlt, hrpos, hrdist⟩ :=
    (hlt.and ((hpos.and hnear).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨fun j => r * c j, fun j => ?_, hrdist⟩
  rw [abs_mul, abs_of_pos hrpos, hc j]
  linarith

-- Kloeckner's choice of large horizontal coordinates is implemented by scaling an uncovered corner.
private theorem uniform_feasible (m k : ℕ) (hm : 2 ≤ m) (hk : k < 2^m)
    (a : Fin k → Fin m → ℝ) (b : Fin k → ℝ) (ha : ∀ i j, |a i j| < 2) :
    ∃ x : Fin m → ℝ, ∀ t : ℝ, 0 < t → t < 2 → feasible a b x t := by
  have : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨s, hs⟩ := exists_missing_signs a (by simpa using hk)
  have hfar (i : Fin k) : 4 < horizontalSq (fun j => cornerCoord (s j)) (a i) := by
    obtain ⟨j, hj⟩ := hs i
    obtain ⟨k, hk⟩ := exists_ne j
    exact corner_far s (a i) hk.symm hj (ha i k)
  obtain ⟨x, hx, hdist⟩ := move_inside (fun j => abs_cornerCoord (s j)) hfar
  exact ⟨x, fun t ht ht' => ⟨hx, ht, ht', fun i =>
    (hdist i).le.trans (le_add_of_nonneg_right (sq_nonneg (t - b i)))⟩⟩

private theorem succ_lt_two_pow {m : ℕ} (hm : 2 ≤ m) : m + 1 < 2^m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  norm_num
  have hd := d.lt_two_pow_self
  omega

private theorem projected_feasible (m : ℕ) (hm : 2 ≤ m)
    (a : Fin (m+1) → Fin m → ℝ) (b : Fin (m+1) → ℝ) (ha : ∀ i j, |a i j| < 2) :
    {t : ℝ | ∃ x, feasible a b x t} = Set.Ioo 0 2 ∧
      IsGLB {t : ℝ | ∃ x, feasible a b x t} 0 := by
  obtain ⟨x, hx⟩ := uniform_feasible m (m+1) hm (succ_lt_two_pow hm) a b ha
  have heq : {t : ℝ | ∃ x, feasible a b x t} = Set.Ioo 0 2 := by
    ext t
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨hy.2.1, hy.2.2.1⟩
    · intro ht
      exact ⟨x, hx t ht.1 ht.2⟩
  exact ⟨heq, heq ▸ isGLB_Ioo (by norm_num : (0 : ℝ) < 2)⟩

private theorem feasible_with_fixed_rows (n : ℕ) (hn : 1 ≤ n)
    (a : Fin n → Option (Fin n) → ℝ) (b : Fin n → ℝ) (ha : ∀ i j, |a i j| < 2) :
    ∃ x : Option (Fin n) → ℝ, ∀ t : ℝ, 0 < t → t < 2 → feasible a b x t ∧
      4 ≤ horizontalSq x (fun _ => 0) + t^2 ∧
      4 ≤ horizontalSq x (fun j => if j = none then 2 else 0) + t^2 := by
  let a' : Fin n → Fin n → ℝ := fun i j => a i (some j)
  obtain ⟨s, hs⟩ := exists_missing_signs a' (by simpa using n.lt_two_pow_self)
  -- The negative first coordinate keeps the corner away from both extra rows.
  let s' : Option (Fin n) → Bool := fun j => j.elim false s
  let rows : Option (Option (Fin n)) → Option (Fin n) → ℝ
    | none => fun _ => 0
    | some none => fun j => if j = none then 2 else 0
    | some (some i) => a i
  let j₀ : Fin n := ⟨0, hn⟩
  have hfar (i : Option (Option (Fin n))) :
      4 < horizontalSq (fun j => cornerCoord (s' j)) (rows i) := by
    rcases i with _ | (_ | i)
    · exact corner_far s' (rows none) (j := none) (k := some j₀)
        (by simp) (by norm_num [s', rows, signBit]) (by norm_num [rows])
    · exact corner_far s' (rows (some none)) (j := none) (k := some j₀)
        (by simp) (by norm_num [s', rows, signBit]) (by
          change |(if some j₀ = none then (2 : ℝ) else 0)| < 2
          rw [if_neg (by simp : some j₀ ≠ none)]
          norm_num)
    · obtain ⟨j, hj⟩ := hs i
      exact corner_far s' (a i) (j := some j) (k := none) (by simp) hj (ha i none)
  obtain ⟨x, hx, hdist⟩ := move_inside (fun j => abs_cornerCoord (s' j)) hfar
  refine ⟨x, fun t ht ht' => ⟨⟨hx, ht, ht', ?_⟩, ?_, ?_⟩⟩
  · intro i
    exact (hdist (some (some i))).le.trans (le_add_of_nonneg_right (sq_nonneg (t - b i)))
  · exact (hdist none).le.trans (le_add_of_nonneg_right (sq_nonneg t))
  · exact (hdist (some none)).le.trans (le_add_of_nonneg_right (sq_nonneg t))

private theorem one_dimension (z t : ℝ) (hz : |z| < 2) (ht : 0 < t) (_ : t < 2) :
    4 ≤ (t-z)^2 ↔ z+2 ≤ t := by
  have hz' := (abs_lt.mp hz).2
  rw [show (4 : ℝ) = 2^2 by norm_num, sq_le_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    le_abs]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    exact Or.inl (by linarith)

private theorem slice_constraint (x a t b : ℝ) :
    4 ≤ (x-a)^2 + (t-b)^2 ↔ x ≤ a - sliceRadius t b ∨ a + sliceRadius t b ≤ x := by
  have hr : 0 ≤ sliceRadius t b := Real.sqrt_nonneg _
  have hr_sq : (sliceRadius t b)^2 = max 0 (4-(t-b)^2) := Real.sq_sqrt (le_max_left _ _)
  have hsq : 4 ≤ (x-a)^2 + (t-b)^2 ↔ (sliceRadius t b)^2 ≤ (x-a)^2 := by
    rw [hr_sq, max_le_iff]
    exact ⟨fun h => ⟨sq_nonneg _, by linarith⟩, fun h => by linarith [h.2]⟩
  rw [hsq, sq_le_sq, abs_of_nonneg hr, le_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

private theorem gap_meets_box (l r : ℝ) :
    (∃ x : ℝ, |x| < 2 ∧ r ≤ x ∧ x ≤ l) ↔ r ≤ l ∧ r < 2 ∧ -2 < l := by
  constructor
  · rintro ⟨x, hx, hr, hl⟩
    exact ⟨hr.trans hl, hr.trans_lt (abs_lt.mp hx).2, (abs_lt.mp hx).1.trans_le hl⟩
  · rintro ⟨hrl, hr2, hl2⟩
    by_cases hr : -2 < r
    · exact ⟨r, abs_lt.mpr ⟨hr, hr2⟩, le_rfl, hrl⟩
    · obtain ⟨x, hx, hxl⟩ := exists_between (lt_min hl2 (by norm_num : (-2 : ℝ) < 2))
      exact ⟨x, abs_lt.mpr ⟨hx, hxl.trans_le (min_le_right _ _)⟩,
        (le_of_not_gt hr).trans hx.le, hxl.le.trans (min_le_left _ _)⟩

private theorem two_interval_gaps (l₀ r₀ l₁ r₁ : ℝ) :
    (∃ x : ℝ, |x| < 2 ∧ (x ≤ l₀ ∨ r₀ ≤ x) ∧ (x ≤ l₁ ∨ r₁ ≤ x)) ↔
      (-2 < min l₀ l₁) ∨ (r₀ ≤ l₁ ∧ r₀ < 2 ∧ -2 < l₁) ∨
        (r₁ ≤ l₀ ∧ r₁ < 2 ∧ -2 < l₀) ∨ (max r₀ r₁ < 2) := by
  constructor
  · rintro ⟨x, hx, h₀ | h₀, h₁ | h₁⟩
    · exact Or.inl ((abs_lt.mp hx).1.trans_le (le_min h₀ h₁))
    · exact Or.inr (Or.inr (Or.inl ((gap_meets_box l₀ r₁).mp ⟨x, hx, h₁, h₀⟩)))
    · exact Or.inr (Or.inl ((gap_meets_box l₁ r₀).mp ⟨x, hx, h₀, h₁⟩))
    · exact Or.inr (Or.inr (Or.inr ((max_le h₀ h₁).trans_lt (abs_lt.mp hx).2)))
  · rintro (hl | h₀₁ | h₁₀ | hr)
    · obtain ⟨x, hx, hxl⟩ := exists_between (lt_min hl (by norm_num : (-2 : ℝ) < 2))
      obtain ⟨hxl, hx2⟩ := lt_min_iff.mp hxl
      obtain ⟨hx₀, hx₁⟩ := le_min_iff.mp hxl.le
      exact ⟨x, abs_lt.mpr ⟨hx, hx2⟩, Or.inl hx₀, Or.inl hx₁⟩
    · obtain ⟨x, hx, hx₀, hx₁⟩ := (gap_meets_box l₁ r₀).mpr h₀₁
      exact ⟨x, hx, Or.inr hx₀, Or.inl hx₁⟩
    · obtain ⟨x, hx, hx₁, hx₀⟩ := (gap_meets_box l₀ r₁).mpr h₁₀
      exact ⟨x, hx, Or.inl hx₀, Or.inr hx₁⟩
    · obtain ⟨x, hxr, hx⟩ := exists_between (max_lt hr (by norm_num : (-2 : ℝ) < 2))
      obtain ⟨hxr, hx2⟩ := max_lt_iff.mp hxr
      obtain ⟨hx₀, hx₁⟩ := max_le_iff.mp hxr.le
      exact ⟨x, abs_lt.mpr ⟨hx2, hx⟩, Or.inr hx₀, Or.inr hx₁⟩

private theorem two_slices (a₀ b₀ a₁ b₁ t : ℝ) :
    let l₀ := a₀ - sliceRadius t b₀
    let r₀ := a₀ + sliceRadius t b₀
    let l₁ := a₁ - sliceRadius t b₁
    let r₁ := a₁ + sliceRadius t b₁
    (∃ x : ℝ, |x| < 2 ∧ 4 ≤ (x-a₀)^2 + (t-b₀)^2 ∧ 4 ≤ (x-a₁)^2 + (t-b₁)^2) ↔
      (-2 < min l₀ l₁) ∨ (r₀ ≤ l₁ ∧ r₀ < 2 ∧ -2 < l₁) ∨
        (r₁ ≤ l₀ ∧ r₁ < 2 ∧ -2 < l₀) ∨ (max r₀ r₁ < 2) := by
  intro l₀ r₀ l₁ r₁
  simp only [slice_constraint]
  exact two_interval_gaps l₀ r₀ l₁ r₁

private theorem symmetric_two_rows (t : ℝ) (ht : 0 < t) (ht' : t < 2) :
    (∃ x : ℝ, |x| < 2 ∧ 4 ≤ (x+(1/2:ℝ))^2 + t^2 ∧ 4 ≤ (x-(1/2:ℝ))^2 + t^2)
      ↔ Real.sqrt 7 / 2 < t := by
  let r := sliceRadius t 0
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r^2 = 4 - t^2 := by
    have hrad : 0 ≤ 4 - t^2 := by
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht'.le)]
    simp [r, sliceRadius, max_eq_right hrad, Real.sq_sqrt hrad]
  calc
    (∃ x : ℝ, |x| < 2 ∧ 4 ≤ (x+(1/2:ℝ))^2 + t^2 ∧ 4 ≤ (x-(1/2:ℝ))^2 + t^2) ↔
        (-2 < min (-(1/2) - r) (1/2 - r)) ∨
          (-(1/2) + r ≤ 1/2 - r ∧ -(1/2) + r < 2 ∧ -2 < 1/2 - r) ∨
          (1/2 + r ≤ -(1/2) - r ∧ 1/2 + r < 2 ∧ -2 < -(1/2) - r) ∨
          (max (-(1/2) + r) (1/2 + r) < 2) := by
      simpa only [sub_neg_eq_add, sub_zero] using two_slices (-(1/2:ℝ)) 0 (1/2) 0 t
    _ ↔ r < (3/2:ℝ) := by
      rw [min_eq_left (show -(1/2:ℝ) - r ≤ 1/2 - r by linarith),
        max_eq_right (show -(1/2:ℝ) + r ≤ 1/2 + r by linarith)]
      constructor
      · rintro (h | ⟨h, _, _⟩ | ⟨h, _, _⟩ | h) <;> linarith
      · intro h
        exact Or.inl (by linarith)
    _ ↔ Real.sqrt 7 / 2 < t := by
      have hs : (Real.sqrt 7 / 2)^2 = (7/4:ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
        norm_num
      rw [← sq_lt_sq₀ hr (by norm_num : (0:ℝ) ≤ 3/2),
        ← sq_lt_sq₀ (by positivity : 0 ≤ Real.sqrt 7 / 2) ht.le, hr_sq, hs]
      constructor <;> intro h <;> linarith

end OMA.Mo221238

theorem OMA.solution : type_of% @OMA.S_mo_221238.main := by
  exact ⟨Mo221238.uniform_feasible, Mo221238.projected_feasible,
    Mo221238.feasible_with_fixed_rows, Mo221238.one_dimension, Mo221238.two_slices,
    Mo221238.symmetric_two_rows⟩
