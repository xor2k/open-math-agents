import OMAStatements.S_mo_334543

/-!
For `d = 4`, adding the possible missing vertex factor identifies the
coefficients, up to a common factor, with weighted return walks at height two.
The missing factor can occur only at the midpoint and contributes at most
a linear factor in the semilength.

Beckman, Cook, Eikmeier, Hernandez-Torres and Junge (arXiv:1909.01722,
Lemma 14) obtain critical divergence of the weighted Catalan series via
meromorphicity. Here a bounded Green function gives a strict inequality
for the transfer operator and allows a decrease in the penalty.
-/

open scoped BigOperators ENNReal

namespace OMA

open S_mo_334543
open Finset

private def step (b : Bool) : ℤ := if b then 1 else -1

private def walkHeight {n : ℕ} (a : ℤ) (s : Fin n → Bool) (t : ℕ) : ℤ :=
  a + ∑ j : Fin n, if (j : ℕ) < t then step (s j) else 0

private theorem height_eq {k : ℕ} (s : Fin (2 * k) → Bool) (t : ℕ) :
    height s t = walkHeight 1 s t := rfl

@[simp] private theorem walkHeight_zero {n : ℕ} (a : ℤ) (s : Fin n → Bool) :
    walkHeight a s 0 = a := by
  simp [walkHeight]

private theorem walkHeight_succ {n : ℕ} (a : ℤ) (s : Fin n → Bool)
    {t : ℕ} (ht : t < n) :
    walkHeight a s (t + 1) = walkHeight a s t + step (s ⟨t, ht⟩) := by
  let j : Fin n := ⟨t, ht⟩
  have hj : (∑ i : Fin n, if i = j then step (s i) else 0) = step (s j) := by simp
  rw [walkHeight, walkHeight, ← hj, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp [j]
  · have hi : (i : ℕ) ≠ t := fun he => h (Fin.ext he)
    have he : ((i : ℕ) < t + 1) ↔ ((i : ℕ) < t) := by omega
    simp [he, h]

private theorem walkHeight_cons {n : ℕ} (a : ℤ) (b : Bool) (s : Fin n → Bool) (t : ℕ) :
    walkHeight a (Fin.cons b s) (t + 1) = walkHeight (a + step b) s t := by
  simp [walkHeight, Fin.sum_univ_succ, add_assoc]

private theorem walkHeight_snoc {n : ℕ} (a : ℤ) (b : Bool) (s : Fin n → Bool)
    {t : ℕ} (ht : t ≤ n) :
    walkHeight a (Fin.snoc s b) t = walkHeight a s t := by
  rw [walkHeight, walkHeight, Fin.sum_univ_castSucc]
  simp [show ¬ n < t by omega]

private theorem walkHeight_bounds {n : ℕ} (a : ℤ) (s : Fin n → Bool)
    (t m : ℕ) (ht : t + m ≤ n) :
    walkHeight a s t - (m : ℤ) ≤ walkHeight a s (t + m) ∧
      walkHeight a s (t + m) ≤ walkHeight a s t + (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    rw [← Nat.add_assoc, walkHeight_succ a s (t := t + m) (by omega)]
    cases s ⟨t + m, by omega⟩ <;> simp only [step, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_succ] <;> omega

private theorem height_bounds {k : ℕ} {s : Fin (2 * k) → Bool} (hs : s ∈ D k)
    {t : ℕ} (ht : t ≤ 2 * k) :
    1 ≤ height s t ∧ height s t ≤ 1 + (t : ℤ) ∧
      height s t ≤ 1 + ((2 * k - t : ℕ) : ℤ) := by
  obtain ⟨hend, hinside⟩ := (Finset.mem_filter.mp hs).2
  have hlo : 1 ≤ height s t := by
    rcases eq_or_lt_of_le ht with rfl | ht
    · omega
    by_cases hz : t = 0
    · simp [hz, height_eq]
    · have := hinside t ht (by omega)
      omega
  refine ⟨hlo, ?_, ?_⟩
  · simpa [height_eq] using (walkHeight_bounds 1 s 0 t (by omega)).2
  · have hb := (walkHeight_bounds 1 s t (2 * k - t) (by omega)).1
    rw [show t + (2 * k - t) = 2 * k by omega, ← height_eq, ← height_eq, hend] at hb
    omega

private noncomputable def vertex (ρ : ℝ) (x : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 + (x : ℝ) * ρ)⁻¹)

private noncomputable def q (ρ : ℝ) (x : ℤ) : ℝ≥0∞ :=
  if 2 ≤ x then 2 * vertex ρ x else 0

private def point (j : ℤ) (x : ℤ) : ℝ≥0∞ := if x = j then 1 else 0

private noncomputable def transfer (w : ℤ → ℝ≥0∞) (f : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ :=
  w x * (f (x + 1) + f (x - 1))

private noncomputable def walks (w : ℤ → ℝ≥0∞) (f : ℤ → ℝ≥0∞) : ℕ → ℤ → ℝ≥0∞
  | 0 => f
  | n + 1 => transfer w (walks w f n)

private theorem walks_sum (w f : ℤ → ℝ≥0∞) (n : ℕ) (x : ℤ) :
    walks w f n x = ∑ s : Fin n → Bool,
      (∏ t ∈ range n, w (walkHeight x s t)) * f (walkHeight x s n) := by
  induction n generalizing x with
  | zero =>
    simp [walks]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Finset.prod_range_succ', walkHeight_zero,
      walkHeight_cons, step, Bool.false_eq_true, if_false, if_true]
    have hmul (a b : ℝ≥0∞) : (a * w x) * b = w x * (a * b) := by ac_rfl
    simp only [hmul, ← Finset.mul_sum, ← ih, walks, transfer, mul_add, sub_eq_add_neg]

private theorem denom_pos {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℤ} (hx : 0 ≤ x) :
    0 < 2 + (x : ℝ) * ρ := by positivity

private theorem vertex_pos {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℤ} (hx : 0 ≤ x) :
    0 < vertex ρ x := ENNReal.ofReal_pos.mpr (inv_pos.mpr (denom_pos hρ hx))

private theorem vertex_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℤ} (hx : 0 ≤ x) :
    vertex ρ x ≤ 1 := by
  rw [vertex, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_le_one_iff₀]
  right
  have : 0 ≤ (x : ℝ) * ρ := by positivity
  linarith

private noncomputable def base (ρ : ℝ) (x : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 + (x : ℝ) * ρ)

private theorem base_mul_vertex {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℤ} (hx : 0 ≤ x) :
    base ρ x * vertex ρ x = 1 := by
  rw [base, vertex, ← ENNReal.ofReal_mul (denom_pos hρ hx).le,
    mul_inv_cancel₀ (denom_pos hρ hx).ne', ENNReal.ofReal_one]

private theorem base_ge_one {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℤ} (hx : 0 ≤ x) :
    1 ≤ base ρ x := by
  rw [base, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ (x : ℝ) * ρ := by positivity
  linarith

private theorem weight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ}
    (s : Fin (2 * k) → Bool) : 0 ≤ ω ρ s := by
  unfold ω
  apply Finset.prod_nonneg
  intro i _
  positivity

private theorem weight_eq_product {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ}
    {s : Fin (2 * k) → Bool} (hs : s ∈ D k) :
    ENNReal.ofReal (ω ρ s) =
      ∏ t ∈ range (2 * k + 1) with (height s t).toNat ∈ Icc 1 k,
        vertex ρ (height s t) := by
  unfold ω
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  calc
    _ = ∏ i ∈ Icc 1 k, ∏ t ∈ range (2 * k + 1) with (height s t).toNat = i,
          vertex ρ (i : ℤ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_const, zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by positivity)]
      simp only [vertex, Int.cast_natCast]
      congr 1
      unfold visits
      congr 1
      ext t
      simp only [Finset.mem_filter]
      have hh (ht : t ∈ range (2 * k + 1)) : 1 ≤ height s t :=
        (height_bounds hs (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp ht))).1
      constructor <;> rintro ⟨ht, he⟩ <;> exact ⟨ht, by have := hh ht; omega⟩
    _ = _ := by
      rw [Finset.prod_fiberwise_eq_prod_filter']
      apply Finset.prod_congr rfl
      intro t ht
      have hh := (height_bounds hs (t := t)
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))).1
      rw [Int.toNat_of_nonneg (by omega)]

/-- Only the midpoint can reach the omitted height `k + 1`. -/
private theorem weight_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ}
    {s : Fin (2 * k) → Bool} (hs : s ∈ D k) :
    (∏ t ∈ range (2 * k + 1), vertex ρ (height s t)) ≤ ENNReal.ofReal (ω ρ s) ∧
      ENNReal.ofReal (ω ρ s) ≤ base ρ ((k : ℤ) + 1) *
        (∏ t ∈ range (2 * k + 1), vertex ρ (height s t)) := by
  let good (t : ℕ) := (height s t).toNat ∈ Icc 1 k
  let bad := (range (2 * k + 1)).filter (fun t => ¬ good t)
  have hbad (t : ℕ) (ht : t ∈ bad) : t = k ∧ height s t = (k : ℤ) + 1 := by
    obtain ⟨ht, hg⟩ := Finset.mem_filter.mp ht
    have ht' := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    obtain ⟨hl, hll, hr⟩ := height_bounds hs ht'
    simp only [good, Finset.mem_Icc, not_and_or] at hg
    omega
  rw [weight_eq_product hρ hs, ← Finset.prod_filter_mul_prod_filter_not
    (range (2 * k + 1)) good (fun t => vertex ρ (height s t))]
  change _ * (∏ t ∈ bad, vertex ρ (height s t)) ≤ _ ∧
    _ ≤ _ * (_ * (∏ t ∈ bad, vertex ρ (height s t)))
  by_cases hk : k ∈ bad
  · have hb : bad = {k} := by
      ext t
      simp only [Finset.mem_singleton]
      exact ⟨fun ht => (hbad t ht).1, fun ht => ht.symm ▸ hk⟩
    rw [hb, Finset.prod_singleton, (hbad k hk).2]
    have hx : 0 ≤ (k : ℤ) + 1 := by omega
    exact ⟨mul_le_of_le_one_right' (vertex_le_one hρ hx), by
      rw [mul_left_comm, base_mul_vertex hρ hx, mul_one]⟩
  · have hb : bad = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
      hk ((hbad t ht).1 ▸ ht)
    rw [hb, Finset.prod_empty, mul_one]
    exact ⟨le_rfl, le_mul_of_one_le_left' (base_ge_one hρ (by omega))⟩

private noncomputable def completed (ρ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ s ∈ D k, (4 : ℝ≥0∞) ^ k * ∏ t ∈ range (2 * k + 1), vertex ρ (height s t)

private noncomputable def coefficient (ρ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (p ρ k * (4 : ℝ) ^ k)

private theorem coefficient_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    completed ρ k ≤ coefficient ρ k ∧
      coefficient ρ k ≤ base ρ ((k : ℤ) + 1) * completed ρ k := by
  have hsum : coefficient ρ k = ∑ s ∈ D k, (4 : ℝ≥0∞) ^ k * ENNReal.ofReal (ω ρ s) := by
    rw [coefficient, p, mul_comm, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun s _ => weight_nonneg hρ s)]
    norm_num [Finset.mul_sum]
  rw [hsum, completed, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun s hs => by
      gcongr
      exact (weight_bounds hρ hs).1
  · apply Finset.sum_le_sum
    intro s hs
    rw [mul_left_comm]
    gcongr
    exact (weight_bounds hρ hs).2

private def cap {k : ℕ} (s : Fin (2 * k) → Bool) : Fin (2 * (k + 1)) → Bool :=
  Fin.cons true (Fin.snoc s false)

private theorem cap_height {k : ℕ} (s : Fin (2 * k) → Bool) {t : ℕ}
    (ht : t ≤ 2 * k) : height (cap s) (t + 1) = walkHeight 2 s t := by
  rw [height_eq, cap, walkHeight_cons, walkHeight_snoc _ _ _ ht]
  rfl

private theorem cap_end {k : ℕ} (s : Fin (2 * k) → Bool) :
    height (cap s) (2 * (k + 1)) = walkHeight 2 s (2 * k) - 1 := by
  have hl : (cap s) ⟨2 * k + 1, by omega⟩ = false := by
    change (cap s) (Fin.last (2 * k)).succ = false
    exact (Fin.cons_succ (α := fun _ => Bool) true (Fin.snoc s false) _).trans
      (Fin.snoc_last (α := fun _ => Bool) false s)
  change walkHeight 1 (cap s) ((2 * k + 1) + 1) = _
  rw [walkHeight_succ _ _ (t := 2 * k + 1) (by omega), ← height_eq, cap_height s le_rfl, hl]
  rfl

private def valid {k : ℕ} (s : Fin (2 * k) → Bool) : Prop :=
  walkHeight 2 s (2 * k) = 2 ∧ ∀ t < 2 * k, 2 ≤ walkHeight 2 s t

private theorem cap_mem {k : ℕ} (s : Fin (2 * k) → Bool) :
    cap s ∈ D (k + 1) ↔ valid s := by
  simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, cap_end, valid]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨by omega, fun t ht => ?_⟩
    rw [← cap_height s (by omega)]
    exact h (t + 1) (by omega) (by omega)
  · rintro ⟨he, h⟩
    refine ⟨by omega, fun t ht hp => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [cap_height s (by omega)]
    by_cases hlt : t < 2 * k
    · exact h t hlt
    · rw [show t = 2 * k by omega, he]

private theorem cap_injective (k : ℕ) :
    Function.Injective (cap : (Fin (2 * k) → Bool) → _) := by
  intro s t h
  funext i
  simpa [cap] using congrFun h i.castSucc.succ

private theorem exists_cap {k : ℕ} {s : Fin (2 * (k + 1)) → Bool}
    (hs : s ∈ D (k + 1)) : ∃ t, cap t = s := by
  obtain ⟨he, hi⟩ := (Finset.mem_filter.mp hs).2
  have hb : s 0 = true := by
    have h := hi 1 (by omega) (by omega)
    rw [height_eq, walkHeight_succ 1 s (t := 0) (by omega), walkHeight_zero] at h
    change 2 ≤ 1 + step (s 0) at h
    cases hs0 : s 0 <;> simp [step, hs0] at *
  have hl : (Fin.tail s) (Fin.last (2 * k)) = false := by
    have h := hi (2 * k + 1) (by omega) (by omega)
    change walkHeight 1 s ((2 * k + 1) + 1) = 1 at he
    rw [walkHeight_succ 1 s (t := 2 * k + 1) (by omega), ← height_eq] at he
    change height s (2 * k + 1) + step ((Fin.tail s) (Fin.last (2 * k))) = 1 at he
    cases hlast : (Fin.tail s) (Fin.last (2 * k))
    · rfl
    · simp [step, hlast] at he
      omega
  refine ⟨Fin.init (Fin.tail s), ?_⟩
  have hr : Fin.snoc (Fin.init (Fin.tail s)) false = (Fin.tail s : Fin (2 * k + 1) → Bool) := by
    exact hl ▸ (Fin.snoc_init_self (q := Fin.tail s))
  calc
    cap (Fin.init (Fin.tail s)) = Fin.cons true (Fin.tail s) :=
      congrArg (fun r : Fin (2 * k + 1) → Bool => Fin.cons (α := fun _ => Bool) true r) hr
    _ = s := hb ▸ Fin.cons_self_tail s

private noncomputable def loopFactor (ρ : ℝ) : ℝ≥0∞ :=
  2 * vertex ρ 1 ^ 2 * q ρ 2

private theorem normalized_cap (ρ : ℝ) {k : ℕ} {s : Fin (2 * k) → Bool}
    (hs : valid s) :
    (4 : ℝ≥0∞) ^ (k + 1) * (∏ t ∈ range (2 * (k + 1) + 1), vertex ρ (height (cap s) t)) =
      loopFactor ρ * ∏ t ∈ range (2 * k), q ρ (walkHeight 2 s t) := by
  obtain ⟨he, hi⟩ := hs
  have hp :
      (∏ t ∈ range (2 * k), q ρ (walkHeight 2 s t)) =
        (4 : ℝ≥0∞) ^ k * ∏ t ∈ range (2 * k), vertex ρ (height (cap s) (t + 1)) := by
    have hh : (∏ _ ∈ range (2 * k), (2 : ℝ≥0∞)) = (4 : ℝ≥0∞) ^ k := by
      rw [Finset.prod_const, Finset.card_range, pow_mul]
      norm_num
    rw [← hh, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    rw [cap_height s (by have := Finset.mem_range.mp ht; omega),
      q, if_pos (hi t (Finset.mem_range.mp ht))]
  have hz : height (cap s) 0 = 1 := by simp [height_eq]
  have hlast : height (cap s) (2 * k + 1) = 2 := (cap_height s le_rfl).trans he
  have hend : height (cap s) (2 * k + 1 + 1) = 1 := by
    change height (cap s) (2 * (k + 1)) = 1
    rw [cap_end, he]
    norm_num
  change (4 : ℝ≥0∞) ^ (k + 1) *
    (∏ t ∈ range ((2 * k + 1 + 1) + 1), vertex ρ (height (cap s) t)) = _
  rw [Finset.prod_range_succ' _ (2 * k + 1 + 1), Finset.prod_range_succ _ (2 * k + 1),
    Finset.prod_range_succ _ (2 * k), hz, hlast, hend, hp, loopFactor, q, if_pos le_rfl,
    pow_succ, pow_two]
  ring

/-- Deleting the first and last steps gives a return walk starting at height two. -/
private theorem completed_eq (ρ : ℝ) (k : ℕ) :
    completed ρ (k + 1) = loopFactor ρ * walks (q ρ) (point 2) (2 * k) 2 := by
  classical
  rw [completed, walks_sum, Finset.mul_sum]
  let weight (s : Fin (2 * k) → Bool) := ∏ t ∈ range (2 * k), q ρ (walkHeight 2 s t)
  have hsum : (∑ s : Fin (2 * k) → Bool, loopFactor ρ *
      (weight s * point 2 (walkHeight 2 s (2 * k)))) =
        ∑ s ∈ Finset.univ.filter valid, loopFactor ρ * weight s := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : valid s
    · simp [hs, point, hs.1]
    · simp only [hs, if_false]
      by_cases he : walkHeight 2 s (2 * k) = 2
      · have hb : ∃ t < 2 * k, ¬ 2 ≤ walkHeight 2 s t := by
          simpa [valid, he] using hs
        obtain ⟨t, ht, h⟩ := hb
        have hw : weight s = 0 := Finset.prod_eq_zero (Finset.mem_range.mpr ht) (by simp [q, h])
        simp [hw]
      · simp [point, he]
  change _ = ∑ s : Fin (2 * k) → Bool, loopFactor ρ *
    (weight s * point 2 (walkHeight 2 s (2 * k)))
  rw [hsum]
  symm
  apply Finset.sum_nbij cap
  · intro s hs
    exact (cap_mem s).mpr (Finset.mem_filter.mp hs).2
  · exact (cap_injective k).injOn
  · intro s hs
    obtain ⟨t, rfl⟩ := exists_cap hs
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cap_mem t).mp hs⟩, rfl⟩
  · intro s hs
    exact (normalized_cap ρ (Finset.mem_filter.mp hs).2).symm

private theorem q_eq {ρ : ℝ} {x : ℤ} (hx : 2 ≤ x) :
    q ρ x = ENNReal.ofReal (2 / (2 + (x : ℝ) * ρ)) := by
  rw [q, if_pos hx, vertex, div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num)]
  norm_num

private theorem q_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℤ) (hx : 2 ≤ x) : 0 < q ρ x := by
  rw [q, if_pos hx]
  exact ENNReal.mul_pos_iff.mpr ⟨by norm_num, vertex_pos hρ (by omega)⟩

private theorem q_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℤ) : q ρ x ≤ 1 := by
  by_cases hx : 2 ≤ x
  · rw [q_eq hx, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (denom_pos hρ (by omega))]
    have : 0 ≤ (x : ℝ) * ρ := by positivity
    linarith
  · simp [q, hx]

private theorem loopFactor_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < loopFactor ρ :=
  ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr
    ⟨by norm_num, ENNReal.pow_pos (vertex_pos hρ (by norm_num)) _⟩, q_pos hρ 2 le_rfl⟩

private theorem loopFactor_lt_top (ρ : ℝ) : loopFactor ρ < ∞ := by
  rw [loopFactor, q_eq (ρ := ρ) (x := 2) le_rfl, vertex]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) ENNReal.ofReal_lt_top

private theorem F_eq_shift (ρ : ℝ) : F 4 ρ = ∑' k : ℕ, coefficient ρ (k + 1) := by
  unfold F
  rw [tsum_eq_zero_add' ENNReal.summable]
  norm_num [coefficient]

private theorem walks_parity (w : ℤ → ℝ≥0∞) (n : ℕ) (x : ℤ)
    (h : (x + (n : ℤ)) % 2 ≠ 0) : walks w (point 2) n x = 0 := by
  induction n generalizing x with
  | zero =>
    have hx : x ≠ 2 := by omega
    simp [walks, point, hx]
  | succ n ih =>
    rw [walks, transfer, ih (x + 1) (by omega), ih (x - 1) (by omega), add_zero, mul_zero]

private noncomputable def green (w f : ℤ → ℝ≥0∞) (x : ℤ) :=
  ∑' n, walks w f n x

private theorem green_loop_finite {ρ : ℝ} (hρ : 0 ≤ ρ) (hF : F 4 ρ < ∞) :
    green (q ρ) (point 2) 2 < ∞ := by
  have hsum : (∑' k : ℕ, completed ρ (k + 1)) < ∞ := by
    rw [F_eq_shift] at hF
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => (coefficient_bounds hρ _).1) hF
  simp_rw [completed_eq, ENNReal.tsum_mul_left] at hsum
  have he := ENNReal.lt_top_of_mul_ne_top_right hsum.ne (loopFactor_pos hρ).ne'
  unfold green
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  simp only [show ∀ n : ℕ, walks (q ρ) (point 2) (2 * n + 1) 2 = 0 from
    fun n => walks_parity _ _ _ (by omega), tsum_zero, add_zero]
  exact he

private theorem transfer_mono (w : ℤ → ℝ≥0∞) : Monotone (transfer w) := by
  intro f g h x
  exact mul_le_mul_right (add_le_add (h (x + 1)) (h (x - 1))) _

private theorem transfer_scale (w f : ℤ → ℝ≥0∞) (c : ℝ≥0∞) (x : ℤ) :
    transfer w (fun y => c * f y) x = c * transfer w f x := by
  simp only [transfer, ← mul_add]
  ac_rfl

private theorem walks_mono (w : ℤ → ℝ≥0∞) (n : ℕ) :
    Monotone (fun f => walks w f n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => transfer_mono w (ih h)

private theorem walks_scale (w f : ℤ → ℝ≥0∞) (c : ℝ≥0∞) (n : ℕ) (x : ℤ) :
    walks w (fun y => c * f y) n x = c * walks w f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walks, transfer, ih, ← mul_add]
    ac_rfl

private theorem walks_add (w f : ℤ → ℝ≥0∞) (m n : ℕ) :
    walks w f (m + n) = walks w (walks w f n) m := by
  induction m with
  | zero => simp [walks]
  | succ m ih => rw [Nat.succ_add, walks, walks, ih]

private theorem green_eq (w f : ℤ → ℝ≥0∞) (x : ℤ) :
    green w f x = f x + transfer w (green w f) x := by
  unfold green
  conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [walks, transfer, ENNReal.tsum_add, ENNReal.tsum_mul_left]

private theorem walks_up_pos {w : ℤ → ℝ≥0∞} (hw : ∀ x, 2 ≤ x → 0 < w x)
    (m : ℕ) (x : ℤ) (hx : 2 ≤ x) :
    0 < walks w (point (x + (m : ℤ))) m x := by
  induction m generalizing x with
  | zero => simp [point, walks]
  | succ m ih =>
    have hup := ih (x + 1) (by omega)
    rw [walks, transfer, Nat.cast_succ, show x + ((m : ℤ) + 1) = x + 1 + (m : ℤ) by omega]
    exact ENNReal.mul_pos_iff.mpr ⟨hw x hx, hup.trans_le le_self_add⟩

private theorem walks_down_pos {w : ℤ → ℝ≥0∞} (hw : ∀ x, 2 ≤ x → 0 < w x)
    (m : ℕ) : 0 < walks w (point 2) m ((m : ℤ) + 2) := by
  induction m with
  | zero => simp [point, walks]
  | succ m ih =>
    rw [walks, transfer, show ((m + 1 : ℕ) : ℤ) + 2 - 1 = (m : ℤ) + 2 by omega]
    exact ENNReal.mul_pos_iff.mpr ⟨hw _ (by omega), ih.trans_le le_add_self⟩

private theorem scaled_point_le (f : ℤ → ℝ≥0∞) (j : ℤ) :
    (fun x => f j * point j x) ≤ f := by
  intro x
  by_cases h : x = j
  · simp [point, h]
  · simp [point, h]

/-- Prepending and appending monotone walks reduces each Green entry to the
return series at height two. -/
private theorem green_entry_finite {w : ℤ → ℝ≥0∞}
    (hpos : ∀ x, 2 ≤ x → 0 < w x) (hzero : ∀ x < 2, w x = 0)
    (h : green w (point 2) 2 < ∞) (x j : ℤ) (hj : 2 ≤ j) :
    green w (point j) x < ∞ := by
  by_cases hx : 2 ≤ x
  · let i := (x - 2).toNat
    let l := (j - 2).toNat
    have hi : 2 + (i : ℤ) = x := by dsimp [i]; omega
    have hl : (l : ℤ) + 2 = j := by dsimp [l]; omega
    let a := walks w (point x) i 2
    let b := walks w (point 2) l j
    have ha : 0 < a := by
      dsimp [a]
      rw [← hi]
      exact walks_up_pos hpos i 2 le_rfl
    have hb : 0 < b := by
      dsimp [b]
      rw [← hl]
      exact walks_down_pos hpos l
    have hbound (n : ℕ) : b * walks w (point j) n x ≤ walks w (point 2) (n + l) x := by
      rw [walks_add, ← walks_scale]
      exact walks_mono w n (scaled_point_le (walks w (point 2) l) j) x
    have hf (n : ℕ) : a * (b * walks w (point j) n x) ≤
        walks w (point 2) (i + (n + l)) 2 := calc
      _ ≤ walks w (point 2) (n + l) x * a := by
        rw [mul_comm _ a]
        exact mul_le_mul_right (hbound n) _
      _ = walks w (fun y => walks w (point 2) (n + l) x * point x y) i 2 :=
        (walks_scale _ _ _ _ _).symm
      _ ≤ walks w (walks w (point 2) (n + l)) i 2 :=
        walks_mono w i (scaled_point_le (walks w (point 2) (n + l)) x) 2
      _ = _ := congrFun (walks_add w (point 2) i (n + l)).symm 2
    have hfin : a * (b * green w (point j) x) < ∞ := calc
      _ = ∑' n, a * (b * walks w (point j) n x) := by
        rw [green, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ∑' n, walks w (point 2) (i + (n + l)) 2 := ENNReal.tsum_le_tsum hf
      _ ≤ green w (point 2) 2 :=
        ENNReal.tsum_comp_le_tsum_of_injective (fun m n hmn => by omega) _
      _ < ∞ := h
    exact ENNReal.lt_top_of_mul_ne_top_right
      (ENNReal.lt_top_of_mul_ne_top_right hfin.ne ha.ne').ne hb.ne'
  · have hz (n : ℕ) : walks w (point j) n x = 0 := by
      cases n with
      | zero => simp [walks, point, show x ≠ j by omega]
      | succ n => simp [walks, transfer, hzero x (by omega)]
    simp [green, hz]

private theorem walks_finset_sum {ι : Type*} (w : ℤ → ℝ≥0∞) (s : Finset ι)
    (f : ι → ℤ → ℝ≥0∞) (n : ℕ) (x : ℤ) :
    walks w (fun y => ∑ j ∈ s, f j y) n x = ∑ j ∈ s, walks w (f j) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walks, transfer, ih, ← Finset.sum_add_distrib, Finset.mul_sum]

private noncomputable def forcing (M x : ℤ) : ℝ≥0∞ :=
  if x ∈ Icc 2 M then 2 else 0

private theorem green_forcing_finite {w : ℤ → ℝ≥0∞}
    (hpos : ∀ x, 2 ≤ x → 0 < w x) (hzero : ∀ x < 2, w x = 0)
    (h : green w (point 2) 2 < ∞) (M x : ℤ) :
    green w (forcing M) x < ∞ := by
  have hb : forcing M = fun y => ∑ j ∈ Icc (2 : ℤ) M, 2 * point j y := by
    funext y
    simp [forcing, point, mul_ite]
  rw [hb, green]
  simp_rw [walks_finset_sum, walks_scale]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply ENNReal.sum_lt_top.mpr
  intro j hj
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (by norm_num)
    (green_entry_finite hpos hzero h x j (Finset.mem_Icc.mp hj).1)

private theorem q_half_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℤ} (hx : 2 ≤ x)
    (hprod : 6 ≤ (x : ℝ) * ρ) : q ρ x * 2 ≤ ENNReal.ofReal (1 / 2) := by
  rw [q_eq hx, ← show ENNReal.ofReal 2 = 2 by norm_num,
    ← ENNReal.ofReal_mul' (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm, ← mul_div_assoc, div_le_iff₀ (denom_pos hρ (by omega))]
  linarith

private theorem q_small_at_large_heights {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℤ, ∀ x ∉ Icc (2 : ℤ) M, q ρ x * 2 ≤ ENNReal.ofReal (1 / 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / ρ)
  refine ⟨N, fun x hx => ?_⟩
  by_cases hx2 : 2 ≤ x
  · have hxN : (N : ℤ) < x := by
      simp only [Finset.mem_Icc, hx2, true_and, not_le] at hx
      exact hx
    have hprod : 6 ≤ (x : ℝ) * ρ := by
      have hNx : (N : ℝ) < (x : ℝ) := by exact_mod_cast hxN
      exact (lt_of_lt_of_le ((div_lt_iff₀ hρ).mp hN)
        (mul_le_mul_of_nonneg_right hNx.le hρ.le)).le
    exact q_half_bound hρ.le hx2 hprod
  · simp [q, hx2]

/-- The Green function of a source on a finite interval is uniformly bounded,
since outside the interval the transfer has row sum at most one half.
Adding a constant gives slack on the entire half-line. -/
private theorem bounded_potential {ρ : ℝ} (hρ : 0 < ρ)
    (h : green (q ρ) (point 2) 2 < ∞) :
    ∃ (f : ℤ → ℝ≥0∞) (C : ℝ≥0∞), C < ∞ ∧
      (∀ x, 1 ≤ f x) ∧ (∀ x, f x ≤ C) ∧
      ∀ x, transfer (q ρ) f x + ENNReal.ofReal (1 / 2) ≤ f x := by
  obtain ⟨M, hsmall⟩ := q_small_at_large_heights hρ
  let g := green (q ρ) (forcing M)
  let B := ∑ x ∈ Icc (2 : ℤ) M, g x
  have hB : B < ∞ := ENNReal.sum_lt_top.mpr fun x _ =>
    green_forcing_finite (q_pos hρ.le) (fun y hy => by simp [q, not_le.mpr hy]) h M x
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hhalfadd : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P (n : ℕ) (x : ℤ) := ∑ m ∈ range n, walks (q ρ) (forcing M) m x
  have hP_succ (n : ℕ) (x : ℤ) : P (n + 1) x = forcing M x + transfer (q ρ) (P n) x := by
    simp only [P, Finset.sum_range_succ', walks, transfer, add_comm]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have hP (n : ℕ) (x : ℤ) : P n x ≤ B := by
    induction n generalizing x with
    | zero => simp [P]
    | succ n ih =>
      by_cases hx : x ∈ Icc (2 : ℤ) M
      · calc
          P (n + 1) x ≤ g x := ENNReal.sum_le_tsum _
          _ ≤ B := Finset.single_le_sum (f := g) (fun _ _ => zero_le) hx
      · rw [hP_succ, forcing, if_neg hx, zero_add, transfer]
        calc
          _ ≤ q ρ x * (B + B) := mul_le_mul_right (add_le_add (ih _) (ih _)) _
          _ = q ρ x * 2 * B := by rw [← two_mul, mul_assoc]
          _ ≤ B := mul_le_of_le_one_left' ((hsmall x hx).trans hhalf)
  have hg (x : ℤ) : g x ≤ B := by
    change (∑' n, walks (q ρ) (forcing M) n x) ≤ B
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun n => hP n x
  refine ⟨fun x => g x + 1, B + 1, ENNReal.add_lt_top.mpr ⟨hB, by norm_num⟩,
    fun _ => le_add_self, fun x => add_le_add_left (hg x) _, ?_⟩
  intro x
  have he : transfer (q ρ) (fun y => g y + 1) x = transfer (q ρ) g x + q ρ x * 2 := by
    simp only [transfer]
    ring
  have hf : g x = forcing M x + transfer (q ρ) g x := green_eq _ _ _
  have hslack : q ρ x * 2 + ENNReal.ofReal (1 / 2) ≤ forcing M x + 1 := by
    by_cases hx : x ∈ Icc (2 : ℤ) M
    · rw [forcing, if_pos hx]
      exact add_le_add (by simpa using mul_le_mul_left (q_le_one hρ.le x) 2) hhalf
    · rw [forcing, if_neg hx, zero_add, ← hhalfadd]
      exact add_le_add_left (hsmall x hx) _
  calc
    _ = transfer (q ρ) g x + (q ρ x * 2 + ENNReal.ofReal (1 / 2)) := by rw [he, add_assoc]
    _ ≤ transfer (q ρ) g x + (forcing M x + 1) := add_le_add_right hslack _
    _ = g x + 1 := by rw [hf]; ac_rfl

private theorem walks_le_geometric {w f : ℤ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ x, transfer w f x ≤ a * f x) (n : ℕ) (x : ℤ) :
    walks w f n x ≤ a ^ n * f x := by
  induction n generalizing x with
  | zero => simp [walks]
  | succ n ih =>
    calc
      walks w f (n + 1) x = transfer w (walks w f n) x := rfl
      _ ≤ transfer w (fun y => a ^ n * f y) x := transfer_mono w ih x
      _ = a ^ n * transfer w f x := transfer_scale _ _ _ _
      _ ≤ a ^ (n + 1) * f x := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_right (h x) _

private theorem F_finite_of_geometric {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (ha' : a < 1)
    {f : ℤ → ℝ≥0∞} (h1 : ∀ x, 1 ≤ f x) (hfin : f 2 < ∞)
    (h : ∀ x, transfer (q ρ) f x ≤ ENNReal.ofReal a * f x) :
    F 4 ρ < ∞ := by
  have hpoint : point 2 ≤ f := by
    intro x
    by_cases hx : x = 2 <;> simp [point, hx, h1]
  have hw (n : ℕ) : walks (q ρ) (point 2) n 2 ≤ ENNReal.ofReal a ^ n * f 2 :=
    (walks_mono (q ρ) n hpoint 2).trans (walks_le_geometric h n 2)
  let g (k : ℕ) : ℝ := (2 + ((k : ℝ) + 2) * ρ) * (a * a) ^ k
  have hg (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hr : a * a < 1 := (mul_le_mul_of_nonneg_right ha'.le ha).trans_lt (by simpa)
  have hs : Summable g := by
    have hs0 := summable_geometric_of_lt_one (show 0 ≤ a * a by positivity) hr
    have hs1 : Summable (fun k : ℕ => (k : ℝ) * (a * a) ^ k) := by
      have hn : ‖a * a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hr
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hn
    refine ((hs0.mul_left (2 + 2 * ρ)).add (hs1.mul_left ρ)).congr ?_
    intro k
    dsimp [g]
    ring
  have hg' (k : ℕ) :
      ENNReal.ofReal (g k) = base ρ (((k + 1 : ℕ) : ℤ) + 1) * ENNReal.ofReal a ^ (2 * k) := by
    dsimp [g, base]
    rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity), pow_mul, pow_two]
    push_cast
    congr 1
    ring
  rw [F_eq_shift]
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (g k) * (loopFactor ρ * f 2) := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        coefficient ρ (k + 1) ≤ base ρ (((k + 1 : ℕ) : ℤ) + 1) * completed ρ (k + 1) :=
          (coefficient_bounds hρ _).2
        _ ≤ base ρ (((k + 1 : ℕ) : ℤ) + 1) *
            (loopFactor ρ * (ENNReal.ofReal a ^ (2 * k) * f 2)) := by
          rw [completed_eq]
          exact mul_le_mul_right (mul_le_mul_right (hw _) _) _
        _ = _ := by rw [hg']; ac_rfl
    _ < ∞ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hg hs]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (loopFactor_lt_top ρ) hfin)

private theorem F_large_finite : F 4 3 < ∞ := by
  refine F_finite_of_geometric (a := 1 / 2) (f := fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => le_rfl) (by norm_num) ?_
  intro x
  change q 3 x * (1 + 1) ≤ ENNReal.ofReal (1 / 2) * 1
  rw [one_add_one_eq_two, mul_one]
  by_cases hx : 2 ≤ x
  · have hx' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    exact q_half_bound (by norm_num) hx (by linarith)
  · simp [q, hx]

private theorem q_reduce {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℤ) :
    ENNReal.ofReal a * q (a * ρ) x ≤ q ρ x := by
  by_cases hx : 2 ≤ x
  · rw [q_eq (ρ := a * ρ) hx, q_eq (ρ := ρ) hx, ← ENNReal.ofReal_mul ha]
    apply ENNReal.ofReal_le_ofReal
    have hx' : 0 ≤ x := by omega
    rw [← mul_div_assoc, div_le_div_iff₀ (denom_pos (mul_nonneg ha hρ) hx') (denom_pos hρ hx')]
    nlinarith only [ha']
  · simp [q, hx]

/-- The uniform slack absorbs the increase in weights when the penalty
is multiplied by a suitable number below one. -/
private theorem F_finite_at_smaller {ρ : ℝ} (hρ : 0 < ρ) (hF : F 4 ρ < ∞) :
    ∃ r : ℝ, 0 ≤ r ∧ r < ρ ∧ F 4 r < ∞ := by
  obtain ⟨f, C, hC, h1, hb, hslack⟩ := bounded_potential hρ (green_loop_finite hρ.le hF)
  let c := C.toReal + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : 0 < c + 1 / 2 := by positivity
  let a := Real.sqrt (c / (c + 1 / 2))
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hc hcd)
  have hsq : a ^ 2 = c / (c + 1 / 2) := Real.sq_sqrt (div_nonneg hc.le hcd.le)
  have ha' : a < 1 := by
    have hh := (div_lt_one hcd).mpr (show c < c + 1 / 2 by linarith)
    by_contra! h
    have hp := mul_le_mul h h (show (0 : ℝ) ≤ 1 by norm_num) ha.le
    nlinarith only [hp, hsq, hh]
  have hr : 0 ≤ a * ρ := mul_nonneg ha.le hρ.le
  have hff (x : ℤ) : f x < ∞ := (hb x).trans_lt hC
  refine ⟨a * ρ, hr, by simpa using mul_lt_mul_of_pos_right ha' hρ,
    F_finite_of_geometric hr ha.le ha' h1 (hff 2) ?_⟩
  intro x
  let t := transfer (q ρ) f x
  let t' := transfer (q (a * ρ)) f x
  have ht : t ≤ f x := le_self_add.trans (hslack x)
  have htf : t < ∞ := ht.trans_lt (hff x)
  have ht'f : t' < ∞ := ENNReal.mul_lt_top ((q_le_one hr x).trans_lt (by norm_num))
    (ENNReal.add_lt_top.mpr ⟨hff (x + 1), hff (x - 1)⟩)
  have ht' : ENNReal.ofReal a * t' ≤ t := by
    dsimp [t, t', transfer]
    rw [← mul_assoc]
    exact mul_le_mul_left (q_reduce hρ.le ha.le ha'.le x) _
  have htr' : a * t'.toReal ≤ t.toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] using ENNReal.toReal_mono htf.ne ht'
  have htr : t.toReal + 1 / 2 ≤ (f x).toReal := by
    have h0 := ENNReal.toReal_mono (hff x).ne (hslack x)
    change (t + ENNReal.ofReal (1 / 2)).toReal ≤ _ at h0
    rw [ENNReal.toReal_add htf.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at h0
    exact h0
  have htc : t.toReal ≤ c := le_trans (ENNReal.toReal_mono hC.ne (ht.trans (hb x))) (by
    dsimp [c]
    linarith)
  have hta : t.toReal ≤ a ^ 2 * (f x).toReal := by
    rw [hsq, div_mul_eq_mul_div, le_div_iff₀ hcd]
    have hleft := mul_nonneg hc.le (sub_nonneg.mpr htr)
    have hright := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (sub_nonneg.mpr htc)
    nlinarith only [hleft, hright]
  change t' ≤ ENNReal.ofReal a * f x
  apply (ENNReal.toReal_le_toReal ht'f.ne
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hff x)).ne).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  exact (mul_le_mul_iff_right₀ ha).mp (calc
    a * t'.toReal ≤ t.toReal := htr'
    _ ≤ a ^ 2 * (f x).toReal := hta
    _ = a * (a * (f x).toReal) := by ring)

private theorem F_zero_infinite : ¬ F 4 0 < ∞ := by
  intro h
  have hfin := green_loop_finite (by norm_num) h
  have h2 : q 0 2 = 1 := by rw [q_eq (by norm_num)]; norm_num
  have h3 : q 0 3 = 1 := by rw [q_eq (by norm_num)]; norm_num
  have hlo (n : ℕ) : 1 ≤ walks (q 0) (point 2) (2 * n) 2 := by
    induction n with
    | zero => simp [walks, point]
    | succ n ih =>
      let g := walks (q 0) (point 2) (2 * n)
      change 1 ≤ transfer (q 0) (transfer (q 0) g) 2
      rw [transfer, h2, one_mul]
      calc
        1 ≤ transfer (q 0) g 3 := by
          rw [transfer, h3, one_mul]
          exact ih.trans le_add_self
        _ ≤ _ := le_self_add
  have htop : ∞ ≤ green (q 0) (point 2) 2 := calc
    ∞ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' n : ℕ, walks (q 0) (point 2) (2 * n) 2 := ENNReal.tsum_le_tsum hlo
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (fun m n hmn => by omega) _
  exact (not_lt_of_ge htop) hfin

end OMA

open OMA.S_mo_334543

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334543.main) := by
  intro h
  have hF := h 4 (by norm_num)
  have hne : {r : ℝ | 0 ≤ r ∧ F 4 r < ∞}.Nonempty :=
    ⟨3, by norm_num, F_large_finite⟩
  have hρ : 0 ≤ ρc 4 := le_csInf hne fun _ hr => hr.1
  have hρ' : 0 < ρc 4 := by
    rcases eq_or_lt_of_le hρ with he | hp
    · exact (F_zero_infinite (he.symm ▸ hF)).elim
    · exact hp
  obtain ⟨r, hr, hr', hrfin⟩ := F_finite_at_smaller hρ' hF
  have hle : ρc 4 ≤ r := csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hr, hrfin⟩
  exact (not_lt_of_ge hle) hr'
