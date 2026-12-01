import OMAStatements.S_mo_277056

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_277056

private def flip {n : ℕ} (j : Fin n) (x : Bits n) : Bits n :=
  fun k => if k = j then !x k else x k

-- Summing over both orders of each pair doubles the original sum.
private lemma sum_eq_of_flip_add {n : ℕ} (j : Fin n) (f : Bits n → ℝ) (c : ℝ)
    (h : ∀ x, f x + f (flip j x) = c) :
    ∑ x, f x = (2 : ℝ) ^ n * c / 2 := by
  have involutive : Function.Involutive (flip j) := by
    intro x
    funext k
    by_cases hk : k = j <;> simp [flip, hk]
  have reindex : ∑ x, f (flip j x) = ∑ x, f x :=
    Equiv.sum_comp (involutive.toPerm (flip j)) f
  have paired : (∑ x, f x) + (∑ x, f x) = (2 : ℝ) ^ n * c := by
    conv_lhs =>
      arg 2
      rw [← reindex]
    rw [← Finset.sum_add_distrib]
    simp [h, Bits, nsmul_eq_mul]
  linarith

private lemma character_eq_prod {n : ℕ} (S : Finset (Fin n)) (x : Bits n) :
    character S x = ∏ j ∈ S, if x j then (-1 : ℝ) else 1 := by
  rw [← Finset.prod_filter, character, Finset.prod_const]

private lemma character_flip {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) (x : Bits n) :
    character S (flip j x) = -character S x := by
  have rest : (∏ k ∈ S.erase j, if flip j x k then (-1 : ℝ) else 1) =
      ∏ k ∈ S.erase j, if x k then (-1 : ℝ) else 1 := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [flip, (Finset.mem_erase.mp hk).1]
  rw [character_eq_prod, character_eq_prod,
    ← Finset.prod_erase_mul S (fun k => if flip j x k then (-1 : ℝ) else 1) hj,
    ← Finset.prod_erase_mul S (fun k => if x k then (-1 : ℝ) else 1) hj, rest]
  cases h : x j <;> simp [flip, h]

private lemma weighted_sum_zero {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (hj : j ∈ S) (hij : i ≠ j) :
    ∑ x : Bits n, character S x * (if x i then (2 : ℝ) ^ i.val else 0) = 0 := by
  simpa using sum_eq_of_flip_add j
    (fun x => character S x * (if x i then (2 : ℝ) ^ i.val else 0)) 0
    (fun x => by
      cases h : x i <;> simp [character_flip hj, flip, hij, h, neg_mul])

private lemma weighted_sum_singleton {n : ℕ} (i : Fin n) :
    ∑ x : Bits n, character {i} x * (if x i then (2 : ℝ) ^ i.val else 0) =
      (2 : ℝ) ^ n * (-(2 : ℝ) ^ i.val) / 2 := by
  apply sum_eq_of_flip_add i
  intro x
  cases h : x i <;> simp [character_eq_prod, flip, h]

private lemma measurement_eq_sum {n : ℕ} (S : Finset (Fin n)) :
    measurement S =
      ((∑ i : Fin n, ∑ x : Bits n, character S x *
          (if x i then (2 : ℝ) ^ i.val else 0)) / ((2 : ℝ) ^ n - 1)) / (2 : ℝ) ^ n := by
  unfold measurement ramp index
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
    ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma two_pow_sub_one_pos {n : ℕ} (hn : 0 < n) :
    0 < (2 : ℝ) ^ n - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne')

private lemma measurement_singleton (n : ℕ) (i : Fin n) :
    measurement ({i} : Finset (Fin n)) = -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) := by
  rw [measurement_eq_sum, Finset.sum_eq_single i, weighted_sum_singleton]
  · have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hd := (two_pow_sub_one_pos (Nat.zero_lt_of_lt i.isLt)).ne'
    field_simp
  · intro j _ hj
    exact weighted_sum_zero (Finset.mem_singleton_self i) hj
  · simp

private lemma measurement_zero (n : ℕ) (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    measurement S = 0 := by
  rw [measurement_eq_sum]
  have h : (∑ i : Fin n, ∑ x : Bits n, character S x *
      (if x i then (2 : ℝ) ^ i.val else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hle : S.card - 1 ≤ (S.erase i).card := Finset.pred_card_le_card_erase
    have hcard : 0 < (S.erase i).card := by
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    exact weighted_sum_zero hjS hji.symm
  rw [h, zero_div, zero_div]

private lemma zeroFraction_formula (n : ℕ) (hn : 0 < n) :
    zeroFraction n = 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1) := by
  classical
  let rows := (Finset.univ : Finset (Finset (Fin n))).erase ∅
  have hrows : rows.card + 1 = 2 ^ n := by
    simpa [rows] using Finset.card_erase_add_one (Finset.mem_univ (∅ : Finset (Fin n)))
  have hone : (rows.filter fun S => S.card = 1).card = n := by
    have heq : (rows.filter fun S => S.card = 1) =
        Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) := by
      ext S
      simp only [Finset.mem_filter, rows, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨And.right, fun h => ⟨by rintro rfl; simp at h, h⟩⟩
    rw [heq, Finset.univ_filter_card_eq, Finset.card_powersetCard]
    simp
  have hzero : (Finset.univ.filter fun S : Finset (Fin n) =>
      S.Nonempty ∧ measurement S = 0) = rows.filter (fun S => ¬ S.card = 1) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rows, Finset.mem_erase, and_true,
      ← Finset.nonempty_iff_ne_empty]
    refine and_congr_right fun hS => ⟨?_, ?_⟩
    · intro hz hcard
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [measurement_singleton] at hz
      have hd := two_pow_sub_one_pos hn
      exact (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)) hz
    · intro hcard
      have hpos := Finset.card_pos.mpr hS
      exact measurement_zero n S (by omega)
  have hc := Finset.card_filter_add_card_filter_not (s := rows) (fun S => S.card = 1)
  rw [hone, ← hzero] at hc
  have hcount := congrArg (fun m : ℕ => (m : ℝ)) ((congrArg (· + 1) hc).trans hrows)
  push_cast at hcount
  unfold zeroFraction
  have hcast : ((Finset.univ.filter fun S : Finset (Fin n) =>
      S.Nonempty ∧ measurement S = 0).card : ℝ) = (2 : ℝ) ^ n - 1 - n := by
    linarith
  rw [hcast, sub_div, div_self (two_pow_sub_one_pos hn).ne']

private lemma zeroFraction_tendsto : Tendsto zeroFraction atTop (𝓝 1) := by
  have hnum : Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)
  have hinv : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hden : Tendsto (fun n : ℕ => 1 - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 1) := by
    simpa using hinv.const_sub (1 : ℝ)
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((2 : ℝ) ^ n - 1)) atTop (𝓝 0) := by
    have h := hnum.div hden one_ne_zero
    rw [zero_div] at h
    apply h.congr
    intro n
    change ((n : ℝ) / (2 : ℝ) ^ n) / (1 - ((2 : ℝ) ^ n)⁻¹) = (n : ℝ) / ((2 : ℝ) ^ n - 1)
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← one_div, ← div_self hp, ← sub_div, div_div_div_cancel_right₀ hp]
  have hlimit : Tendsto (fun n : ℕ => 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1)) atTop (𝓝 1) := by
    simpa using hratio.const_sub (1 : ℝ)
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (zeroFraction_formula n hn).symm

end OMA.S_mo_277056

open OMA.S_mo_277056 in
theorem OMA.solution : type_of% @OMA.S_mo_277056.main :=
  ⟨measurement_singleton, measurement_zero, zeroFraction_formula, zeroFraction_tendsto⟩
