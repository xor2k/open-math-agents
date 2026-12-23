import OMAStatements.S_mo_158286
import Mathlib.Tactic

namespace SchubertProof

open OMA.S_mo_158286 MvPolynomial
noncomputable section

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℤ

variable {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)

abbrev nxt : Fin n := ⟨i.val + 1, hi⟩
abbrev root := (X i - X (nxt i hi) : P n)
abbrev s := rename (R := ℤ) (swapAdj i hi)

lemma distinct : i ≠ nxt i hi := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma regular : root i hi ≠ 0 :=
  sub_ne_zero.mpr (X_injective.ne (distinct i hi))

lemma telescope (x y : P n) (m : ℕ → ℕ → P n)
    (hx : ∀ p q, x * m p q = m (p + 1) q)
    (hy : ∀ p q, y * m p q = m p (q + 1)) (a b : ℕ) (h : b < a) :
    (x - y) * (∑ r ∈ Finset.range (a - b), m (a - 1 - r) (b + r)) =
      m a b - m b a := by
  rw [Finset.mul_sum]
  let F := fun r => m (a - r) (b + r)
  calc
    _ = ∑ r ∈ Finset.range (a - b), (F r - F (r + 1)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      dsimp [F]
      rw [sub_mul, hx, hy, show a - 1 - r + 1 = a - r by omega,
        show a - 1 - r = a - (r + 1) by omega, Nat.add_assoc]
    _ = _ := by
      rw [Finset.sum_range_sub']
      dsimp [F]
      rw [show a - (a - b) = b by omega, show b + (a - b) = a by omega]

lemma mono (d : Fin n →₀ ℕ) :
    root i hi * dividedDiffMonomial i hi d =
      monomial d (1 : ℤ) - s i hi (monomial d 1) := by
  let j := nxt i hi
  have hij : i ≠ j := distinct i hi
  let m := fun p q => monomial ((d.update i p).update j q) (1 : ℤ)
  have hx : ∀ p q, X i * m p q = m (p + 1) q := by
    intro p q
    dsimp [m]
    rw [X, monomial_mul, one_mul]
    apply congrArg (fun e => monomial e (1 : ℤ))
    ext k
    by_cases h : k = i
    · subst k
      simp [Finsupp.coe_update, hij, Nat.add_comm]
    · simp [Finsupp.coe_update, Function.update_apply, h]
  have hy : ∀ p q, X j * m p q = m p (q + 1) := by
    intro p q
    dsimp [m]
    rw [X, monomial_mul, one_mul]
    apply congrArg (fun e => monomial e (1 : ℤ))
    ext k
    by_cases h : k = j
    · subst k
      simp [Finsupp.coe_update, Nat.add_comm]
    · simp [Finsupp.coe_update, Function.update_apply, h]
  have h₁ : m (d i) (d j) = monomial d 1 := by
    simp [m]
  have h₂ : m (d j) (d i) = s i hi (monomial d 1) := by
    change monomial ((d.update i (d j)).update j (d i)) (1 : ℤ) = rename (Equiv.swap i j) (monomial d (1 : ℤ))
    rw [rename_monomial]
    apply congrArg (fun e => monomial e (1 : ℤ))
    ext k
    rw [Finsupp.mapDomain_equiv_apply]
    by_cases h : k = j
    · subst k
      simp
    · by_cases g : k = i
      · subst k
        simp [hij]
      · simp [h, g, Equiv.swap_apply_of_ne_of_ne g h]
  rw [← h₂, ← h₁]
  change (X i - X j) *
    (if d j < d i then ∑ r ∈ Finset.range (d i - d j), m (d i - 1 - r) (d j + r)
     else if d i < d j then -∑ r ∈ Finset.range (d j - d i), m (d i + r) (d j - 1 - r)
     else 0) = _
  split_ifs with h g
  · exact telescope _ _ m hx hy _ _ h
  · rw [mul_neg, ← neg_mul, neg_sub]
    exact telescope _ _ (fun p q => m q p) (fun p q => hy q p) (fun p q => hx q p) _ _ g
  · rw [show d i = d j by omega, mul_zero, sub_self]

lemma fund (f : P n) :
    root i hi * dividedDiff i hi f = f - s i hi f := by
  unfold dividedDiff
  rw [Finset.mul_sum]
  calc
    _ = ∑ d ∈ f.support, (monomial d (f.coeff d) - s i hi (monomial d (f.coeff d))) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_left_comm, mono, mul_sub]
      simp only [s, rename_monomial, C_mul_monomial, mul_one]
    _ = _ := by rw [Finset.sum_sub_distrib, ← map_sum, ← f.as_sum]

lemma kernel (f : P n) : dividedDiff i hi f = 0 ↔ s i hi f = f := by
  rw [← mul_right_inj' (regular i hi), fund, mul_zero, sub_eq_zero, eq_comm]

lemma fixed (f : P n) : s i hi (dividedDiff i hi f) = dividedDiff i hi f := by
  have inv : s i hi (s i hi f) = f := by
    unfold s swapAdj
    rw [rename_rename, show (Equiv.swap i (nxt i hi) ∘ Equiv.swap i (nxt i hi)) = id
      from funext fun x => by simp, rename_id]
    rfl
  have neg : s i hi (root i hi) = -root i hi := by
    simp [root, s, swapAdj, nxt]
  have h := congrArg (s i hi) (fund i hi f)
  rw [map_mul, neg, neg_mul, map_sub, inv] at h
  apply mul_left_cancel₀ (regular i hi)
  rw [fund, ← neg_sub (s i hi f) f, ← h, neg_neg]

lemma product (f g : P n) :
    dividedDiff i hi (f * g) =
      dividedDiff i hi f * g + s i hi f * dividedDiff i hi g := by
  apply mul_left_cancel₀ (regular i hi)
  rw [fund, map_mul, mul_add, ← mul_assoc, fund, mul_left_comm _ (s i hi f), fund]
  ring

lemma pull (f g : P n) (hf : s i hi f = f) :
    dividedDiff i hi (f * g) = f * dividedDiff i hi g := by
  rw [product, (kernel i hi f).mpr hf, hf, zero_mul, zero_add]

lemma distant (j : Fin n) (hj : j.val + 1 < n) (h : i.val + 1 < j.val) (f : P n) :
    dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f) := by
  have h₁ : i ≠ j := by omega
  have h₂ : i ≠ nxt j hj := by
    intro e
    have := congrArg Fin.val e
    change i.val = j.val + 1 at this
    omega
  have h₃ : nxt i hi ≠ j := ne_of_lt h
  have h₄ : nxt i hi ≠ nxt j hj := ne_of_lt (show i.val + 1 < j.val + 1 by omega)
  have hi' : s i hi (root j hj) = root j hj := by
    change rename (Equiv.swap i (nxt i hi)) (X j - X (nxt j hj) : P n) = _
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne h₁.symm h₃.symm,
      Equiv.swap_apply_of_ne_of_ne h₂.symm h₄.symm]
  have hj' : s j hj (root i hi) = root i hi := by
    change rename (Equiv.swap j (nxt j hj)) (X i - X (nxt i hi) : P n) = _
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne h₁ h₂,
      Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  have comm : s i hi (s j hj f) = s j hj (s i hi f) := by
    have e : swapAdj i hi ∘ swapAdj j hj = swapAdj j hj ∘ swapAdj i hi := by
      funext x
      change Equiv.swap i (nxt i hi) (Equiv.swap j (nxt j hj) x) =
        Equiv.swap j (nxt j hj) (Equiv.swap i (nxt i hi) x)
      simp only [Equiv.swap_apply_def]
      split_ifs <;> grind
    unfold s
    rw [rename_rename, rename_rename, e]
  apply mul_left_cancel₀ (mul_ne_zero (regular i hi) (regular j hj))
  rw [mul_assoc, ← pull i hi _ _ hi', fund j hj, fund i hi, mul_comm (root i hi),
    mul_assoc, ← pull j hj _ _ hj', fund i hi, fund j hj, map_sub, map_sub, comm]
  ring

lemma triple (j : Fin n) (hj : j.val + 1 < n) (c : P n)
    (hc : c = root i hi + root j hj)
    (h₁ : s i hi (root j hj) = c) (h₂ : s j hj (root i hi) = c) (f : P n) :
    root i hi * (c * root j hj) * dividedDiff i hi (dividedDiff j hj (dividedDiff i hi f)) =
      f - s i hi f - s j hj f + s j hj (s i hi f) + s i hi (s j hj f) -
        s i hi (s j hj (s i hi f)) := by
  have hc' : s i hi c = root j hj := by
    have e : s i hi (root i hi) = -root i hi := by simp [s, root, swapAdj, nxt]
    rw [hc, map_add, h₁, e, hc]
    ring
  have hinv : s i hi (c * root j hj) = c * root j hj := by
    rw [map_mul, hc', h₁, mul_comm]
  have h := congrArg (s j hj) (fund i hi f)
  rw [map_mul, h₂, map_sub] at h
  rw [mul_assoc, ← pull i hi _ _ hinv, fund, mul_assoc, fund, mul_sub, h,
    map_sub, map_mul, hc', fixed, map_sub, hc]
  linear_combination fund i hi f

lemma braid (hk : i.val + 2 < n) (f : P n) :
    dividedDiff i hi (dividedDiff (nxt i hi) hk (dividedDiff i hi f)) =
      dividedDiff (nxt i hi) hk (dividedDiff i hi (dividedDiff (nxt i hi) hk f)) := by
  let j := nxt i hi
  let k := nxt j hk
  let c : P n := X i - X k
  have hij : i ≠ j := distinct i hi
  have hjk : j ≠ k := distinct j hk
  have hik : i ≠ k := ne_of_lt (show i.val < i.val + 2 by omega)
  have hc : c = root i hi + root j hk := sub_add_sub_cancel _ _ _ |>.symm
  have h₁ : s i hi (root j hk) = c := by
    change rename (Equiv.swap i j) (X j - X k : P n) = _
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have h₂ : s j hk (root i hi) = c := by
    change rename (Equiv.swap j k) (X i - X j : P n) = _
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hij hik]
  have rel : s i hi (s j hk (s i hi f)) = s j hk (s i hi (s j hk f)) := by
    have e : swapAdj i hi ∘ (swapAdj j hk ∘ swapAdj i hi) =
        swapAdj j hk ∘ (swapAdj i hi ∘ swapAdj j hk) := by
      funext x
      change Equiv.swap i j (Equiv.swap j k (Equiv.swap i j x)) =
        Equiv.swap j k (Equiv.swap i j (Equiv.swap j k x))
      by_cases a : x = i
      · subst x
        simp [Equiv.swap_apply_def, hij, hik, hjk.symm, hik.symm]
      by_cases b : x = j
      · subst x
        simp [Equiv.swap_apply_def, hij, hik, hjk.symm, hik.symm]
      by_cases d : x = k
      · subst x
        simp [Equiv.swap_apply_def, hij, hik, hjk.symm, hik.symm]
      simp [Equiv.swap_apply_def, a, b, d]
    unfold s
    simp only [rename_rename, e]
  have hne : c ≠ 0 := sub_ne_zero.mpr (X_injective.ne hik)
  apply mul_left_cancel₀ (mul_ne_zero (regular i hi) (mul_ne_zero hne (regular j hk)))
  rw [triple i hi j hk c hc h₁ h₂, rel,
    show root i hi * (c * root j hk) = root j hk * (c * root i hi) by ring,
    triple j hk i hi c (hc.trans (add_comm _ _)) h₂ h₁]
  ring

lemma compute (f g : P n) (h : root i hi * g = f - s i hi f) :
    dividedDiff i hi f = g := by
  apply mul_left_cancel₀ (regular i hi)
  rw [fund, h]

set_option maxHeartbeats 1000000 in
lemma four :
    S4_2134 * S4_1324 = S4_2314 + S4_3124 ∧
    S4_1324 * S4_1324 = S4_1423 + S4_2314 ∧
    S4_1324 * S4_2143 = S4_2341 + S4_2413 + S4_3142 + S4_4123 ∧
    S4_2143 * S4_2314 = S4_3241 + S4_3412 + S4_4213 := by
  have ha : d4_0 staircase4 = X 0 ^ 2 * X 1 ^ 2 * X 2 := by
    unfold d4_0 staircase4
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have hb : d4_1 staircase4 = X 0 ^ 3 * X 1 * X 2 := by
    unfold d4_1 staircase4
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have hc : d4_0 (d4_1 staircase4) = X 0 * X 1 * X 2 * (X 0 + X 1) := by
    rw [hb]
    unfold d4_0
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h3241 : S4_3241 = X 0 ^ 2 * X 1 * X 2 := by
    rw [S4_3241, ha, d4_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h3412 : S4_3412 = X 0 ^ 2 * X 1 ^ 2 := by
    rw [S4_3412, ha, d4_2]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h4213 : S4_4213 = X 0 ^ 3 * X 1 := by
    rw [S4_4213, hb, d4_2]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h3214 : S4_3214 = X 0 ^ 2 * X 1 := by
    rw [S4_3214, h3241, d4_2]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h2341 : S4_2341 = X 0 * X 1 * X 2 := by
    rw [S4_2341, h3241, d4_0]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h2413 : S4_2413 = X 0 * X 1 * (X 0 + X 1) := by
    rw [S4_2413, hc, d4_2]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h3142 : S4_3142 = X 0 ^ 2 * (X 1 + X 2) := by
    rw [S4_3142, h3412, d4_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h4123 : S4_4123 = X 0 ^ 3 := by
    rw [S4_4123, h4213, d4_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h2314 : S4_2314 = X 0 * X 1 := by
    rw [S4_2314, h3214, d4_0]
    apply compute
    simp +decide [s, root, swapAdj, nxt]
    ring!
  have h3124 : S4_3124 = X 0 ^ 2 := by
    rw [S4_3124, h3214, d4_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h1423 : S4_1423 = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
    rw [S4_1423, h4123, d4_0]
    apply compute
    simp +decide [s, root, swapAdj, nxt]
    ring!
  have h2143 : S4_2143 = X 0 * (X 0 + X 1 + X 2) := by
    rw [S4_2143, h2413, d4_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h1324 : S4_1324 = X 0 + X 1 := by
    rw [S4_1324, h3124, d4_0]
    apply compute
    simp +decide [s, root, swapAdj, nxt]
    ring!
  have h2134 : S4_2134 = X 0 := by
    rw [S4_2134, h2314, d4_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  rw [h2134, h1324, h2314, h3124, h1423, h2143, h2341, h2413, h3142, h4123,
    h3241, h3412, h4213]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma three (a b c d e f : ℤ)
    (h : C a * S3_123 + C b * S3_213 + C c * S3_132 + C d * S3_231 +
      C e * S3_312 + C f * S3_321 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have h321 : S3_321 = X 0 ^ 2 * X 1 := rfl
  have h231 : S3_231 = X 0 * X 1 := by
    rw [S3_231, h321, d3_0]
    apply compute
    simp +decide [s, root, swapAdj, nxt]
    ring!
  have h312 : S3_312 = X 0 ^ 2 := by
    rw [S3_312, h321, d3_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h213 : S3_213 = X 0 := by
    rw [S3_213, h231, d3_1]
    apply compute
    simp +decide [s, root, swapAdj, nxt, Equiv.swap_apply_def]
    ring!
  have h132 : S3_132 = X 0 + X 1 := by
    rw [S3_132, h312, d3_0]
    apply compute
    simp +decide [s, root, swapAdj, nxt]
    ring!
  have h123 : S3_123 = 1 := by
    rw [S3_123, h213, d3_0]
    apply compute
    simp +decide [s, root, swapAdj, nxt]
  rw [h123, h213, h132, h231, h312, h321] at h
  have ev (x y : ℤ) :
      a + b * x + c * (x + y) + d * (x * y) + e * x ^ 2 + f * (x ^ 2 * y) = 0 := by
    simpa using congrArg (eval ![x, y, 0]) h
  have e₁ := ev 0 0
  have e₂ := ev 0 1
  have e₃ := ev 1 0
  have e₄ := ev (-1) 0
  have e₅ := ev 1 1
  have e₆ := ev (-1) 1
  norm_num at e₁ e₂ e₃ e₄ e₅ e₆
  omega

end
end SchubertProof

open SchubertProof in
theorem OMA.solution : type_of% @OMA.S_mo_158286.main := by
  refine ⟨⟨fun _ => fund, fun _ => kernel, ?_, fun _ => product, fun _ => pull,
    ?_, fun _ => braid⟩, four, three⟩
  · intro n i hi f
    exact (kernel i hi _).mpr (fixed i hi f)
  · intro n i j hi hj h f
    exact distant i hi j hj h f
