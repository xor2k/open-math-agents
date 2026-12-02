import OMAStatements.S_mo_513649

open Polynomial
open OMA.S_mo_513649

namespace OMA
namespace WeightEnumerator513649

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem one_add_one_bit : (1 : ZMod 2) + 1 = 0 := by decide

private theorem sum_bit {R : Type*} [AddCommMonoid R] (f : ZMod 2 → R) :
    (∑ a, f a) = f 0 + f 1 := by
  classical
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext a
    rcases bit_cases a with rfl | rfl <;> simp
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

/- adapted from `sum_fin_tuple_cons` in
Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1.R2.H1.R1.H1.lean -/
private theorem sum_cons {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : (Fin (n + 1) → ZMod 2) → R) :
    (∑ c, f c) = ∑ a : ZMod 2, ∑ c : Fin n → ZMod 2, f (Fin.cons a c) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 2)).sum_comp f]
  exact Fintype.sum_prod_type _

private theorem weight_eq_sum {n : ℕ} (c : Fin n → ZMod 2) :
    weight c = ∑ i, (c i).val := by
  rw [weight, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases bit_cases (c i) with h | h <;> rw [h] <;> decide

private theorem weight_cons {n : ℕ} (a : ZMod 2) (c : Fin n → ZMod 2) :
    weight (Fin.cons a c) = a.val + weight c := by
  simp [weight_eq_sum, Fin.sum_univ_succ]

private theorem identity_coord {m : ℕ} (c : Fin m → ZMod 2) (j : Fin m) :
    Matrix.vecMul c (G m) (Fin.natAdd m j) = c j := by
  rw [Matrix.vecMul_apply, dotProduct]
  change (∑ r, c r * G m r (Fin.natAdd m j)) = c j
  have hj : ¬ m + j.val < m := by omega
  have h (r : Fin m) : G m r (Fin.natAdd m j) = if r = j then 1 else 0 := by
    have heq : m + j.val = m + r.val ↔ r.val = j.val := by omega
    simp only [G, Fin.val_natAdd, hj, if_false, heq, Fin.ext_iff]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem weightEnum_messages (m : ℕ) :
    weightEnum m = ∑ c : Fin m → ZMod 2, (X : ℚ[X]) ^ weight (Matrix.vecMul c (G m)) := by
  unfold weightEnum code
  apply Finset.sum_image
  intro c _ d _ h
  funext j
  simpa only [identity_coord] using congrFun h (Fin.natAdd m j)

/-- The two exceptional rows complement the sum of the remaining rows on different blocks. -/
private theorem left_coord {n : ℕ} (a b : ZMod 2) (c : Fin (n + 1) → ZMod 2)
    (j : Fin (n + 3)) :
    Matrix.vecMul (Fin.cons a (Fin.cons b c)) (G (n + 3)) (Fin.castAdd (n + 3) j) =
      (if j.val < 3 then b else a) + ∑ r, c r := by
  rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp only [Matrix.col, Fin.cons_zero, Fin.cons_succ]
  by_cases h : j.val < 3
  all_goals simp [G, j.isLt, h, Fin.val_succ]

private def extra (n : ℕ) (a b s : ZMod 2) : ℕ :=
  a.val + b.val + 3 * (b + s).val + n * (a + s).val

private theorem codeword_weight {n : ℕ} (a b : ZMod 2) (c : Fin (n + 1) → ZMod 2) :
    weight (Matrix.vecMul (Fin.cons a (Fin.cons b c)) (G (n + 3))) =
      weight c + extra n a b (∑ r, c r) := by
  rw [weight_eq_sum, Fin.sum_univ_add]
  simp only [left_coord, identity_coord]
  rw [← weight_eq_sum (Fin.cons a (Fin.cons b c)), weight_cons, weight_cons]
  set s : ZMod 2 := ∑ r, c r
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h (j : Fin n) : ¬ j.val + 1 + 1 + 1 < 3 := by omega
  have h₂ : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [extra, Fin.val_succ, h, h₂]
  omega

private noncomputable def parityEnum (n : ℕ) (s : ZMod 2) : ℚ[X] :=
  ∑ c : Fin n → ZMod 2, if ∑ r, c r = s then X ^ weight c else 0

private theorem one_add_eq_iff (x s : ZMod 2) : 1 + x = s ↔ x = 1 + s := by
  constructor <;> intro h <;>
    simpa only [← add_assoc, one_add_one_bit, zero_add] using
      congrArg (fun z : ZMod 2 => 1 + z) h

private theorem parityEnum_succ (n : ℕ) (s : ZMod 2) :
    parityEnum (n + 1) s = parityEnum n s + X * parityEnum n (1 + s) := by
  rw [parityEnum, sum_cons, sum_bit]
  simp [parityEnum, weight_cons, Fin.sum_univ_succ, one_add_eq_iff,
    pow_add, Finset.mul_sum, mul_ite, ZMod.val_one]

private theorem parityEnum_formula (n : ℕ) :
    parityEnum n 0 = C (1 / 2 : ℚ) * ((1 + X) ^ n + (1 - X) ^ n) ∧
    parityEnum n 1 = C (1 / 2 : ℚ) * ((1 + X) ^ n - (1 - X) ^ n) := by
  induction n with
  | zero =>
    simp [parityEnum, weight_eq_sum]
    rw [mul_add, mul_one, ← C_add]
    norm_num
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := ih
    constructor <;>
      rw [parityEnum_succ] <;>
      simp only [add_zero, one_add_one_bit, h₀, h₁, pow_succ] <;> ring

private noncomputable def blockEnum (n : ℕ) (s : ZMod 2) : ℚ[X] :=
  ∑ a : ZMod 2, ∑ b : ZMod 2, X ^ extra n a b s

private theorem blockEnum_zero (n : ℕ) :
    blockEnum n 0 = 1 + X ^ 4 + X ^ (n + 1) + X ^ (n + 5) := by
  simp_rw [blockEnum, sum_bit]
  simp [extra, ZMod.val_one, Nat.add_comm]
  ring

private theorem blockEnum_one (n : ℕ) :
    blockEnum n 1 = X ^ 2 + X ^ 4 + X ^ (n + 1) + X ^ (n + 3) := by
  simp_rw [blockEnum, sum_bit]
  simp [extra, ZMod.val_one, one_add_one_bit, Nat.add_comm]
  ring

/-- Group the messages by the parity of the unexceptional row coefficients. -/
private theorem weightEnum_parity (n : ℕ) :
    weightEnum (n + 3) =
      parityEnum (n + 1) 0 * blockEnum n 0 + parityEnum (n + 1) 1 * blockEnum n 1 := by
  rw [weightEnum_messages, sum_cons]
  simp_rw [sum_cons (n := n + 1), codeword_weight, pow_add]
  calc
    _ = ∑ c : Fin (n + 1) → ZMod 2, X ^ weight c * blockEnum n (∑ r, c r) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod 2)))
          (t := (Finset.univ : Finset (Fin (n + 1) → ZMod 2))),
        blockEnum, Finset.mul_sum]
    _ = _ := by
      simp only [parityEnum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rcases bit_cases (∑ r, c r) with h | h
      · simp [h]
      · simp [h, show (1 : ZMod 2) ≠ 0 by decide]

end WeightEnumerator513649
end OMA

open OMA.WeightEnumerator513649 in
theorem OMA.solution : type_of% @OMA.S_mo_513649.main := by
  intro m hm hdiv
  have h : m - 3 + 3 = m := by
    obtain ⟨k, hk⟩ := hdiv
    omega
  generalize m - 3 = n at h
  subst m
  obtain ⟨h₀, h₁⟩ := parityEnum_formula (n + 1)
  rw [weightEnum_parity, h₀, h₁, blockEnum_zero, blockEnum_one]
  rw [show n + 3 - 2 = n + 1 by omega, show n + 3 + 2 = n + 5 by omega]
  ring
