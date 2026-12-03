import OMAStatements.S_mo_513649
import Mathlib

namespace Aux513649
open Polynomial OMA.S_mo_513649

lemma sum_cons2 {R : Type*} [AddCommMonoid R] (n : ℕ) (F : (Fin (n+2) → ZMod 2) → R) :
    ∑ c, F c = ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ d : Fin n → ZMod 2, F (Fin.cons a (Fin.cons b d)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_pow_weight (n : ℕ) (y : ℚ[X]) :
    ∑ d : Fin n → ZMod 2, y ^ (Finset.univ.filter (fun i => d i ≠ 0)).card = (1 + y) ^ n := by
  have : ∀ d : Fin n → ZMod 2, y ^ (Finset.univ.filter (fun i => d i ≠ 0)).card =
      ∏ i, (if d i = 0 then 1 else y) := by
    intro d
    rw [Finset.prod_ite]
    simp
  simp_rw [this]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2)))
    (fun _ a => if a = 0 then (1 : ℚ[X]) else y)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [Fin.sum_univ_two, ZMod]

lemma left_entry (n : ℕ) (a b : ZMod 2) (d : Fin n → ZMod 2) (j : Fin (n+2)) :
    Matrix.vecMul (Fin.cons a (Fin.cons b d) : Fin (n+2) → ZMod 2) (G (n+2)) (Fin.castAdd (n+2) j)
      = (if j.val < 3 then b else a) + ∑ i, d i := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, G, Fin.cons_zero, Fin.cons_succ]
  simp [Fin.val_succ, Fin.val_zero]
  split_ifs <;> simp_all

lemma right_entry (n : ℕ) (a b : ZMod 2) (d : Fin n → ZMod 2) (j : Fin (n+2)) :
    Matrix.vecMul (Fin.cons a (Fin.cons b d) : Fin (n+2) → ZMod 2) (G (n+2)) (Fin.natAdd (n+2) j)
      = (Fin.cons a (Fin.cons b d) : Fin (n+2) → ZMod 2) j := by
  simp only [Matrix.vecMul, dotProduct, G]
  simp
  have : ∀ x : Fin (n+2), ((j : ℕ) + (n+2) = n+2+(x : ℕ)) ↔ x = j := by
    intro x; rw [Fin.ext_iff]; omega
  simp_rw [this]
  simp

lemma count_lt3 (N : ℕ) (h : 3 ≤ N) : (Finset.univ.filter (fun j : Fin N => j.val < 3)).card = 3 := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < 3 then 1 else 0) N,
    Finset.sum_boole]
  have : (Finset.range N).filter (fun i => i < 3) = Finset.range 3 := by
    ext i; simp; omega
  rw [this]; simp

lemma weight_cons (n : ℕ) (hn : 2 ≤ n) (a b : ZMod 2) (d : Fin n → ZMod 2) :
    weight (Matrix.vecMul (Fin.cons a (Fin.cons b d) : Fin (n+2) → ZMod 2) (G (n+2))) =
      (if b + ∑ i, d i ≠ 0 then 3 else 0) + (if a + ∑ i, d i ≠ 0 then n - 1 else 0) +
      ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
        (Finset.univ.filter (fun i => d i ≠ 0)).card) := by
  unfold weight
  rw [Finset.card_filter, Fin.sum_univ_add]
  simp_rw [left_entry, right_entry]
  have hl : ∑ j : Fin (n+2), (if (if j.val < 3 then b else a) + ∑ i, d i ≠ 0 then 1 else 0)
      = (if b + ∑ i, d i ≠ 0 then 3 else 0) + (if a + ∑ i, d i ≠ 0 then n - 1 else 0) := by
    have e : ∀ j : Fin (n+2), (if (if j.val < 3 then b else a) + ∑ i, d i ≠ 0 then 1 else 0) =
        if j.val < 3 then (if b + ∑ i, d i ≠ 0 then 1 else 0) else (if a + ∑ i, d i ≠ 0 then 1 else 0) := by
      intro j; split_ifs <;> rfl
    simp_rw [e]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h3 := count_lt3 (n+2) (by omega)
    have h4 : (Finset.univ.filter (fun j : Fin (n+2) => ¬ j.val < 3)).card = n - 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n+2)))) (fun j : Fin (n+2) => j.val < 3)
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    rw [h3, h4]
    simp
  have hr : ∑ x : Fin (n+2), (if (Fin.cons a (Fin.cons b d) : Fin (n+2) → ZMod 2) x ≠ 0 then 1 else 0) =
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (Finset.univ.filter (fun i => d i ≠ 0)).card := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.card_filter]
    simp [add_assoc]
  rw [hl, hr]

lemma right_entry_gen (m : ℕ) (c : Fin m → ZMod 2) (j : Fin m) :
    Matrix.vecMul c (G m) (Fin.natAdd m j) = c j := by
  simp only [Matrix.vecMul, dotProduct, G]
  simp
  have : ∀ x : Fin m, ((j : ℕ) + m = m + (x : ℕ)) ↔ x = j := by
    intro x; rw [Fin.ext_iff]; omega
  simp_rw [this]
  simp

lemma pt (n : ℕ) (t : ℕ) (E : ZMod 2 → ℕ) :
    (X : ℚ[X]) ^ t * X ^ (E (t : ZMod 2)) =
      C (1 / 2 : ℚ) * ((X ^ E 0 + X ^ E 1) * X ^ t + (X ^ E 0 - X ^ E 1) * (-X) ^ t) := by
  have h2 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
    rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  rcases Nat.even_or_odd t with he | ho
  · have : (t : ZMod 2) = 0 := by
      obtain ⟨k, rfl⟩ := he; push_cast; exact CharTwo.add_self_eq_zero _
    rw [this, he.neg_pow]
    linear_combination (-(X ^ E 0 * X ^ t)) * h2
  · have : (t : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := ho; push_cast; have h22 : (2 : ZMod 2) = 0 := rfl; rw [h22]; simp
    rw [this, ho.neg_pow]
    linear_combination (-(X ^ E 1 * X ^ t)) * h2

lemma core (k : ℕ) :
    ∑ c : Fin (k + 2 + 2) → ZMod 2, (X : ℚ[X]) ^ weight (Matrix.vecMul c (G (k + 2 + 2))) =
    C (1 / 2 : ℚ) *
      (((1 + X) ^ (k + 2) + (1 - X) ^ (k + 2)) * (1 + X ^ 4 + X ^ (k + 2) + X ^ (k + 6)) +
        ((1 + X) ^ (k + 2) - (1 - X) ^ (k + 2)) * (X ^ 2 + X ^ 4 + X ^ (k + 2) + X ^ (k + 4))) := by
  rw [sum_cons2]
  set n := k + 2 with hn
  have hn2 : 2 ≤ n := by omega
  let E : ZMod 2 → ZMod 2 → ZMod 2 → ℕ := fun a b s =>
    (if b + s ≠ 0 then 3 else 0) + (if a + s ≠ 0 then n - 1 else 0) +
      ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0))
  have step : ∀ a b : ZMod 2, ∑ d : Fin n → ZMod 2,
      (X : ℚ[X]) ^ weight (Matrix.vecMul (Fin.cons a (Fin.cons b d) : Fin (n+2) → ZMod 2) (G (n+2))) =
      C (1 / 2 : ℚ) * ((X ^ E a b 0 + X ^ E a b 1) * (1 + X) ^ n + (X ^ E a b 0 - X ^ E a b 1) * (1 - X) ^ n) := by
    intro a b
    have h1 : ∀ d : Fin n → ZMod 2, (X : ℚ[X]) ^ weight (Matrix.vecMul (Fin.cons a (Fin.cons b d) : Fin (n+2) → ZMod 2) (G (n+2)))
        = C (1 / 2 : ℚ) * ((X ^ E a b 0 + X ^ E a b 1) * X ^ (Finset.univ.filter (fun i => d i ≠ 0)).card
          + (X ^ E a b 0 - X ^ E a b 1) * (-X) ^ (Finset.univ.filter (fun i => d i ≠ 0)).card) := by
      intro d
      rw [weight_cons n hn2 a b d]
      have hS : ∑ i, d i = ((Finset.univ.filter (fun i => d i ≠ 0)).card : ZMod 2) := by
        have : ∀ i, d i = if d i ≠ 0 then (1 : ZMod 2) else 0 := by
          intro i; generalize d i = x; revert x; decide
        conv_lhs => rw [Finset.sum_congr rfl (fun i _ => this i)]
        rw [Finset.sum_boole]
      rw [hS, ← pt n (Finset.univ.filter (fun i => d i ≠ 0)).card (E a b), ← pow_add]
      congr 1
      simp only [E]
      omega
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_pow_weight, sum_pow_weight]
    simp only [← sub_eq_add_neg]
  simp_rw [step]
  simp [Fin.sum_univ_two, ZMod, E]
  have e1 : n - 1 = k + 1 := by omega
  simp only [e1]
  rw [hn]
  ring

lemma enum_formula (k : ℕ) : weightEnum (k + 4) =
    C (1 / 2 : ℚ) *
      (((1 + X) ^ (k + 2) + (1 - X) ^ (k + 2)) * (1 + X ^ 4 + X ^ (k + 2) + X ^ (k + 6)) +
        ((1 + X) ^ (k + 2) - (1 - X) ^ (k + 2)) * (X ^ 2 + X ^ 4 + X ^ (k + 2) + X ^ (k + 4))) := by
  have hinj : Function.Injective (fun c : Fin (k + 4) → ZMod 2 => Matrix.vecMul c (G (k + 4))) := by
    intro c d h
    funext r
    have := congrFun h (Fin.natAdd (k + 4) r)
    simp only [] at this
    rw [right_entry_gen, right_entry_gen] at this
    exact this
  have hsum : weightEnum (k + 4) = ∑ c : Fin (k + 4) → ZMod 2, X ^ weight (Matrix.vecMul c (G (k + 4))) := by
    unfold weightEnum code
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hsum]
  exact core k

end Aux513649

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_513649.main := by
  intro m hm h4
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  have e1 : k + 4 - 2 = k + 2 := by omega
  have e2 : k + 4 + 2 = k + 6 := by omega
  rw [e1, e2]
  exact Aux513649.enum_formula k
