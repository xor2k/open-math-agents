import OMAStatements.S_mo_322356

namespace OMA.Helper
open Matrix

theorem pow_identity {n : Type*} [Fintype n] [DecidableEq n] (P E X : Matrix n n ℝ)
    (hX : X = P - 2 • (P * E)) (m : ℕ) :
    X^m = P^m - 2 • ∑ i ∈ Finset.range m, P^(m-i) * E * X^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hS : P * ∑ i ∈ Finset.range m, P^(m-i) * E * X^i
        = ∑ i ∈ Finset.range m, P^(m+1-i) * E * X^i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show m+1-i = (m-i)+1 by omega, pow_succ', Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    have hXm : ∀ Y : Matrix n n ℝ, X * Y = P * Y - 2 • (P * E * Y) := by
      intro Y; rw [hX, Matrix.sub_mul, Matrix.smul_mul]
    calc X^(m+1) = X * X^m := pow_succ' X m
      _ = P * X^m - 2 • (P * E * X^m) := hXm _
      _ = P * (P^m - 2 • ∑ i ∈ Finset.range m, P^(m-i) * E * X^i) - 2 • (P * E * X^m) := by
          rw [← ih]
      _ = P^(m+1) - 2 • ∑ i ∈ Finset.range (m+1), P^(m+1-i) * E * X^i := by
          rw [Finset.sum_range_succ, Matrix.mul_sub, Matrix.mul_smul, hS, ← pow_succ',
            show m+1-m = 1 by omega, pow_one, smul_add]
          abel

end OMA.Helper

open OMA.S_mo_322356 in
theorem OMA.solution : type_of% @OMA.S_mo_322356.main := by
  intro d hd hd1 ξ hξ a q hq M
  set P := OMA.S_mo_322356.P d ξ with hP
  set E : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun l => if l = q then 1 else 0) with hE
  set X := P - 2 • (P * E) with hX
  have hXapp : ∀ k l, X k l = P k l * (if l = q then -1 else 1) := by
    intro k l
    simp only [hX, hE, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal]
    split_ifs <;> ring
  have hlaw : ∀ m l, law ξ a m l false - law ξ a m l true = (X^m) a l := by
    intro m
    induction m with
    | zero => intro l; simp [law, Matrix.one_apply, eq_comm]
    | succ m ih =>
      intro l
      simp only [law]
      rw [pow_succ, Matrix.mul_apply]
      have hlq : (l.val = (d-1)/2) ↔ l = q := by rw [Fin.ext_iff, hq]
      by_cases h : l = q
      · have h' : l.val = (d-1)/2 := hlq.mpr h
        simp only [h', if_true, Bool.not_false, Bool.not_true]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hXapp, ← ih, if_pos h]; ring
      · have h' : ¬ l.val = (d-1)/2 := fun hh => h (hlq.mp hh)
        simp only [h', if_false]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hXapp, ← ih, if_neg h]; ring
  have hEapp : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) a' l, (A * E * B) a' l = A a' q * B q l := by
    intro A B a' l
    rw [Matrix.mul_apply]
    simp only [hE, Matrix.mul_diagonal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp
  have hg : ∀ m, ∀ a', ∑ l, (X^m) a' l = ∑ l, (P^m) a' l
      - 2 * ∑ j : Fin m, (P^(m-j.val)) a' q * ∑ l, (X^j.val) q l := by
    intro m a'
    have hid := OMA.Helper.pow_identity P E X hX m
    have : ∀ l, (X^m) a' l = (P^m) a' l
        - 2 * ∑ i ∈ Finset.range m, (P^(m-i)) a' q * (X^i) q l := by
      intro l
      rw [hid, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
      simp only [hEapp, nsmul_eq_mul, Nat.cast_ofNat]
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm,
      Fin.sum_univ_eq_sum_range (fun j => (P^(m-j)) a' q * ∑ l, (X^j) q l)]
    simp only [Finset.mul_sum]
  have key : ∀ m, ∀ a', renewal ξ q m a' = ∑ l, (X^m) a' l := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a'
      rw [renewal, hg]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j.val j.isLt]
  rw [key, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => hlaw M l
