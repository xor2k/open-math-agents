import OMAStatements.S_mo_414650
import Mathlib

open OMA.S_mo_414650

private def FirstRowNonnegative (n : ℕ) :=
  {A : OrthogonalTernary (n + 1) // ∀ j, A.val 0 j = 0 ∨ A.val 0 j = 1}

private theorem normalizedRepresentative {n : ℕ} (A : OrthogonalTernary (n + 1)) :
    ∃ B : FirstRowNonnegative n, SignedPermutation A B.val := by
  let t (j : Fin (n + 1)) : ℚ := if A.val 0 j = -1 then -1 else 1
  have ht (j : Fin (n + 1)) : t j = 1 ∨ t j = -1 := by
    by_cases h : A.val 0 j = -1 <;> simp [t, h]
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => t j * A.val i j
  have hC (i j : Fin (n + 1)) : C i j = t j * A.val i j := rfl
  have hternary (i j : Fin (n + 1)) : C i j = -1 ∨ C i j = 0 ∨ C i j = 1 := by
    rcases ht j with h | h <;>
      rcases A.property.1 i j with ha | ha | ha <;> norm_num [hC, h, ha]
  have hdet : C.det ≠ 0 := by
    change (Matrix.of fun i j => t j * A.val i j).det ≠ 0
    rw [Matrix.det_mul_row]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) A.property.2.1
    intro j _
    rcases ht j with h | h <;> norm_num [h]
  have horth (i j : Fin (n + 1)) (hij : i ≠ j) : ∑ k, C i k * C j k = 0 := by
    calc
      ∑ k, C i k * C j k = ∑ k, A.val i k * A.val j k := by
        apply Finset.sum_congr rfl
        intro k _
        rcases ht k with h | h <;> simp [hC, h]
      _ = 0 := A.property.2.2 i j hij
  have hfirst (j : Fin (n + 1)) : C 0 j = 0 ∨ C 0 j = 1 := by
    rcases A.property.1 0 j with h | h | h <;> norm_num [hC, t, h]
  refine ⟨⟨⟨C, hternary, hdet, horth⟩, hfirst⟩,
    Equiv.refl _, Equiv.refl _, (fun _ => 1), t, (fun _ => Or.inl rfl), ht, ?_⟩
  intro i j
  change t j * A.val i j = 1 * A.val i j * t j
  rw [one_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  let binary : Finset ℚ := {0, 1}
  let ternary : Finset ℚ := {-1, 0, 1}
  let encode (B : FirstRowNonnegative n) :
      (Fin (n + 1) → ↥binary) × (Fin n → Fin (n + 1) → ↥ternary) :=
    (fun j => ⟨B.val.val 0 j, by simpa [binary] using B.property j⟩,
     fun i j => ⟨B.val.val i.succ j, by simpa [ternary] using B.val.property.1 i.succ j⟩)
  have hinj : Function.Injective encode := by
    intro B D h
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · exact congrArg (fun code => (code.1 j).val) h
    · exact congrArg (fun code => (code.2 k j).val) h
  have : Finite (FirstRowNonnegative n) := Finite.of_injective encode hinj
  let toQuot (B : FirstRowNonnegative n) : Quot (@SignedPermutation (n + 1)) :=
    Quot.mk _ B.val
  have hsurj : Function.Surjective toQuot := by
    intro x
    obtain ⟨A, rfl⟩ := Quot.mk_surjective x
    obtain ⟨B, hB⟩ := normalizedRepresentative A
    exact ⟨B, (Quot.sound hB).symm⟩
  refine (Nat.card_le_card_of_surjective toQuot hsurj).trans ?_
  have hbinary : Nat.card ↥binary = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    norm_num [binary, Finset.card_insert_of_notMem]
  have hternary : Nat.card ↥ternary = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    norm_num [ternary, Finset.card_insert_of_notMem]
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, hbinary, hternary, ← pow_mul,
    Nat.mul_comm n (n + 1)] using Nat.card_le_card_of_injective encode hinj
