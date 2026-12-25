import OMAStatements.S_mo_49402
import Mathlib

open OMA.S_mo_49402

private lemma mat_mul_mem {n : ℕ} {S : Type*} [CommRing S] {I J : Ideal S}
    {A B : MatN n S} (hA : hasEntriesIn I A) (hB : hasEntriesIn J B) :
    hasEntriesIn (I * J) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_mul (hA i k) (hB k j)

theorem OMA.solution : type_of% @OMA.S_mo_49402.main := by
  intro n S _ I J
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hB
    exact mat_mul_mem hA hB
  · intro A B hA hB
    have hcomm : (1 + A) * (1 + B) - (1 + B) * (1 + A) = A * B - B * A := by
      simp only [mul_add, add_mul, mul_one, one_mul]
      abel
    refine ⟨hcomm, ?_⟩
    rw [hcomm]
    intro i j
    have h1 : (A * B) i j ∈ I * J := mat_mul_mem hA hB i j
    have h2 : (B * A) i j ∈ I * J := by
      rw [mul_comm I J]
      exact mat_mul_mem hB hA i j
    exact Submodule.sub_mem _ h1 h2
  · intro hI
    have hzero : ∀ A B : MatN n S, hasEntriesIn I A → hasEntriesIn I B → A * B = 0 := by
      intro A B hA hB
      ext i j
      have hm : (A * B) i j ∈ I * I := mat_mul_mem hA hB i j
      rw [hI, Submodule.mem_bot] at hm
      exact hm
    refine ⟨?_, ?_, ?_⟩
    · intro A B hA hB
      have hAB := hzero A B hA hB
      have hBA := hzero B A hB hA
      have h1 : (1 + A) * (1 + B) = 1 + (A + B) := by
        simp only [mul_add, add_mul, mul_one, one_mul, hAB, add_zero]
        abel
      have h2 : (1 + B) * (1 + A) = 1 + (A + B) := by
        simp only [mul_add, add_mul, mul_one, one_mul, hBA, add_zero]
        abel
      exact ⟨h1, h1.trans h2.symm⟩
    · intro A hA
      have hAA := hzero A A hA hA
      constructor
      · simp only [mul_sub, add_mul, mul_one, one_mul, hAA, sub_zero]
        abel
      · simp only [sub_mul, mul_add, mul_one, one_mul, hAA, sub_zero]
        abel
    · intro g A
      simp only [mul_add, add_mul, mul_one, one_mul, Units.mul_inv]
