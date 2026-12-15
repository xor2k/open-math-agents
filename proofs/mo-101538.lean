import OMAStatements.S_mo_101538
import Mathlib

open OMA.S_mo_101538

namespace PeriodProof

variable {n : ℕ}

lemma sum_eq (f : Fin n → ℤ) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    rw [finSumInt, ih, Fin.sum_univ_castSucc]
    rfl

lemma split_mul (A B : Mat (n+n) ℤ) (i j : Fin (n+n)) :
    matMul A B i j =
      (∑ k : Fin n, A i (k.castAdd n) * B (k.castAdd n) j) +
      ∑ k : Fin n, A i (Fin.natAdd n k) * B (Fin.natAdd n k) j := by
  rw [matMul, sum_eq, Fin.sum_univ_add]

lemma invol (H : Mat n ℤ) :
    matMul (realInvMat H) (realInvMat H) = matId (n+n) := by
  funext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [split_mul, realInvMat, matId, ← Fin.ext_iff, ite_mul, mul_ite] <;>
    (simp [Fin.ext_iff]; omega)

lemma anti (H : Mat n ℤ) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ n)) (realInvMat H) =
      matNeg (sympJ n) ↔ IsSymmetric H := by
  constructor
  · intro h i j
    have e := congrFun (congrFun h (Fin.natAdd n i)) (Fin.natAdd n j)
    simp [split_mul, matTranspose, realInvMat, sympJ, matNeg,
      ← Fin.ext_iff, ite_mul, mul_ite] at e
    omega
  · intro h
    funext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp [split_mul, matTranspose, realInvMat, sympJ, matNeg,
        ← Fin.ext_iff, ite_mul, mul_ite] <;>
      rename_i a b <;> simp [eq_comm, h a b]

lemma assoc (A B C : Mat n ℤ) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, sum_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma tr (A B : Mat n ℤ) :
    matMul (matTranspose A) (matTranspose B) = matTranspose (matMul B A) := by
  funext i j
  simp [matTranspose, matMul, mul_comm]

lemma ident (H : Mat n ℤ) :
    matMul (matMul (matId n) H) (matTranspose (matId n)) = H := by
  funext i j
  simp [matMul, sum_eq, matTranspose, matId, ite_mul, mul_ite]

lemma even_mul (A B : Mat n ℤ) (h : IsEvenMat A ∨ IsEvenMat B) :
    IsEvenMat (matMul A B) := by
  intro i j
  rw [matMul, sum_eq]
  apply Finset.dvd_sum
  intro k _
  rcases h with h | h
  · exact dvd_mul_of_dvd_left (h i k) _
  · exact dvd_mul_of_dvd_right (h k j) _

lemma congr_even (A H : Mat n ℤ) (h : IsEvenMat H) :
    IsEvenMat (matMul (matMul A H) (matTranspose A)) :=
  even_mul _ _ (.inl (even_mul _ _ (.inr h)))

lemma invariant (A B H : Mat n ℤ) (ha : IsGLInt A) :
    IsEvenMat (sympAct A B H) ↔ IsEvenMat H := by
  obtain ⟨C, hc, _⟩ := ha
  constructor
  · intro h
    have e : IsEvenMat (matMul (matMul A H) (matTranspose A)) := by
      intro i j
      obtain ⟨m, hm⟩ := h i j
      unfold sympAct matAdd matScale at hm
      exact ⟨m - B i j, by omega⟩
    have t := congr_even C _ e
    rw [assoc C _ (matTranspose C), assoc (matMul A H), tr, hc,
      ← assoc C, ← assoc C, hc, ident] at t
    exact t
  · intro h i j
    obtain ⟨m, hm⟩ := congr_even A H h i j
    exact ⟨m + B i j, by unfold sympAct matAdd matScale; omega⟩

lemma shift (H : Mat n ℤ) :
    (∃ B : Mat n ℤ, IsSymmetric B ∧ sympAct (matId n) B H = matZero n) ↔
      IsSymmetric H ∧ IsEvenMat H := by
  simp only [sympAct, ident, funext_iff, matAdd, matScale, matZero]
  constructor
  · rintro ⟨B, hb, e⟩
    constructor
    · intro i j
      have u := e i j
      have v := e j i
      rw [hb i j] at u
      omega
    · intro i j
      have := e i j
      exact ⟨-B i j, by omega⟩
  · rintro ⟨hs, he⟩
    refine ⟨fun i j => -(H i j / 2), ?_, ?_⟩
    · intro i j
      simp [hs i j]
    · intro i j
      obtain ⟨m, hm⟩ := he i j
      dsimp only
      omega

lemma reality {k : Type} [Field k] (H : Mat n ℤ) (Z : ComplexMat n k) :
    IsRealPeriodFor H Z ↔ ∀ i j, ((2 : ℤ) : k) * Z.re i j = (H i j : k) := by
  simp only [IsRealPeriodFor, Int.cast_ofNat, two_mul, eq_neg_add_iff_add_eq]

lemma obstruct (H : Mat n ℤ) (hne : ¬ IsEvenMat H) (A B : Mat n ℤ)
    (ha : IsGLInt A) : sympAct A B H ≠ matZero n := by
  intro e
  apply hne
  apply (invariant A B H ha).mp
  rw [e]
  exact fun _ _ => ⟨0, rfl⟩

end PeriodProof

open PeriodProof

theorem OMA.solution : type_of% @OMA.S_mo_101538.main := by
  refine ⟨fun _ H => ⟨invol H, anti H⟩, ?_, ⟨fun _ => invariant, fun _ => shift⟩, ?_, ?_⟩
  · intro g k inst h
    refine ⟨fun H Z => reality H Z, ?_⟩
    intro Z
    rw [reality]
    simp only [matZero, Int.cast_zero, mul_eq_zero, h, false_or, IsPurelyImaginary]
  · refine ⟨fun _ _ => rfl, obstruct _ ?_⟩
    intro h
    obtain ⟨m, hm⟩ := h 0 0
    change 1 = 2 * m at hm
    omega
  · refine ⟨?_, obstruct _ ?_⟩
    · intro i j
      simp [nonDividingH2, eq_comm]
    · intro h
      obtain ⟨m, hm⟩ := h 0 1
      change 1 = 2 * m at hm
      omega
