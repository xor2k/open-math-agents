import OMAStatements.S_mo_452206
import Mathlib

open OMA.S_mo_452206

private lemma bounded_zero_left {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R) (M : ℕ) :
    bounded a 0 M = 1 := by
  rw [bounded]
  have huniq : (Finset.univ : Finset (Fin 0 → Fin (M + 1))).filter Antitone = {Fin.elim0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext i
      exact Fin.elim0 i
    · intro hu
      subst hu
      intro i
      exact Fin.elim0 i
  rw [huniq, Finset.sum_singleton]
  simp [Polynomial.monomial_zero_left]

private lemma bounded_zero_right {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R) (L : ℕ) :
    bounded a L 0 = 1 := by
  rw [bounded]
  have huniq : (Finset.univ : Finset (Fin L → Fin 1)).filter Antitone = {fun _ => 0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      exact Subsingleton.elim _ _
    · intro hu
      subst hu
      intro i j _
      exact le_rfl
  rw [huniq, Finset.sum_singleton]
  simp [partWeight, Polynomial.monomial_zero_left]

private lemma bounded_succ_succ {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) :
    bounded a (L + 1) (M + 1) =
      bounded a (L + 1) M +
        Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
          bounded (fun i v => a (i + 1) v) L (M + 1) := by
  rw [bounded, bounded, bounded]
  set S : Finset (Fin (L + 1) → Fin (M + 2)) :=
    (Finset.univ : Finset (Fin (L + 1) → Fin (M + 2))).filter Antitone
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => (u 0).val < M + 1)]
  congr 1
  · symm
    refine Finset.sum_bij (fun v _ => Fin.castSucc ∘ v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, ?_⟩
      · intro i j hij
        exact Fin.castSucc_le_castSucc_iff.mpr (hv hij)
      · simpa using (v 0).isLt
    · intro v₁ _ v₂ _ h
      funext k
      exact Fin.castSucc_injective _ (congr_fun h k)
    · intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hu_anti, hu_lt⟩
      refine ⟨fun k => ⟨(u k).val, Nat.lt_of_le_of_lt (hu_anti (Fin.zero_le k)) hu_lt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j hij
        exact hu_anti hij
      · ext k
        rfl
    · intro v _
      simp
  · symm
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v _ => Fin.cons (Fin.last (M + 1)) v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.cases (fun _ => Fin.le_last _) (fun i' => ?_) i
        refine Fin.cases (fun h => absurd h (not_le_of_gt (Fin.succ_pos i'))) (fun j' h => ?_) j
        simp only [Fin.cons_succ]
        exact hv (Fin.succ_le_succ_iff.mp h)
      · simp
    · intro v₁ _ v₂ _ h
      funext k
      simpa using congr_fun h k.succ
    · intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hu_anti, hu_nlt⟩
      refine ⟨u ∘ Fin.succ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j hij
        exact hu_anti (Fin.succ_le_succ_iff.mpr hij)
      · ext k
        refine Fin.cases ?_ (fun _ => rfl) k
        have hlt := (u 0).isLt
        simp only [Fin.cons_zero, Fin.val_last]
        omega
    · intro v _
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, Fin.val_last, Fin.cons_succ, Fin.val_succ]
      rw [Polynomial.monomial_mul_monomial]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  refine ⟨?_, ?_⟩
  · intro n _ p f
    classical
    refine ⟨fun q => if q = ⟨n, p⟩ then f q + 1 else f q, ?_, ?_⟩
    · intro q hq
      simp [hq]
    · simp only [OMA.S_mo_452206.generalCoeff]
      have hpos : 0 < (p.parts.map Nat.factorial).prod := by
        apply Multiset.prod_pos
        intro x hx
        rw [Multiset.mem_map] at hx
        rcases hx with ⟨k, _, rfl⟩
        exact Nat.factorial_pos k
      have hlt : f ⟨n, p⟩ * (p.parts.map Nat.factorial).prod <
          (if (⟨n, p⟩ : Σ m, Nat.Partition m) = ⟨n, p⟩ then f ⟨n, p⟩ + 1 else f ⟨n, p⟩) *
            (p.parts.map Nat.factorial).prod := by
        simp only [↓reduceIte]
        nlinarith
      refine Finset.sum_lt_sum ?_ ⟨p, Finset.mem_univ p, hlt⟩
      intro q _
      by_cases hq : q = p
      · subst hq
        simp only [↓reduceIte]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      · have hne : (⟨n, q⟩ : Σ m, Nat.Partition m) ≠ ⟨n, p⟩ := by
          intro h
          apply hq
          cases h
          rfl
        simp [hne]
  · intro R _ a
    exact ⟨bounded_zero_left a, bounded_zero_right a, bounded_succ_succ a⟩
