import OMAReductions.R_Erdos322_erdos_322_R3
import Mathlib

/-! Arrays with equal row sums are counted by grouping them by their common sum. -/

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  classical
  intro k m N hk
  let rowSum (a : Fin k → Fin (2*N+1)) : ℕ := ∑ i, (a i : ℕ)^k
  let commonSum (a : Fin (m+1) → Fin k → Fin (2*N+1)) : ℕ := rowSum (a 0)
  let arrays := Finset.univ.filter fun a : Fin (m+1) → Fin k → Fin (2*N+1) =>
    (∀ j i, 0 < (a j i : ℕ)) ∧ commonSum a ∈ Finset.Ioc N (2*N) ∧
      ∀ j, rowSum (a j) = commonSum a
  have arrayFacts (a : ↥arrays) :
      (∀ j i, 0 < (a.val j i : ℕ)) ∧ commonSum a.val ∈ Finset.Ioc N (2*N) ∧
        ∀ j, rowSum (a.val j) = commonSum a.val :=
    (Finset.mem_filter.mp a.property).2
  change arrays.card ≤ ∑ n ∈ Finset.Ioc N (2*N), Erdos322.representationCount k n ^ (m+1)
  rw [Finset.card_eq_sum_card_fiberwise (f := commonSum) (t := Finset.Ioc N (2*N))
    (fun a ha => (arrayFacts ⟨a, ha⟩).2.1)]
  apply Finset.sum_le_sum
  intro n _
  let fiber := arrays.filter fun a => commonSum a = n
  let reps := Finset.univ.filter fun b : Fin k → Fin (n+1) =>
    (∀ i, 0 < (b i : ℕ)) ∧ ∑ i, (b i : ℕ)^k = n
  have facts (a : ↥fiber) :
      (∀ j i, 0 < (a.val j i : ℕ)) ∧ ∀ j, rowSum (a.val j) = n := by
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp a.property
    obtain ⟨hpos, _, hsum⟩ := arrayFacts ⟨a.val, ha⟩
    exact ⟨hpos, fun j => (hsum j).trans hn⟩
  -- adapted from `count_ge` in proofs/Erdos322.erdos_322.R1.H1.lean
  have entryBound (a : ↥fiber) (j : Fin (m+1)) (i : Fin k) :
      (a.val j i : ℕ) < n+1 := by
    have hk0 : k ≠ 0 := by omega
    have hle : (a.val j i : ℕ) ≤ n := calc
      (a.val j i : ℕ) ≤ (a.val j i : ℕ)^k := Nat.le_self_pow hk0 _
      _ ≤ rowSum (a.val j) :=
        Finset.single_le_sum (f := fun l => (a.val j l : ℕ)^k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = n := (facts a).2 j
    exact Nat.lt_succ_of_le hle
  let row (a : ↥fiber) (j : Fin (m+1)) (i : Fin k) : Fin (n+1) :=
    ⟨a.val j i, entryBound a j i⟩
  let encode (a : ↥fiber) (j : Fin (m+1)) : ↥reps :=
    ⟨row a j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (facts a).1 j, (facts a).2 j⟩⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    funext j i
    apply Fin.ext
    exact congrArg (fun f : Fin (m+1) → ↥reps => ((f j).val i : ℕ)) hab
  change fiber.card ≤ reps.card ^ (m+1)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective encode hinj
