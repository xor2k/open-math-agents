import OMAStatements.S_mo_513051

namespace OMA.S_mo_513051.Proof

private theorem sumInt_zero (k : Nat) : sumInt k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumInt, ih]

private theorem sumInt_single (k : Nat) (f : Fin k → Int) (i : Fin k)
    (h : ∀ j : Fin k, j ≠ i → f j = 0) : sumInt k f = f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    change f 0 + sumInt k (fun j => f j.succ) = f i
    cases i using Fin.cases with
    | zero =>
      have hz : (fun j : Fin k => f j.succ) = fun _ => 0 := by
        funext j
        exact h j.succ (Fin.succ_ne_zero j)
      simp [hz, sumInt_zero]
    | succ i' =>
      have hz : f 0 = 0 := h 0 (Fin.succ_ne_zero i').symm
      have hs := ih (fun j => f j.succ) i'
        (fun j hj => h j.succ (fun he => hj (Fin.succ_inj.mp he)))
      simp [hz, hs]

private theorem numEquiv_iff_eq (k : Nat) (γ1 γ2 : RelCycle k) :
    numEquiv k γ1 γ2 ↔ γ1 = γ2 := by
  constructor
  · intro h
    have hf : γ1.f = γ2.f := by
      simpa [interPair, sectionDiv, sumInt_zero] using h (sectionDiv k)
    have he : γ1.e = γ2.e := by
      funext i
      have hi := h ⟨0, 0, fun j => if j = i then 1 else 0⟩
      simp [interPair] at hi
      have hs (γ : RelCycle k) :
          sumInt k (fun j => γ.e j * if j = i then 1 else 0) = γ.e i := by
        rw [sumInt_single k _ i]
        · simp
        · intro j hj
          simp [hj]
      rw [hs, hs] at hi
      omega
    cases γ1
    cases γ2
    simp_all
  · intro h D
    rw [h]

private theorem linComb_e_eq_zero (k m : Nat) (a : Fin m → Int) (C : Fin m → RelCycle k)
    (hC : ∀ j : Fin m, ∃ n : Int, C j = RelCycle.smul n (fiberClass k)) (i : Fin k) :
    (RelCycle.linComb k m a C).e i = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases hC 0 with ⟨n, hn⟩
    have hz : (C 0).e i = 0 := by
      simp [hn, RelCycle.smul, fiberClass]
    have hs := ih (fun j => a j.succ) (fun j => C j.succ) (fun j => hC j.succ)
    change a 0 * (C 0).e i +
      (RelCycle.linComb k m (fun j => a j.succ) (fun j => C j.succ)).e i = 0
    simp [hz, hs]

end OMA.S_mo_513051.Proof

open OMA.S_mo_513051 OMA.S_mo_513051.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_513051.main := by
  refine ⟨numEquiv_iff_eq, ?_, ?_, ?_⟩
  · intro k i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [RelCycle.add, excClass, strictFiberClass, fiberClass]
      funext j
      by_cases hj : j = i <;> simp [hj]
    · simp [interPair, excClass, RelCycle.toDiv]
      rw [sumInt_single k _ i]
      · simp
      · intro j hj
        simp [hj]
    · simp [interPair, strictFiberClass, RelCycle.toDiv]
      rw [sumInt_single k _ i]
      · simp
      · intro j hj
        simp [hj]
    · simp [interPair, excClass, strictFiberClass, RelCycle.toDiv]
      rw [sumInt_single k _ i]
      · simp
      · intro j hj
        simp [hj]
    · simp [interPair, fiberClass, RelCycle.toDiv, sumInt_zero]
    · simp [interPair, fiberClass, excClass, RelCycle.toDiv, sumInt_zero]
    · simp [interPair, fiberClass, strictFiberClass, RelCycle.toDiv, sumInt_zero]
    · simp [interPair, fiberClass, sectionDiv, sumInt_zero]
  · intro k i m a C hC d hd
    constructor
    · intro h
      rw [numEquiv_iff_eq] at h
      have hi := congrArg (fun γ => γ.e i) h
      simp [RelCycle.smul, excClass, linComb_e_eq_zero k m a C hC i] at hi
      exact hd hi
    · intro h
      rw [numEquiv_iff_eq] at h
      have hi := congrArg (fun γ => γ.e i) h
      simp [RelCycle.smul, strictFiberClass, linComb_e_eq_zero k m a C hC i] at hi
      omega
  · constructor
    · intro u v w t ht _ hv hu htw
      refine ⟨hu, hv, ?_⟩
      rcases Int.mul_eq_zero.mp htw with h2t | hw
      · omega
      · exact hw
    · intro u v w
      simp [conicEq, Int.mul_eq_zero]
