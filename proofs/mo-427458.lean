import OMAStatements.S_mo_427458

open OMA.S_mo_427458

theorem OMA.solution : type_of% @OMA.S_mo_427458.main := by
  classical
  refine ⟨?_⟩
  intro e
  have large_eq (x y : largeCompletion) : x = y := by
    unfold largeCompletion at x y
    refine Subtype.ext ?_
    funext n
    exact (x.property.1 n).trans (y.property.1 n).symm
  have snoc_all_zero (n : ℕ) (w : Word n) :
      (∀ i, (Fin.snoc w 0 : Word (n + 1)) i = 0) ↔ (∀ i, w i = 0) := by
    constructor
    · intro h i
      simpa using h i.castSucc
    · intro h i
      refine Fin.lastCases
        (motive := fun j => (Fin.snoc w 0 : Word (n + 1)) j = 0) ?_ ?_ i
      · simp
      · intro j
        simpa using h j
  let f : (n : ℕ) → Coeff n :=
    fun n w => if ∀ i, w i = 0 then 0 else 1
  let zeroFamily : smallCompletion :=
    ⟨fun _ _ => 0, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  let nonzeroFamily : smallCompletion := ⟨f, by
    constructor
    · intro n
      simp [action, f]
    · intro n
      funext w
      simp only [transition, f, snoc_all_zero]⟩
  have hFamilies : zeroFamily = nonzeroFamily :=
    e.injective (large_eq (e zeroFamily) (e nonzeroFamily))
  have hCoeff :=
    congrArg (fun v : smallCompletion => v.val 1 (fun _ => 1)) hFamilies
  change (0 : ZMod 2) = f 1 (fun _ => 1) at hCoeff
  have hWord : ¬ (∀ _ : Fin 1, (1 : Fin 2) = 0) := by
    intro h
    have hBit : (1 : Fin 2) ≠ 0 := by decide
    exact hBit (h 0)
  have hZeroOne : (0 : ZMod 2) = 1 := by
    simpa only [f, if_neg hWord] using hCoeff
  exact zero_ne_one hZeroOne
