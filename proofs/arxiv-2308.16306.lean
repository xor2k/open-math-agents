import OMAStatements.S_arxiv_2308_16306
import Mathlib

open OMA.S_arxiv_2308_16306

lemma contracted_isCartan {ι : Type*} (B : ι → ι → ℤ) (p m : ι)
    (hB : IsCartan B) (hpp : B p p = -2 * B p m) (hmm : B m m = B p p) :
    IsCartan (contracted B p m) := by
  unfold IsCartan at hB ⊢
  obtain ⟨hSymm, hDiag, hOff⟩ := hB
  have hnone : contracted B p m none none = B p p := by
    dsimp [contracted]
    rw [hSymm m p, hmm, hpp]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        dsimp [contracted]
        rw [hSymm p j, hSymm m j]
    | some i =>
      cases y with
      | none =>
        dsimp [contracted]
        rw [hSymm i p, hSymm i m]
      | some j =>
        dsimp [contracted]
        exact hSymm i j
  · intro x
    cases x with
    | none =>
      rw [hnone]
      exact hDiag p
    | some i =>
      dsimp [contracted]
      exact hDiag i
  · intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (hxy rfl)
      | some j =>
        obtain ⟨n1, hn1⟩ := hOff p j (Ne.symm j.2.1)
        obtain ⟨n2, hn2⟩ := hOff m j (Ne.symm j.2.2)
        refine ⟨n1 + n2, ?_⟩
        rw [hnone]
        dsimp [contracted]
        have h1 : 2 * (B p j + B m j) = 2 * B p j + 2 * B m j := by ring
        rw [h1, hn1, hn2, hmm]
        push_cast
        ring
    | some i =>
      cases y with
      | none =>
        obtain ⟨n1, hn1⟩ := hOff i p i.2.1
        obtain ⟨n2, hn2⟩ := hOff i m i.2.2
        refine ⟨n1 + n2, ?_⟩
        dsimp [contracted]
        have h1 : 2 * (B i p + B i m) = 2 * B i p + 2 * B i m := by ring
        rw [h1, hn1, hn2]
        push_cast
        ring
      | some j =>
        have hij : (i : ι) ≠ (j : ι) := by
          intro h
          apply hxy
          exact congrArg some (Subtype.ext h)
        dsimp [contracted]
        exact hOff i j hij

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16306.main := by
  intro ι _ B p m hB hpp hmm
  exact contracted_isCartan B p m hB hpp hmm
