import OMAStatements.S_mo_393003

namespace OMA.Mo393003Proof

open OMA.S_mo_393003

private def Matches (p : Height) (s : Sig) : Prop :=
  p.h = p.m + (s.2.length : ℤ) ∧
  p.down = s.1.head? ∧ p.up = s.2.getLast?

private theorem step_matches (i k a : ℕ) (p : Height) (s : Sig)
    (hs : Matches p s) : Matches (walk i k a p) (pairStep i k a s) := by
  rcases s with ⟨ds, us⟩
  rcases hs with ⟨hh, hd, hu⟩
  simp only [Prod.fst, Prod.snd] at hh hd hu
  by_cases ha : a = i
  · cases us with
    | nil =>
      have he : p.h = p.m := by simpa using hh
      simp [Matches, walk, pairStep, ha, he, hd]
    | cons b bs =>
      have he : p.h ≠ p.m := by
        simp at hh
        omega
      simp [Matches, walk, pairStep, ha, he, hd, hu, List.getLast?_cons_cons] at hh ⊢
      omega
  · by_cases hb : a = i + 1
    · cases us with
      | nil =>
        have hl : p.h - 1 < p.m := by
          simp at hh
          omega
        simp [Matches, walk, pairStep, ha, hb, hl]
      | cons b bs =>
        have hl : ¬ p.h - 1 < p.m := by
          simp at hh
          omega
        cases bs with
        | nil =>
          have he : p.h - 1 = p.m := by
            simp at hh
            omega
          simp [Matches, walk, pairStep, ha, hb, hl, he, hd]
        | cons c cs =>
          have he : p.h - 1 ≠ p.m := by
            simp at hh
            omega
          simp [Matches, walk, pairStep, ha, hb, hl, he, hd, hu,
            List.getLast?_cons_cons] at hh ⊢
          omega
    · simpa only [walk, pairStep, if_neg ha, if_neg hb] using
        (show Matches p (ds, us) from ⟨hh, hd, hu⟩)

private theorem scan_matches (i : ℕ) (xs : List ℕ) (k : ℕ) (p : Height)
    (s : Sig) (hs : Matches p s) :
    Matches (scan (walk i) k p xs) (scan (pairStep i) k s xs) := by
  induction xs generalizing k p s with
  | nil => exact hs
  | cons a xs ih =>
    exact ih (k + 1) (walk i k a p) (pairStep i k a s) (step_matches i k a p s hs)

end OMA.Mo393003Proof

theorem OMA.solution : type_of% @OMA.S_mo_393003.main := by
  intro n i w _ _
  have hs := OMA.Mo393003Proof.scan_matches i w.reverse 0 ⟨0, 0, none, none⟩
    ([], []) (by simp [OMA.Mo393003Proof.Matches])
  exact ⟨congrArg _ hs.2.1, congrArg _ hs.2.2⟩
