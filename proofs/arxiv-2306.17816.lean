import OMAStatements.S_arxiv_2306_17816
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2306_17816

private theorem quarterSquare_add_two (n : ℤ) :
    quarterSquare (n + 2) = quarterSquare n + n + 1 := by
  unfold quarterSquare
  rw [show (n + 2) ^ 2 = n ^ 2 + (n + 1) * 4 by ring,
    Int.add_mul_ediv_right _ _ (by decide : (4 : ℤ) ≠ 0)]
  omega

private theorem halfSquare_add_two (n : ℤ) :
    halfSquare (n + 2) = halfSquare n + 2 * n + 2 := by
  unfold halfSquare
  rw [show (n + 2) ^ 2 = n ^ 2 + (2 * n + 2) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
  omega

private theorem sRegion_zero_of_tRegion (n : ℕ) {h q : ℤ}
    (ht : tRegion (↑(n + 1 : ℕ)) n h q) : sRegion (↑(n + 1 : ℕ)) 0 h q := by
  have hsq : 2 * quarterSquare (↑(n + 1 : ℕ)) ≤ halfSquare (↑(n + 1 : ℕ)) := by
    unfold quarterSquare halfSquare
    omega
  obtain ⟨hl, hu, hq⟩ := ht
  exact ⟨hl, by omega, by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S hs n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      intro i hi
      omega
    | 1 =>
      intro i hi h q
      have : i = 0 := by omega
      subst i
      constructor
      · intro ht
        rcases hs.tOne h q ht with ⟨rfl, rfl | rfl⟩ <;>
          norm_num [tRegion, quarterSquare, halfSquare]
      · intro hS
        rcases hs.sOne h q hS with ⟨rfl, rfl | rfl⟩ <;>
          norm_num [sRegion, quarterSquare, halfSquare]
    | 2 =>
      have tLast (h q : ℤ) (ht : T 2 1 h q) : tRegion 2 1 h q := by
        have hm := hs.tTwoOne h q ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with hm | hm | hm | hm <;>
          rcases hm with ⟨rfl, rfl⟩ <;> norm_num [tRegion, quarterSquare, halfSquare]
      intro i hi h q
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · constructor
        · intro ht
          rcases hs.tTwoZero h q ht with ⟨rfl, rfl | rfl⟩ <;>
            norm_num [tRegion, quarterSquare, halfSquare]
        · intro hS
          exact sRegion_zero_of_tRegion 1 (tLast h q (hs.sZero 1 h q hS))
      · refine ⟨tLast h q, ?_⟩
        intro hS
        have hm := hs.sTwoOne h q hS
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with hm | hm | hm | hm | hm | hm <;>
          rcases hm with ⟨rfl, rfl⟩ <;> norm_num [sRegion, quarterSquare, halfSquare]
    | k + 3 =>
      let n := k + 1
      have hn : 0 < n := by omega
      have smaller := ih n (show n < n + 2 by omega)
      have hQ : quarterSquare (↑(n + 2 : ℕ)) = quarterSquare n + n + 1 := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using quarterSquare_add_two (n : ℤ)
      have hH : halfSquare (↑(n + 2 : ℕ)) = halfSquare n + 2 * n + 2 := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using halfSquare_add_two (n : ℤ)
      -- At index zero, the S bound needs the T bound at the last index of this size.
      have tBounds : ∀ i : ℕ, i < n + 2 → ∀ h q : ℤ,
          T (n + 2) i h q → tRegion (↑(n + 2 : ℕ)) i h q := by
        intro i
        induction i with
        | zero =>
          intro _ h q ht
          obtain ⟨hl, hu, hq, _⟩ :=
            (smaller (n - 1) (by omega) h q).2 (hs.tZero n h q hn ht)
          rw [tRegion, hQ, hH]
          exact ⟨hl, by omega, by omega⟩
        | succ i prev =>
          intro hi h q ht
          rcases hs.tStep n i h q hn (by omega) ht with hp | ⟨hi', hsmall⟩ |
            ⟨heq, e, he, hsmall⟩
          · obtain ⟨hl, hu, hq⟩ := prev (by omega) h (q - 1) hp
            exact ⟨hl, hu, by omega⟩
          · obtain ⟨hl, hu, hq⟩ := (smaller i hi' _ _).1 hsmall
            rw [tRegion, hQ, hH]
            exact ⟨by omega, by omega, by omega⟩
          · subst i
            obtain ⟨hl, hu, hq⟩ := (smaller (n - 1) (by omega) _ _).1 hsmall
            have he' : -1 ≤ e := by omega
            rw [tRegion, hQ, hH]
            exact ⟨by omega, by omega, by omega⟩
      have sBounds : ∀ i : ℕ, i < n + 2 → ∀ h q : ℤ,
          S (n + 2) i h q → sRegion (↑(n + 2 : ℕ)) i h q := by
        intro i
        induction i with
        | zero =>
          intro _ h q hS
          exact sRegion_zero_of_tRegion (n + 1)
            (tBounds (n + 1) (by omega) h q (hs.sZero (n + 1) h q hS))
        | succ i prev =>
          intro hi h q hS
          rcases hs.sStep n i h q hn (by omega) hS with hp | ⟨hi', hsmall⟩ |
            ⟨heq, e, he, hsmall⟩
          · obtain ⟨hl, hu, hq, hq'⟩ := prev (by omega) h (q - 1) hp
            exact ⟨hl, by omega, by omega, by omega⟩
          · obtain ⟨hl, hu, hq, hq'⟩ := (smaller (i - 1) (by omega) _ _).2 hsmall
            rw [sRegion, hQ, hH]
            exact ⟨by omega, by omega, by omega, by omega⟩
          · subst i
            obtain ⟨hl, hu, hq, hq'⟩ := (smaller 0 hn _ _).2 hsmall
            have he' : -1 ≤ e := by omega
            rw [sRegion, hQ, hH]
            exact ⟨by omega, by omega, by omega, by omega⟩
      exact fun i hi h q => ⟨tBounds i hi h q, sBounds i hi h q⟩
