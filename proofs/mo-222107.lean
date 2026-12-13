import OMAStatements.S_mo_222107
import Mathlib.Tactic.Ring

open OMA.S_mo_222107

namespace VermaProof

private theorem dominant {Λ I : Type} (D : BGGReciprocityData Λ I)
    (l : Λ) (h : VermaIsProjective D l) : IsDominant D l := by
  intro i hi
  have hb := D.verma_embed l i hi
  rw [← D.bgg_reciprocity, h _ (D.dotRefl_ne_of_neg l i hi)] at hb
  omega

private theorem projective (l : Int) :
    VermaIsProjective sl2BGGData l ↔ -1 ≤ l := by
  constructor
  · intro h
    have hn := dominant _ _ h ()
    change ¬ l + 1 < 0 at hn
    omega
  · intro hl μ hμ
    change (if μ = l ∨ (0 ≤ μ ∧ l = -μ - 2) then 1 else 0 : Nat) = 0
    exact if_neg (by omega)

end VermaProof

open VermaProof

theorem OMA.solution : type_of% @OMA.S_mo_222107.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Λ I D
    have crit : ∀ l, VermaIsProjective D l ↔ ∀ μ, μ ≠ l → D.jhMult μ l = 0 := by
      intro l
      simp only [VermaIsProjective, D.bgg_reciprocity]
    refine ⟨dominant D, crit, ?_⟩
    intro upper l
    refine ⟨dominant D l, fun hd => (crit l).mpr ?_⟩
    intro μ hμ
    by_contra hn
    exact upper μ l (Nat.pos_of_ne_zero hn) hμ hd
  · intro μ v
    refine ⟨?_, ?_, ?_⟩
    · funext k
      simp [seqBracket, seqSmul, sl2H, sl2E, Int.ofNat_eq_natCast]
      ring
    · funext k
      cases k <;> simp [seqBracket, seqSmul, sl2H, sl2F, Int.ofNat_eq_natCast] <;> ring
    · funext k
      cases k <;> simp [seqBracket, sl2E, sl2F, sl2H, Int.ofNat_eq_natCast] <;> ring
  · intro l hl
    let m := (-(l + 1)).toNat
    have hm : (m : Int) = -(l + 1) := by omega
    have shift (v : Nat → Int) (j : Nat) : vermaEmbed l v (j + m) = v j := by
      change (if j + m < m then 0 else v (j + m - m)) = v j
      rw [if_neg (by omega), Nat.add_sub_cancel]
    have low (v : Nat → Int) (k : Nat) (hk : k < m) : vermaEmbed l v k = 0 :=
      if_pos hk
    refine ⟨?_, ?_, ?_⟩
    · intro v w h
      funext j
      rw [← shift v j, h, shift]
    · funext k
      simp only [vermaEmbed, pbwBasis]
      split_ifs <;> first | rfl | omega
    · intro v
      refine ⟨?_, ?_, ?_⟩
      · funext k
        by_cases hk : k < m
        · simp only [sl2H, low _ k hk, mul_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
          rw [shift, sl2H, sl2H, shift]
          simp only [Int.ofNat_eq_natCast, Nat.cast_add, hm]
          ring
      · funext k
        cases k with
        | zero => exact low _ 0 (by omega)
        | succ k =>
          rw [sl2F]
          by_cases hk : k < m
          · rw [low _ k hk]
            by_cases hs : k + 1 < m
            · exact low _ _ hs
            · rw [show k + 1 = 0 + m by omega, shift, sl2F]
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
            rw [show j + m + 1 = j + 1 + m by omega, shift, shift, sl2F]
      · funext k
        by_cases hk : k < m
        · rw [low _ k hk, sl2E]
          by_cases hs : k + 1 < m
          · rw [low _ _ hs, mul_zero]
          · have hz : -l - 2 - Int.ofNat k = 0 := by rw [Int.ofNat_eq_natCast]; omega
            rw [hz, mul_zero, zero_mul]
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by omega⟩
          rw [shift, sl2E, sl2E, show j + m + 1 = j + 1 + m by omega, shift]
          simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, hm]
          ring
  · intro l μ k hl hk h heq
    cases k with
    | zero => omega
    | succ j =>
      rw [Int.ofNat_eq_natCast] at heq
      have hz := congrFun h j
      simp [sl2E, pbwBasis, Int.ofNat_eq_natCast, mul_eq_zero] at hz
      omega
  · refine ⟨?_, projective, (projective 0).mpr (by decide),
      (projective (-1)).mpr (by decide), fun h => ?_⟩
    · intro l
      change (∀ _ : Unit, ¬ l + 1 < 0) ↔ -1 ≤ l
      constructor
      · intro h
        have := h ()
        omega
      · intro h i
        omega
    · have := (projective (-2)).mp h
      omega
