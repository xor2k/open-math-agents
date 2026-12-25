import OMAStatements.S_mo_247875
open OMA.S_mo_247875

private theorem spos (n : ℕ) (hn : n ≠ 0) : s n ≠ 0 := by
  unfold s
  split
  · exact_mod_cast (show n / 2 ≠ 0 by omega)
  · exact one_ne_zero

private theorem rule (i j : ℕ) : structureCoeff (i+1) (j+1) * s (i+1+(j+1)) =
      s (i+1) * structureCoeff i (j+1) +
      (if (i+1)%2 = 0 then 1 else -1) * s (j+1) * structureCoeff (i+1) j := by
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h <;>
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with k|k
  · simp [s, structureCoeff, h,k, show (i+1)%2 = 1 by omega, show (j+1)%2 = 1 by omega]
  · simp [s, structureCoeff, h,k, show (i+1)%2 = 1 by omega, show (j+1)%2 = 0 by omega,
      show (i+1+(j+1))%2 = 1 by omega]
  · simp [s, structureCoeff, h,k, show (i+1)%2 = 0 by omega, show (j+1)%2 = 1 by omega,
      show (i+1+(j+1))%2 = 1 by omega]
  · simp [s, structureCoeff, h,k, show (i+1)%2 = 0 by omega, show (j+1)%2 = 0 by omega,
      show (i+1+(j+1))%2 = 0 by omega,
      show (i+1+(j+1))/2 = (i+1)/2 + (j+1)/2 by omega]

private theorem der (p : ℕ) (t : ℚ) :
    derivation p t ↔ (p = 1 ∨ p = 2 ∨ t = 0) := by
  constructor
  · intro h
    by_cases hz : p = 0
    · subst p
      have he := h 0 0
      simp [structureCoeff] at he
      exact Or.inr (Or.inr (by linarith))
    by_cases h₁ : p = 1
    · exact Or.inl h₁
    by_cases h₂ : p = 2
    · exact Or.inr (Or.inl h₂)
    have he := h 2 (p-2)
    simp [structureCoeff, show 2 + (p-2) = p by omega, show p-2 ≠ 0 by omega] at he
    exact Or.inr (Or.inr he)
  · rintro (rfl|rfl|rfl) i j
    · by_cases hi : i = 0
      · subst i; simp [structureCoeff]
      by_cases hj : j = 0
      · subst j; simp [structureCoeff]
      simp [hi, hj, show i+j ≠ 1 by omega]
    · by_cases hi : i = 0
      · subst i; simp [structureCoeff]
      by_cases hj : j = 0
      · subst j; simp [structureCoeff]
      by_cases hij : i+j = 2
      · have hi' : i = 1 := by omega
        have hj' : j = 1 := by omega
        subst i; subst j; norm_num [structureCoeff]
      simp [hi,hj,hij]
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  refine ⟨⟨⟨(0,1), by simp, rfl⟩, ?_⟩, rule, ?_, ?_, ?_, der, ?_⟩
  · intro a ha
    exact ⟨(0,1), by simp, by simp [times, ha]⟩
  · intro n a b
    simp [diff,times,mul_left_comm]
  · intro n a
    simp [diff]
  · intro n a
    constructor
    · intro h
      have ha : a.1 = 0 := by
        split at h
        · exact h
        · rename_i hn
          have he := congrArg Prod.snd h
          exact (mul_eq_zero.mp he).resolve_left (spos n hn)
      refine ⟨(a.2 / s (n+1), 0), ?_⟩
      apply Prod.ext
      · exact ha.symm
      · exact mul_div_cancel₀ _ (spos (n+1) (by omega))
    · rintro ⟨b, rfl⟩
      simp [diff]
  · intro p t a
    simp [evalAt, diff]
