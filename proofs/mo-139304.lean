import OMAStatements.S_mo_139304

open OMA.S_mo_139304

lemma mo139304_card (m : ℕ) : (Finset.univ : Finset (V m)).card = 2 * m := by
  simp [V, Nat.mul_comm]

lemma mo139304_matching_vol (m : ℕ) (s : Finset (V m)) :
    vol (matching m) s = s.card := by
  simp [vol, matching]

lemma mo139304_matching_h (m : ℕ) (hm : 2 ≤ m) : h (matching m) = 0 := by
  classical
  let i : Fin m := ⟨0, by omega⟩
  let a : V m := (i, false)
  let b : V m := (i, true)
  let s : Finset (V m) := {a, b}
  have hab : a ≠ b := by simp [a, b]
  have hs : s.card = 2 := by simp [s, hab]
  have hc : cut (matching m) s = 0 := by
    unfold cut
    apply Finset.sum_eq_zero
    intro v hv
    have hv' : v = a ∨ v = b := by simpa [s] using hv
    rcases hv' with rfl | rfl
    · simp [matching, a, b, s]
    · simp [matching, a, b, s]
  let S : Set ℝ := {x | ∃ t, 0 < vol (matching m) t ∧
    2 * vol (matching m) t ≤ vol (matching m) Finset.univ ∧
    x = (cut (matching m) t : ℝ) / vol (matching m) t}
  have hmem : 0 ∈ S := by
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [mo139304_matching_vol, hs]
      omega
    · rw [mo139304_matching_vol, mo139304_matching_vol, hs, mo139304_card]
      omega
    · simp [hc]
  have hl : ∀ x ∈ S, 0 ≤ x := by
    rintro x ⟨t, _, _, rfl⟩
    positivity
  change sInf S = 0
  exact le_antisymm (csInf_le ⟨0, hl⟩ hmem) (le_csInf ⟨0, hmem⟩ hl)

lemma mo139304_complete_vol (m : ℕ) (s : Finset (V m)) :
    vol (complete m) s = s.card * (2 * m - 1) := by
  unfold vol
  have hd (v : V m) : (complete m v).card = 2 * m - 1 := by
    rw [complete, Finset.card_erase_of_mem (Finset.mem_univ _), mo139304_card]
  simp [hd, Nat.mul_comm]

lemma mo139304_complete_cut (m : ℕ) (s : Finset (V m)) :
    cut (complete m) s = s.card * (2 * m - s.card) := by
  classical
  unfold cut
  calc
    (∑ v ∈ s, (complete m v \ s).card) =
        ∑ _v ∈ s, (2 * m - s.card) := by
      apply Finset.sum_congr rfl
      intro v hv
      have he : complete m v \ s = Finset.univ \ s := by
        ext w
        by_cases hw : w ∈ s
        · simp [hw]
        · have hwv : w ≠ v := by
            intro h
            exact hw (h.symm ▸ hv)
          simp [complete, hw, hwv]
      rw [he, Finset.card_sdiff, Finset.inter_univ, mo139304_card]
    _ = _ := by simp [Nat.mul_comm]

lemma mo139304_complete_ratio (m : ℕ) (hm : 2 ≤ m)
    (s : Finset (V m)) (hs : 0 < s.card) :
    (cut (complete m) s : ℝ) / vol (complete m) s =
      (↑(2 * m - s.card) : ℝ) / (2 * ↑m - 1) := by
  have hd : 0 < (2 * m - 1 : ℕ) := by omega
  have hd' : (↑(2 * m - 1 : ℕ) : ℝ) = 2 * ↑m - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    rfl
  rw [mo139304_complete_cut, mo139304_complete_vol, ← hd', Nat.cast_mul, Nat.cast_mul]
  have hs' : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hd'' : (0 : ℝ) < (↑(2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast hd
  apply (div_eq_div_iff (mul_ne_zero hs'.ne' hd''.ne') hd''.ne').2
  ring

lemma mo139304_complete_h (m : ℕ) (hm : 2 ≤ m) :
    h (complete m) = (m : ℝ) / (2 * m - 1) := by
  classical
  let S : Set ℝ := {x | ∃ t, 0 < vol (complete m) t ∧
    2 * vol (complete m) t ≤ vol (complete m) Finset.univ ∧
    x = (cut (complete m) t : ℝ) / vol (complete m) t}
  let c : ℝ := (m : ℝ) / (2 * m - 1)
  have hd : 0 < (2 * m - 1 : ℕ) := by omega
  let s : Finset (V m) := Finset.univ.image (fun i : Fin m => (i, false))
  have hs : s.card = m := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  have hmem : c ∈ S := by
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [mo139304_complete_vol, hs]
      exact Nat.mul_pos (by omega) hd
    · rw [mo139304_complete_vol, mo139304_complete_vol, hs, mo139304_card, Nat.mul_assoc]
    · rw [mo139304_complete_ratio m hm s (by omega), hs]
      have he : 2 * m - m = m := by omega
      rw [he]
  have hl : ∀ x ∈ S, c ≤ x := by
    rintro x ⟨t, ht, hhalf, rfl⟩
    rw [mo139304_complete_vol] at ht
    have ht' : 0 < t.card := by
      by_contra! hn
      have hz : t.card = 0 := by omega
      simp [hz] at ht
    rw [mo139304_complete_vol, mo139304_complete_vol, mo139304_card, ← Nat.mul_assoc] at hhalf
    have htm : t.card ≤ m := by
      by_contra! hn
      have hlt := Nat.mul_lt_mul_of_pos_right (show 2 * m < 2 * t.card by omega) hd
      exact (not_lt_of_ge hhalf) hlt
    rw [mo139304_complete_ratio m hm t ht']
    apply div_le_div_of_nonneg_right
    · exact_mod_cast (show m ≤ 2 * m - t.card by omega)
    · have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  change sInf S = c
  exact le_antisymm (csInf_le ⟨c, hl⟩ hmem) (le_csInf ⟨c, hmem⟩ hl)

theorem OMA.solution : type_of% @OMA.S_mo_139304.main := by
  intro m hm p hp hp'
  simp only [avg, mo139304_matching_h m hm, mo139304_complete_h m hm]
  constructor <;> ring
