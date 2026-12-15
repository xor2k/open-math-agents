import OMAStatements.S_mo_260008

namespace OMA.S_mo_260008.Proof

private def encBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, α => (if α 0 then 1 else 0) + 2 * encBits m (fun i => α (i + 1))

private def decBits : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m + 1, x, 0 => x % 2 == 1
  | m + 1, x, i + 1 => decBits m (x / 2) i

private lemma encBits_lt (m : Nat) (α : Nat → Bool) : encBits m α < 2 ^ m := by
  induction m generalizing α with
  | zero => simp [encBits]
  | succ m ih =>
    simp only [encBits, Nat.pow_succ]
    have h := ih (fun i => α (i + 1))
    cases α 0 <;> simp <;> omega

private lemma encBits_congr (m : Nat) (α β : Nat → Bool)
    (h : ∀ i, i < m → α i = β i) : encBits m α = encBits m β := by
  induction m generalizing α β with
  | zero => rfl
  | succ m ih =>
    simp only [encBits]
    have h1 : encBits m (fun i => α (i + 1)) = encBits m (fun i => β (i + 1)) :=
      ih _ _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    rw [h 0 (Nat.zero_lt_succ m), h1]

private lemma decBits_encBits (m : Nat) (α : Nat → Bool) (i : Nat) :
    decBits m (encBits m α) i = if i < m then α i else false := by
  induction m generalizing α i with
  | zero => simp [decBits]
  | succ m ih =>
    cases i with
    | zero =>
      simp only [decBits, encBits, Nat.zero_lt_succ, ↓reduceIte]
      cases α 0 <;> simp
    | succ i =>
      simp only [decBits, encBits]
      have hdiv : ((if α 0 then 1 else 0) + 2 * encBits m (fun j => α (j + 1))) / 2 =
          encBits m (fun j => α (j + 1)) := by
        cases α 0 <;> simp <;> omega
      simp only [hdiv, ih, Nat.succ_lt_succ_iff]

private lemma encBits_decBits (m : Nat) (x : Nat) (hx : x < 2 ^ m) :
    encBits m (decBits m x) = x := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    simp only [encBits]
    omega
  | succ m ih =>
    simp only [encBits, decBits]
    have hx' : x / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hx
      omega
    rw [ih (x / 2) hx']
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private lemma decBits_ge (m x i : Nat) (hi : m ≤ i) : decBits m x i = false := by
  induction m generalizing x i with
  | zero => rfl
  | succ m ih =>
    cases i with
    | zero => omega
    | succ i => exact ih (x / 2) i (Nat.le_of_succ_le_succ hi)

private lemma xorList_congr (k : Nat) (f g : Nat → Bool)
    (h : ∀ j, j < k → f j = g j) : xorList k f = xorList k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorList]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma xorList_false (k : Nat) (f : Nat → Bool)
    (h : ∀ j, j < k → f j = false) : xorList k f = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorList]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]
    rfl

private lemma closed_restrict (n : Nat) (α : Nat → Bool) (h : IsH1Class n 0 α) :
    restrictClass n α = α := by
  funext i
  unfold restrictClass
  split
  · rfl
  · exact (h.1 i (by omega)).symm

private lemma hasCard_zero (n : Nat) : HasCard (IsH1Class n 0) (2 ^ n) := by
  refine ⟨encBits n, decBits n, ?_, ?_⟩
  · intro α hα
    refine ⟨encBits_lt n α, ?_⟩
    exact (funext (decBits_encBits n α)).trans (closed_restrict n α hα)
  · intro m hm
    exact ⟨⟨fun i hi => decBits_ge n m i hi, rfl⟩, encBits_decBits n m hm⟩

private lemma isB2Zero_succ (n k : Nat) : IsB2Zero n (k + 1) := by
  refine ⟨fun i => decide (i = n + k), ?_, ?_⟩
  · intro i hi
    simp only [decide_eq_false_iff_not]
    omega
  · unfold coboundary1
    rw [xorList]
    have h0 : xorList k (fun j => decide (n + j = n + k)) = false := by
      apply xorList_false
      intro j hj
      simp only [decide_eq_false_iff_not]
      omega
    rw [h0]
    simp

private lemma coboundary_congr (n k : Nat) (α β : Nat → Bool)
    (h : ∀ i, i < n + k → α i = β i) :
    coboundary1 n k α = coboundary1 n k β := by
  apply xorList_congr
  intro j hj
  exact h (n + j) (by omega)

private lemma hasCard_succ (n k : Nat) :
    HasCard (IsH1Class n (k + 1)) (2 ^ (n + k)) := by
  let dec : Nat → Nat → Bool := fun m i =>
    if i < n + k then decBits (n + k) m i
    else if i = n + k then coboundary1 n k (decBits (n + k) m)
    else false
  have dec_lt (m i : Nat) (hi : i < n + k) : dec m i = decBits (n + k) m i := by
    simp [dec, hi]
  have last (m : Nat) : dec m (n + k) = coboundary1 n k (decBits (n + k) m) := by
    simp [dec]
  refine ⟨encBits (n + k), dec, ?_, ?_⟩
  · intro α hα
    refine ⟨encBits_lt (n + k) α, ?_⟩
    have recover (i : Nat) (hi : i < n + k) :
        decBits (n + k) (encBits (n + k) α) i = α i := by
      rw [decBits_encBits, if_pos hi]
    funext i
    by_cases hi : i < n + k
    · rw [dec_lt _ i hi, recover i hi]
    by_cases he : i = n + k
    · subst i
      rw [last, coboundary_congr n k _ α recover]
      have hx : ∀ a b : Bool, xor a b = false → a = b := by decide
      exact hx _ _ hα.2
    · simp only [dec, hi, he, ↓reduceIte]
      exact (hα.1 i (by omega)).symm
  · intro m hm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have h1 : ¬ i < n + k := by omega
      have h2 : i ≠ n + k := by omega
      simp [dec, h1, h2]
    · change xor (coboundary1 n k (dec m)) (dec m (n + k)) = false
      rw [coboundary_congr n k _ _ (dec_lt m), last, Bool.xor_self]
    · rw [encBits_congr (n + k) _ _ (dec_lt m), encBits_decBits _ _ hm]

private lemma closed_exp (n k : Nat) : (2 - eulerChar n k).toNat = n + k := by
  unfold eulerChar
  omega

private lemma punctured_exp (n k : Nat) : (1 - eulerChar n (k + 1)).toNat = n + k := by
  unfold eulerChar
  omega

end OMA.S_mo_260008.Proof

open OMA.S_mo_260008 OMA.S_mo_260008.Proof

theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  intro n
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨α, _, hcb⟩
    simp [coboundary1, xorList] at hcb
  · rw [closed_exp n 0, Nat.add_zero]
    exact hasCard_zero n
  · intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [punctured_exp n k, closed_exp n (k + 1), punctured_exp n (k + 1)]
      have hd : 2 * 2 ^ (n + k) = 2 ^ (n + (k + 1)) := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
      refine ⟨isB2Zero_succ n k, hasCard_succ n k, hd, ?_, ?_, ?_, hd.symm⟩
      · rw [← hd]
        have hpos : 0 < 2 ^ (n + k) := Nat.two_pow_pos _
        omega
      · intro α hα
        rw [closed_restrict n α hα]
        refine ⟨fun i hi => hα.1 i (by omega), ?_⟩
        apply xorList_false
        intro j _
        exact hα.1 (n + j) (by omega)
      · intro α β hα hβ heq
        rw [closed_restrict n α hα, closed_restrict n β hβ] at heq
        exact heq
  · intro β hβ
    have hβn : β n = false := by
      have hcb := hβ.2
      simpa [coboundary1, xorList] using hcb
    have h0 : IsH1Class n 0 β := by
      refine ⟨?_, rfl⟩
      intro i hi
      by_cases hin : i = n
      · subst i
        exact hβn
      · exact hβ.1 i (by omega)
    exact ⟨β, h0, closed_restrict n β h0⟩
  · rw [punctured_exp n 0, closed_exp n 0]
