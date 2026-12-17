import OMAStatements.S_mo_338858

open OMA.S_mo_338858

namespace KL338858

private def p (u v : Fin 6) (k : Nat) : Int :=
  if s3Bruhat u v && k == 0 then 1 else 0

private lemma strictLen : ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v →
    s3Len u < s3Len v := by
  decide

private lemma r_zero (u v : Fin 6) (k : Nat) (hk : 4 ≤ k) : klR u v k = 0 := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  unfold klR
  split
  · simp [h0]
  split
  · split <;> simp [h0, h1, h2, h3]
  · rfl

private lemma fold_fixed {α : Type} (l : List α) (f : Int → α → Int)
    (h : ∀ a i, f a i = a) (a : Int) : l.foldl f a = a := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, h, ih]

private lemma rhs_zero (u v : Fin 6) (k : Nat) (hk : 4 ≤ k) :
    klDualityRHS u v p k = 0 := by
  have hm (z : Fin 6) : polyMul (klR u z) (p z v) k = 0 := by
    unfold polyMul
    apply fold_fixed
    intro a i
    by_cases hi : k - i = 0
    · simp [r_zero u z i (by omega)]
    · simp [p, hi]
  unfold klDualityRHS
  apply fold_fixed
  intro a z
  simp [hm]

private lemma dual : ∀ u v k, s3Bruhat u v = true → u ≠ v →
    (if k ≤ s3Len v - s3Len u then p u v (s3Len v - s3Len u - k) else 0) - p u v k =
      klDualityRHS u v p k := by
  intro u v k
  match k with
  | 0 => revert u v; decide
  | 1 => revert u v; decide
  | 2 => revert u v; decide
  | 3 => revert u v; decide
  | n + 4 =>
    intro _ _
    have bound : ∀ x : Fin 6, s3Len x ≤ 3 := by decide
    have hv := bound v
    have h : ¬ n + 4 ≤ s3Len v - s3Len u := by omega
    rw [if_neg h, rhs_zero u v (n + 4) (by omega)]
    simp [p]

private lemma rhs_congr (P : Fin 6 → Fin 6 → Nat → Int) (u v : Fin 6)
    (ih : ∀ z, s3Bruhat u z = true → u ≠ z → s3Bruhat z v = true → P z v 0 = 1) :
    klDualityRHS u v P 0 = klDualityRHS u v p 0 := by
  have mul0 (f g : Nat → Int) : polyMul f g 0 = f 0 * g 0 := by
    simp [polyMul]
  unfold klDualityRHS
  apply congrArg (fun f : Int → Fin 6 → Int => (List.finRange 6).foldl f 0)
  funext a z
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨huz, hne⟩, hzv⟩ := h
    simp [mul0, ih z huz hne hzv, p, hzv]
  · rfl

private lemma constantTerm (P : Fin 6 → Fin 6 → Nat → Int)
    (diag : ∀ u, P u u 0 = 1)
    (deg : ∀ u v k, s3Bruhat u v = true → u ≠ v → s3Len v - s3Len u ≤ 2 * k → P u v k = 0)
    (eqn : ∀ u v k, s3Bruhat u v = true → u ≠ v →
      (if k ≤ s3Len v - s3Len u then P u v (s3Len v - s3Len u - k) else 0) - P u v k =
        klDualityRHS u v P k) :
    ∀ u v, s3Bruhat u v = true → P u v 0 = 1 := by
  intro u v hb
  suffices ∀ n : Nat, ∀ x, s3Bruhat x v = true → s3Len v - s3Len x ≤ n → P x v 0 = 1 from
    this _ u hb (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx hn
    by_cases he : x = v
    · subst x; exact diag v
    have := strictLen x v hx he
    omega
  | succ n ih =>
    intro x hx hn
    by_cases he : x = v
    · subst x; exact diag v
    have lt := strictLen x v hx he
    have hr : klDualityRHS x v P 0 = klDualityRHS x v p 0 := by
      apply rhs_congr
      intro z hxz hne hzv
      have := strictLen x z hxz hne
      exact ih z hzv (by omega)
    have top := deg x v (s3Len v - s3Len x) hx he (by omega)
    have hp := eqn x v 0 hx he
    have hq := dual x v 0 hx he
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, top, hr] at hp
    have hd : s3Len v - s3Len x ≠ 0 := by omega
    simp [p, hx, hd] at hq
    omega

end KL338858

open KL338858

theorem OMA.solution : type_of% @OMA.S_mo_338858.main := by
  refine ⟨?_, by decide, ?_, constantTerm, p, ?_, ?_, ?_, dual, ?_, ?_⟩
  · intro W le len extDim mono support y w hlt j
    by_cases h : extDim y w j = 0
    · exact h
    exact False.elim (Nat.not_le_of_gt hlt (mono y w (support y w j h).1))
  · intro u v s k
    match k with
    | 0 => revert u v s; decide
    | 1 => revert u v s; decide
    | 2 => revert u v s; decide
    | 3 => revert u v s; decide
    | 4 => revert u v s; decide
    | n + 5 =>
      intro _ _
      have h : n + 5 ≠ 0 := by omega
      simp only [if_neg h, r_zero _ _ (n + 5) (by omega),
        r_zero _ _ (n + 5 - 1) (by omega)]
      split <;> rfl
  · intro u k
    have reflB : ∀ x : Fin 6, s3Bruhat x x = true := by decide
    simp [p, reflB]
  · intro u v k h
    simp [p, h]
  · intro u v k hb hne hk
    have := strictLen u v hb hne
    have hk0 : k ≠ 0 := by omega
    simp [p, hk0]
  · intro y w j h
    unfold parabolicExtDim at h
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
      obtain ⟨⟨hb, hj⟩, hpar⟩ := cond
      have mono : ∀ a b : Fin 6, s3Bruhat a b = true → s3Len a ≤ s3Len b := by decide
      have := mono y w hb
      exact ⟨hb, by omega⟩
    · exact absurd rfl h
  · intro w hw hlt
    have casesW : w = 2 ∨ w = 4 := by revert w hw hlt; decide
    rcases casesW with rfl | rfl
    · exact ⟨by decide, 1, by decide⟩
    · exact ⟨by decide, 2, by decide⟩
