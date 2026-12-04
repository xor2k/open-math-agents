import OMAStatements.S_mo_177746

open OMA.S_mo_177746

theorem OMA.solution : type_of% @OMA.S_mo_177746.main := by
  classical
  intro k n r l hanti hpos hsize hnr v P
  let first (i : Fin r) : Cell l := ⟨i, ⟨0, hpos i⟩⟩
  let f (i : Fin r) : Quotient P.val := Quotient.mk P.val (first i)
  have hc : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra h
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact h ⟨i, j, hij, hne⟩
    have hcard := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin, P.property.1] at hcard
    exact (Nat.not_le_of_lt hnr) hcard
  obtain ⟨i, j, hij, hne⟩ := hc
  let x := first i
  let y := first j
  have hxy : x ≠ y := by
    intro h
    exact hne (congrArg Sigma.fst h)
  have hrel : P.val.r x y := Quotient.exact hij
  let s := Equiv.swap x y
  have hscol : s ∈ col (l := l) := by
    change ∀ z, (s z).2.val = z.2.val
    intro z
    by_cases hz : z = x
    · subst z
      rw [show s x = y from Equiv.swap_apply_left x y]
    by_cases hz' : z = y
    · subst z
      rw [show s y = x from Equiv.swap_apply_right x y]
    rw [show s z = z from Equiv.swap_apply_of_ne_of_ne hz hz']
  have hs (z : Cell l) : P.val.r (s z) z := by
    by_cases hz : z = x
    · subst z
      simpa only [s, Equiv.swap_apply_left] using P.val.symm hrel
    by_cases hz' : z = y
    · subst z
      simpa only [s, Equiv.swap_apply_right] using hrel
    rw [show s z = z from Equiv.swap_apply_of_ne_of_ne hz hz']
  have hpull (g : Equiv.Perm (Cell l)) : pull P (s * g) = pull P g := by
    apply Subtype.ext
    apply Setoid.ext
    intro z w
    change P.val.r (s (g z)) (s (g w)) ↔ P.val.r (g z) (g w)
    exact ⟨fun h => P.val.trans (P.val.symm (hs (g z))) (P.val.trans h (hs (g w))),
      fun h => P.val.trans (hs (g z)) (P.val.trans h (P.val.symm (hs (g w))))⟩
  let t : col (l := l) := ⟨s, hscol⟩
  let F (c : col (l := l)) : ℂ :=
    ∑ a : row (l := l), (c.val.sign : ℤ) * v (pull P (c.val * a.val))
  have hF (c : col (l := l)) : F (t * c) = - F c := by
    dsimp only [F]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    change ((↑((s * c.val).sign) : ℤ) : ℂ) * v (pull P ((s * c.val) * a.val)) =
      - (((↑(c.val.sign) : ℤ) : ℂ) * v (pull P (c.val * a.val)))
    have hsign : (↑((s * c.val).sign) : ℤ) = - (↑(c.val.sign) : ℤ) := by
      simp [s, map_mul, Equiv.Perm.sign_swap hxy]
    rw [mul_assoc, hpull, hsign, Int.cast_neg, neg_mul]
  have hsum : (∑ c : col (l := l), F (t * c)) = ∑ c : col (l := l), F c :=
    Equiv.sum_comp (Equiv.mulLeft t) F
  simp only [hF, Finset.sum_neg_distrib] at hsum
  change (∑ c : col (l := l), F c) = 0
  linear_combination -(1 / 2 : ℂ) * hsum
