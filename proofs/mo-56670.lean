import OMAStatements.S_mo_56670

namespace OMA.S_mo_56670

private def side (x : Fin 6) : Prop := x.val < 3

private def separated (G : SimpleGraph (Fin 6)) : Prop :=
  ∀ x y, G.Adj x y → (side x ↔ side y)

private def agree (G H : SimpleGraph (Fin 6)) : Prop :=
  ∀ x y, ¬ side x → ¬ side y → (G.Adj x y ↔ H.Adj x y)

private theorem lc_separated (u : Fin 6) {G : SimpleGraph (Fin 6)}
    (h : separated G) : separated (lc u G) := by
  intro x y hxy
  have h₁ := h x y
  have h₂ := h y x
  have h₃ := h u x
  have h₄ := h u y
  simp only [lc, SimpleGraph.fromRel_adj, Xor] at hxy
  grind

private theorem lc_agree (u : Fin 6) {G H : SimpleGraph (Fin 6)}
    (hg : separated G) (hh : separated H) (h : agree G H) :
    agree (lc u G) (lc u H) := by
  intro x y hx hy
  have h₁ := h x y hx hy
  have h₂ := h y x hy hx
  simp only [lc, SimpleGraph.fromRel_adj, Xor]
  by_cases hu : side u
  · have gx := hg u x
    have gy := hg u y
    have hx' := hh u x
    have hy' := hh u y
    grind
  · have h₃ := h u x hu hx
    have h₄ := h u y hu hy
    grind

private theorem word_invariant (l : List (Fin 6)) {G H : SimpleGraph (Fin 6)}
    (hg : separated G) (hh : separated H) (h : agree G H) :
    separated (word l G) ∧ separated (word l H) ∧ agree (word l G) (word l H) := by
  induction l with
  | nil => exact ⟨hg, hh, h⟩
  | cons u l ih =>
      exact ⟨lc_separated u ih.1, lc_separated u ih.2.1, lc_agree u ih.1 ih.2.1 ih.2.2⟩

private def triangles : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => side x ↔ side y

private theorem triangles_separated : separated triangles := by
  intro x y h
  simp only [triangles, SimpleGraph.fromRel_adj] at h
  grind

private theorem left_agree : agree triangles (lc 0 triangles) := by
  intro x y hx hy
  have h0 : side (0 : Fin 6) := by unfold side; decide
  have h₁ := triangles_separated 0 x
  have h₂ := triangles_separated 0 y
  have h₃ : triangles.Adj y x → triangles.Adj x y := fun h => h.symm
  simp only [lc, SimpleGraph.fromRel_adj, Xor]
  have hne : triangles.Adj x y → x ≠ y := SimpleGraph.Adj.ne
  grind

private theorem triangle_examples :
    triangles.Adj 1 2 ∧ ¬ (lc 0 triangles).Adj 1 2 ∧
    triangles.Adj 4 5 ∧ ¬ (lc 3 triangles).Adj 4 5 := by
  simp [lc, triangles, side, Xor]

end OMA.S_mo_56670

open OMA.S_mo_56670 Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56670.main) := by
  intro allWords
  let a : Orbit triangles := ⟨triangles, [], rfl⟩
  let b : Orbit triangles := ⟨lc 0 triangles, [0], rfl⟩
  let c : Orbit triangles := ⟨lc 3 triangles, [3], rfl⟩
  have h4 : ¬ side (4 : Fin 6) := by unfold side; decide
  have h5 : ¬ side (5 : Fin 6) := by unfold side; decide
  have ha : a.val.Adj 4 5 := triangle_examples.2.2.1
  have hb : b.val.Adj 4 5 := (left_agree 4 5 h4 h5).mp ha
  have hc : ¬ c.val.Adj 4 5 := triangle_examples.2.2.2
  have hab : a ≠ b := by
    intro e
    have h : a.val.Adj 1 2 := triangle_examples.1
    rw [e] at h
    exact triangle_examples.2.1 h
  have hac : a ≠ c := by
    intro e
    exact hc (e ▸ ha)
  have hbc : b ≠ c := by
    intro e
    exact hc (e ▸ hb)
  let p : Equiv.Perm (Orbit triangles) := Equiv.swap a b * Equiv.swap b c
  have hp : Equiv.Perm.sign p = 1 := by
    simp [p, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
  have pa : p a = b := by
    simp [p, Equiv.swap_apply_of_ne_of_ne hab hac]
  have pb : p b = c := by
    simp [p, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  obtain ⟨l, hl⟩ := allWords 6 triangles p hp
  have ea := hl a
  have eb := hl b
  rw [pa] at ea
  rw [pb] at eb
  have hinv := (word_invariant l triangles_separated
    (lc_separated 0 triangles_separated) left_agree).2.2 4 5 h4 h5
  change (word l a.val).Adj 4 5 ↔ (word l b.val).Adj 4 5 at hinv
  rw [ea, eb] at hinv
  exact hc (hinv.mp hb)

