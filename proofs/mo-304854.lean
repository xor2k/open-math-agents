import OMAStatements.S_mo_304854

open OMA.S_mo_304854

namespace GapHelpers

private lemma chain {A B C : Set ℕ} (h : AlmostSubset A B) (k : AlmostSubset B C) :
    AlmostSubset A C := by
  unfold AlmostSubset at *
  apply (h.union k).subset
  intro n hn
  by_cases hnB : n ∈ B
  · exact Or.inr ⟨hnB, hn.2⟩
  · exact Or.inl ⟨hn.1, hnB⟩

end GapHelpers

theorem OMA.solution : type_of% @OMA.S_mo_304854.main := by
  constructor
  · intro I' I J' J _ _ _ _ A B f g hf hg h
    obtain ⟨ha, hb, hab⟩ := h
    refine ⟨⟨fun i k hik => ha _ _ (f.strictMono hik),
      fun j l hjl => hb _ _ (g.strictMono hjl), fun i j => hab (f i) (g j)⟩, ?_⟩
    constructor
    · rintro ⟨C, hA, hB⟩
      exact ⟨C, fun i => hA (f i), fun j => hB (g j)⟩
    · rintro ⟨C, hA, hB⟩
      refine ⟨C, ?_, ?_⟩
      · intro i
        obtain ⟨k, hk⟩ := hf i
        rcases hk.lt_or_eq with hlt | heq
        · exact GapHelpers.chain (ha _ _ hlt).1 (hA k)
        · rw [heq]
          exact hA k
      · intro j
        obtain ⟨l, hl⟩ := hg j
        rcases hl.lt_or_eq with hlt | heq
        · exact GapHelpers.chain (hB l) (hb _ _ hlt).1
        · rw [heq]
          exact hB l
  · rintro I₀ I J _ _ _ ⟨e⟩ h₀
    have impossible (A : I → Set ℕ) (B : J → Set ℕ) (h : IsPreGap A B) : False :=
      h₀ ⟨A ∘ e, B, fun i k hik => h.1 _ _ (e.strictMono hik),
        h.2.1, fun i j => h.2.2 (e i) j⟩
    constructor
    · rintro ⟨A, B, h⟩
      exact impossible A B h
    · exact fun A B h => (impossible A B h).elim
