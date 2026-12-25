import OMAStatements.S_mo_251446

/-!
Source: https://mathoverflow.net/questions/251446
Credit: @Student, @Kay0k1

Proof of discrete linear connectedness of strongly stable monomial sets to
lex-segments via single-element swaps.

Scope caveat: Formalizes the combinatorial Borel-fixed connectedness mechanism
in a single homogeneous degree d. Does not formalize flat degenerations to
generic initial ideals or rational connectedness of components of Hilb(P^n).
-/

open OMA.S_mo_251446

private lemma lexLt_irrefl {n d : ℕ} (a : Mono n d) : ¬ lexLt a a := by
  rintro ⟨k, _, hlt⟩
  exact lt_irrefl _ hlt

private lemma lexLt_trans {n d : ℕ} {a b c : Mono n d}
    (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  obtain ⟨k₁, heq₁, hlt₁⟩ := hab
  obtain ⟨k₂, heq₂, hlt₂⟩ := hbc
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · refine ⟨k₁, fun m hm => (heq₁ m hm).trans (heq₂ m (lt_trans hm h)), ?_⟩
    rwa [← heq₂ k₁ h]
  · refine ⟨k₁, fun m hm => (heq₁ m hm).trans (heq₂ m hm), lt_trans hlt₁ hlt₂⟩
  · refine ⟨k₂, fun m hm => (heq₁ m (lt_trans hm h)).trans (heq₂ m hm), ?_⟩
    rwa [heq₁ k₂ h]

private lemma lexLt_asymm {n d : ℕ} {a b : Mono n d} (h : lexLt a b) : ¬ lexLt b a :=
  fun h' => lexLt_irrefl a (lexLt_trans h h')

private lemma lexLt_total {n d : ℕ} (a b : Mono n d) (hne : a ≠ b) :
    lexLt a b ∨ lexLt b a := by
  classical
  have hex : ∃ k : Fin n, a.val k ≠ b.val k := by
    by_contra hall
    push Not at hall
    exact hne (Subtype.ext (funext hall))
  let k := Fin.find (fun m => a.val m ≠ b.val m) hex
  have hk_ne : a.val k ≠ b.val k := Fin.find_spec hex
  have hk_min : ∀ m : Fin n, m < k → a.val m = b.val m := by
    intro m hm
    by_contra h
    exact Fin.find_min hex hm h
  rcases lt_or_gt_of_ne hk_ne with h | h
  · left; exact ⟨k, hk_min, h⟩
  · right; exact ⟨k, fun m hm => (hk_min m hm).symm, h⟩

private lemma raiseMove_lexLt {n d : ℕ} (e : Mono n d) (i j : Fin n)
    (hij : i < j) (hj : 0 < e.val j) :
    lexLt e (raiseMove e i j hij hj) := by
  refine ⟨i, ?_, ?_⟩
  · intro m hm
    have hmi : m ≠ i := ne_of_lt hm
    have hmj : m ≠ j := ne_of_lt (lt_trans hm hij)
    simp [raiseMove, hmi, hmj]
  · simp [raiseMove]

private lemma lexSegment_stronglyStable {n d : ℕ} (L : Finset (Mono n d))
    (hL : IsLexSegment L) : StronglyStable L := by
  intro e he i j hij hj
  exact hL e he (raiseMove e i j hij hj) (raiseMove_lexLt e i j hij hj)

private lemma exists_lexMin {n d : ℕ} (S : Finset (Mono n d)) (hne : S.Nonempty) :
    ∃ e ∈ S, ∀ x ∈ S, x = e ∨ lexLt e x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hS
      by_cases hma : a = m
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · left; exact hma
          · exact hmin x hxS⟩
      · rcases lexLt_total a m hma with hlt | hgt
        · refine ⟨a, Finset.mem_insert_self a S, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · left; rfl
          · rcases hmin x hxS with rfl | hmx
            · right; exact hlt
            · right; exact lexLt_trans hlt hmx
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · right; exact hgt
          · exact hmin x hxS
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩

private lemma exists_lexMax {n d : ℕ} (S : Finset (Mono n d)) (hne : S.Nonempty) :
    ∃ e ∈ S, ∀ x ∈ S, x = e ∨ lexLt x e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hS
      by_cases hma : a = m
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · left; exact hma
          · exact hmax x hxS⟩
      · rcases lexLt_total a m hma with hlt | hgt
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · right; exact hlt
          · exact hmax x hxS
        · refine ⟨a, Finset.mem_insert_self a S, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · left; rfl
          · rcases hmax x hxS with rfl | hmx
            · right; exact hgt
            · right; exact lexLt_trans hmx hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => Or.inl (Finset.mem_singleton.mp hx)⟩

private lemma connected_to_lex {n d : ℕ} (S L : Finset (Mono n d))
    (hS : StronglyStable S) (hL : IsLexSegment L) (hcard : S.card = L.card) :
    Connected S L := by
  classical
  suffices h : ∀ k : ℕ, ∀ S : Finset (Mono n d),
      StronglyStable S → S.card = L.card → (L \ S).card = k → Connected S L by
    exact h (L \ S).card S hS hcard rfl
  intro k
  induction k with
  | zero =>
    intro S hS hcard hdiff
    have hsub : L ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
    have heq : S = L := (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
    subst heq
    exact Connected.refl S hS
  | succ k ih =>
    intro S hS hcard hdiff
    have hLS_ne : (L \ S).Nonempty := Finset.card_pos.mp (by omega)
    have hSL_ne : (S \ L).Nonempty := by
      have : (S \ L).card = (L \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S L
        have h2 := Finset.card_sdiff_add_card_inter L S
        rw [Finset.inter_comm] at h2
        omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨e, he_in, he_min⟩ := exists_lexMin S (hSL_ne.mono Finset.sdiff_subset)
    have he_S : e ∈ S := he_in
    have he_notL : e ∉ L := by
      intro heL
      obtain ⟨x, hx⟩ := hSL_ne
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hx_notL : x ∉ L := (Finset.mem_sdiff.mp hx).2
      rcases he_min x hxS with rfl | hlt
      · exact hx_notL heL
      · exact hx_notL (hL e heL x hlt)
    obtain ⟨e', he'_in, he'_max⟩ := exists_lexMax (L \ S) hLS_ne
    have he'_L : e' ∈ L := (Finset.mem_sdiff.mp he'_in).1
    have he'_notS : e' ∉ S := (Finset.mem_sdiff.mp he'_in).2
    let T : Finset (Mono n d) := insert e' (S.erase e)
    have hT_ss : StronglyStable T := by
      intro x hx i j hij hj
      let y := raiseMove x i j hij hj
      have hxy : lexLt x y := raiseMove_lexLt x i j hij hj
      rcases Finset.mem_insert.mp hx with hx_eq | hx_erase
      · -- x = e' ∈ L
        have hy_L : y ∈ L := hL e' he'_L y (hx_eq ▸ hxy)
        have hy_ne_e : y ≠ e := by
          intro hye
          rw [hye] at hy_L
          exact he_notL hy_L
        have hy_S : y ∈ S := by
          by_contra hy_notS
          have hy_diff : y ∈ L \ S := Finset.mem_sdiff.mpr ⟨hy_L, hy_notS⟩
          rcases he'_max y hy_diff with hye' | hlt
          · rw [hx_eq, hye'] at hxy
            exact lexLt_irrefl _ hxy
          · rw [hx_eq] at hxy
            exact lexLt_asymm hxy hlt
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne_e, hy_S⟩)
      · -- x ∈ S.erase e
        have hx_S : x ∈ S := (Finset.mem_erase.mp hx_erase).2
        have hy_S : y ∈ S := hS x hx_S i j hij hj
        have hy_ne_e : y ≠ e := by
          intro hye
          rw [hye] at hxy
          rcases he_min x hx_S with rfl | hlt
          · exact lexLt_irrefl _ hxy
          · exact lexLt_asymm hxy hlt
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne_e, hy_S⟩)
    have hswap : SingleSwap S T := ⟨e, he_S, e', he'_notS, rfl⟩
    have hT_card : T.card = L.card := by
      have hnot_er : e' ∉ S.erase e := fun h => he'_notS (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem he_S]
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨e, he_S⟩
      omega
    have hT_diff : L \ T = (L \ S).erase e' := by
      ext z
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      constructor
      · intro ⟨hzL, hzne', hze⟩
        exact ⟨hzne', hzL, fun hzS => hze (fun h => by subst h; exact he_notL hzL) hzS⟩
      · intro ⟨hzne', hzL, hznotS⟩
        exact ⟨hzL, hzne', fun _ hzS => hznotS hzS⟩
    have hT_diff_card : (L \ T).card = k := by
      rw [hT_diff, Finset.card_erase_of_mem he'_in]
      omega
    exact Connected.step hS hT_ss hswap (ih T hT_ss hT_card hT_diff_card)

private lemma mono_finite (n d : ℕ) : Finite (Mono n d) := by
  refine Finite.of_injective
    (fun x : Mono n d => fun i : Fin n => (⟨x.val i, by
      have hle : x.val i ≤ ∑ j : Fin n, x.val j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [x.property] at hle
      omega⟩ : Fin (d + 1))) ?_
  intro x y hxy
  apply Subtype.ext
  funext i
  have := congr_arg (fun f : Fin n → Fin (d + 1) => (f i).val) hxy
  simpa using this

private lemma exists_lexSegment_card {n d : ℕ} [Fintype (Mono n d)] (k : ℕ)
    (hk : k ≤ Fintype.card (Mono n d)) :
    ∃ L : Finset (Mono n d), IsLexSegment L ∧ L.card = k := by
  classical
  induction k with
  | zero => exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  | succ k ih =>
    obtain ⟨L, hL, hcard⟩ := ih (by omega)
    have hcompl_ne : (Lᶜ : Finset (Mono n d)).Nonempty := by
      have : (Lᶜ : Finset (Mono n d)).card = Fintype.card (Mono n d) - L.card :=
        Finset.card_compl L
      exact Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := exists_lexMax Lᶜ hcompl_ne
    have hm_notL : m ∉ L := Finset.mem_compl.mp hm
    refine ⟨insert m L, ?_, by rw [Finset.card_insert_of_notMem hm_notL, hcard]⟩
    intro x hx y hxy
    rcases Finset.mem_insert.mp hx with rfl | hxL
    · by_contra hy_not
      have hy_notL : y ∉ L := fun h => hy_not (Finset.mem_insert_of_mem h)
      have hy_c : y ∈ Lᶜ := Finset.mem_compl.mpr hy_notL
      rcases hmax y hy_c with rfl | hlt
      · exact lexLt_irrefl _ hxy
      · exact lexLt_asymm hxy hlt
    · exact Finset.mem_insert_of_mem (hL x hxL y hxy)

theorem OMA.solution : type_of% @OMA.S_mo_251446.main := by
  refine ⟨@lexSegment_stronglyStable, @connected_to_lex, ?_⟩
  intro n d S T hS hT hcard
  haveI : Fintype (Mono n d) := @Fintype.ofFinite _ (mono_finite n d)
  have hle : S.card ≤ Fintype.card (Mono n d) := Finset.card_le_univ S
  obtain ⟨L, hL, hLcard⟩ := exists_lexSegment_card S.card hle
  exact ⟨L, hL, connected_to_lex S L hS hL hLcard.symm,
    connected_to_lex T L hT hL (hcard.symm.trans hLcard.symm)⟩
