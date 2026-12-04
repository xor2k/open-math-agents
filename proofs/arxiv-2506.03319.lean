import OMAStatements.S_arxiv_2506_03319
open OMA.S_arxiv_2506_03319

lemma oma_tj_reverse {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S T : Finset V} (h : Relation.ReflTransGen (tjStep G) S T) :
    Relation.ReflTransGen (tjStep G) T S := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    apply ih.head
    obtain ⟨hS, hT, v, hv, w, hw, rfl⟩ := hstep
    refine ⟨hT, hS, w, Finset.mem_insert_self _ _, v, ?_, ?_⟩
    · simp [Finset.mem_insert, Ne.symm (show w ≠ v from fun h => hw (h.symm ▸ hv))]
    · rw [Finset.erase_insert (fun h => hw (Finset.mem_of_mem_erase h)),
        Finset.insert_erase hv]

lemma oma_tj_to_pool {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (B S : Finset V) (hB : G.IsIndepSet (B : Set V))
    (hS : G.IsIndepSet (S : Set V)) (hcard : S.card = B.card)
    (hunique : ∀ w ∈ B, ∀ a ∈ S, ∀ b ∈ S, G.Adj w a → G.Adj w b → a = b) :
    Relation.ReflTransGen (tjStep G) S B := by
  have no_adj (w x : V) (hw : w ∈ B) (hx : x ∈ B) (h : G.Adj w x) : False :=
    hB hw hx (G.ne_of_adj h) h
  have go (n : ℕ) (S : Finset V) (hn : (S \ B).card = n)
      (hS : G.IsIndepSet (S : Set V)) (hcard : S.card = B.card)
      (hunique : ∀ w ∈ B, ∀ a ∈ S, ∀ b ∈ S, G.Adj w a → G.Adj w b → a = b) :
      Relation.ReflTransGen (tjStep G) S B := by
    induction n using Nat.strong_induction_on generalizing S with
    | h n ih =>
      by_cases hsub : S ⊆ B
      · have heq : S = B := Finset.eq_of_subset_of_card_le hsub hcard.ge
        subst S
        exact .refl
      have hBsub : ¬ B ⊆ S := by
        intro hsub'
        have heq : B = S := Finset.eq_of_subset_of_card_le hsub' hcard.le
        exact hsub heq.symm.le
      obtain ⟨w, hwB, hwS⟩ := Finset.not_subset.mp hBsub
      have hmove : ∃ v ∈ S, v ∉ B ∧ ∀ x ∈ S.erase v, ¬ G.Adj w x := by
        by_cases hneighbor : ∃ v ∈ S, G.Adj w v
        · obtain ⟨v, hv, hadj⟩ := hneighbor
          refine ⟨v, hv, fun hvB => no_adj w v hwB hvB hadj, ?_⟩
          intro x hx hwx
          exact (Finset.mem_erase.mp hx).1
            (hunique w hwB x (Finset.mem_of_mem_erase hx) v hv hwx hadj)
        · obtain ⟨v, hv, hvB⟩ := Finset.not_subset.mp hsub
          exact ⟨v, hv, hvB, fun x hx h => hneighbor ⟨x, Finset.mem_of_mem_erase hx, h⟩⟩
      obtain ⟨v, hvS, hvB, hclear⟩ := hmove
      let T := insert w (S.erase v)
      have hT : G.IsIndepSet (T : Set V) := by
        intro a ha b hb hab hadj
        change a ∈ T at ha
        change b ∈ T at hb
        rcases Finset.mem_insert.mp ha with haw | ha'
        · rcases Finset.mem_insert.mp hb with hbw | hb'
          · exact hab (haw.trans hbw.symm)
          · exact hclear b hb' (haw ▸ hadj)
        · rcases Finset.mem_insert.mp hb with hbw | hb'
          · exact hclear a ha' (hbw ▸ hadj.symm)
          · exact hS (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb') hab hadj
      have hTcard : T.card = B.card := by
        rw [Finset.card_insert_of_notMem (fun h => hwS (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hvS]
        have hc : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
        omega
      have hdiff : T \ B = (S \ B).erase v := by
        ext x
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxv, hxS⟩, hxB⟩
          · exact (hxB hwB).elim
          · exact ⟨hxv, hxS, hxB⟩
        · rintro ⟨hxv, hxS, hxB⟩
          exact ⟨Or.inr ⟨hxv, hxS⟩, hxB⟩
      have hlt : (T \ B).card < n := by
        rw [hdiff, ← hn]
        exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hvS, hvB⟩)
      have hadj_mem (u x : V) (hu : u ∈ B) (hx : x ∈ T) (hux : G.Adj u x) :
          x ∈ S := by
        rcases Finset.mem_insert.mp hx with hxw | hx'
        · exact (no_adj u w hu hwB (hxw ▸ hux)).elim
        · exact Finset.mem_of_mem_erase hx'
      apply Relation.ReflTransGen.head (b := T) ⟨hS, hT, v, hvS, w, hwS, rfl⟩
      apply ih _ hlt T rfl hT hTcard
      intro u hu a ha b hb hua hub
      exact hunique u hu a (hadj_mem u a hu ha hua) b (hadj_mem u b hu hb hub) hua hub
  exact go _ S rfl hS hcard hunique

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03319.main := by
  intro V _ _ G _ Is It k c hIs hIt hIsCard hItCard hcolor hsize
  by_cases hk : k = 0
  · have hs : Is = ∅ := Finset.card_eq_zero.mp (hIsCard.trans hk)
    have ht : It = ∅ := Finset.card_eq_zero.mp (hItCard.trans hk)
    rw [hs, ht]
  obtain ⟨color⟩ := hcolor
  obtain ⟨x, _⟩ := Finset.card_pos.mp (hIsCard ▸ Nat.pos_of_ne_zero hk : 0 < Is.card)
  let X := Is ∪ It
  have hsize' : (Finset.univ : Finset (Fin c)).card * k ≤ (C1 G X).card := by
    simpa [X] using hsize
  obtain ⟨i, _, hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := fun v => color v) (fun _ _ => Finset.mem_univ _)
    ⟨color x, Finset.mem_univ _⟩ hsize'
  obtain ⟨B, hBsub, hBCard⟩ := Finset.exists_subset_card_eq hi
  have hB : G.IsIndepSet (B : Set V) := by
    intro a ha b hb _ hab
    have hca := (Finset.mem_filter.mp (hBsub ha)).2
    have hcb := (Finset.mem_filter.mp (hBsub hb)).2
    exact color.valid hab (hca.trans hcb.symm)
  have hunique (w : V) (hw : w ∈ B) (a b : V) (ha : a ∈ X) (hb : b ∈ X)
      (hwa : G.Adj w a) (hwb : G.Adj w b) : a = b := by
    have hwC := (Finset.mem_filter.mp (hBsub hw)).1
    obtain ⟨Y, hY, hwY⟩ := Finset.mem_biUnion.mp hwC
    have hYCard := (Finset.mem_filter.mp hY).2
    have hfilter := (Finset.mem_filter.mp hwY).2.2
    have haY : a ∈ Y := hfilter ▸ Finset.mem_filter.mpr ⟨ha, hwa⟩
    have hbY : b ∈ Y := hfilter ▸ Finset.mem_filter.mpr ⟨hb, hwb⟩
    exact Finset.card_le_one.mp hYCard a haY b hbY
  have hs : Relation.ReflTransGen (tjStep G) Is B :=
    oma_tj_to_pool G B Is hB hIs (hIsCard.trans hBCard.symm)
      (fun w hw a ha b hb => hunique w hw a b
        (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb))
  have ht : Relation.ReflTransGen (tjStep G) It B :=
    oma_tj_to_pool G B It hB hIt (hItCard.trans hBCard.symm)
      (fun w hw a ha b hb => hunique w hw a b
        (Finset.mem_union_right _ ha) (Finset.mem_union_right _ hb))
  exact hs.trans (oma_tj_reverse ht)
