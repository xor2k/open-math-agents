import OMAStatements.S_arxiv_2001_11372

namespace OMA.S_arxiv_2001_11372

open Relation

private def Numbering {α : Type} [PartialOrder α] (s : Finset α) (t : s → ℕ) : Prop :=
  Set.BijOn t Set.univ (Set.Icc 1 s.card) ∧ StrictMono t

private def Move {α : Type} [PartialOrder α] (s : Finset α) (t u : s → ℕ) : Prop :=
  Numbering s u ∧
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ s.card ∧ ∀ c, u c = Equiv.swap i (i + 1) (t c)

section FinitePoset

variable {α : Type} [DecidableEq α] [PartialOrder α]

-- adapted from `OMA.C13R2H1.exists_ext` in proofs/Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R2.H1.lean
omit [DecidableEq α] in
private theorem numbering_exists (s : Finset α) : ∃ t, Numbering s t := by
  let : Fintype (LinearExtension (↥s)) := (inferInstance : Fintype (↥s))
  have hc : Fintype.card (LinearExtension (↥s)) = s.card := Fintype.card_coe s
  let e : LinearExtension (↥s) ≃o Fin s.card := (Fintype.orderIsoFinOfCardEq _ hc).symm
  let t (p : s) : ℕ := (e (toLinearExtension p) : ℕ) + 1
  have ht : Function.Injective t := by
    intro p q h
    change toLinearExtension p = toLinearExtension q
    apply e.injective
    apply Fin.ext
    change t p = t q at h
    dsimp [t] at h
    omega
  refine ⟨t, ⟨?_, ht.injOn, ?_⟩, ?_⟩
  · intro p _
    have hs := (e (toLinearExtension p)).isLt
    change 1 ≤ t p ∧ t p ≤ s.card
    dsimp [t]
    omega
  · intro m hm
    change 1 ≤ m ∧ m ≤ s.card at hm
    refine ⟨(e.symm ⟨m - 1, by omega⟩ : ↥s), Set.mem_univ _, ?_⟩
    change (e (e.symm ⟨m - 1, by omega⟩) : ℕ) + 1 = m
    rw [OrderIso.apply_symm_apply]
    simp only
    omega
  · intro p q hpq
    apply lt_of_le_of_ne _ (fun h => hpq.ne (ht h))
    exact Nat.add_le_add_right (e.monotone (toLinearExtension.monotone hpq.le)) 1

private def into {s : Finset α} {a : α} (c : s.erase a) : s :=
  ⟨c, Finset.mem_of_mem_erase c.property⟩

private def restore {s : Finset α} {a : α} (t : s.erase a → ℕ) (c : s) : ℕ :=
  if h : c.val = a then s.card
  else t ⟨c, Finset.mem_erase.mpr ⟨h, c.property⟩⟩

private theorem restrict_numbering {s : Finset α} {a : s} {t : s → ℕ}
    (ht : Numbering s t) (ha : t a = s.card) :
    Numbering (s.erase a.val) (fun c => t (into c)) := by
  have hcard := Finset.card_erase_add_one a.property
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c _
    change 1 ≤ t (into c) ∧ t (into c) ≤ (s.erase a.val).card
    obtain ⟨hlo, hhi⟩ := ht.1.1 (Set.mem_univ (into c))
    have hne : t (into c) ≠ s.card := by
      intro h
      have he := ht.1.2.1 (Set.mem_univ _) (Set.mem_univ _) (h.trans ha.symm)
      exact (Finset.ne_of_mem_erase c.property) (congrArg Subtype.val he)
    exact ⟨hlo, by omega⟩
  · intro c _ d _ h
    have he : into c = into d := ht.1.2.1 (Set.mem_univ _) (Set.mem_univ _) h
    exact Subtype.ext (congrArg (fun x : s => x.val) he)
  · intro j hj
    change 1 ≤ j ∧ j ≤ (s.erase a.val).card at hj
    obtain ⟨c, _, hc⟩ := ht.1.2.2 (show j ∈ Set.Icc 1 s.card from ⟨hj.1, by omega⟩)
    have hne : c.val ≠ a.val := by
      intro h
      have he : c = a := Subtype.ext h
      rw [he, ha] at hc
      omega
    exact ⟨⟨c, Finset.mem_erase.mpr ⟨hne, c.property⟩⟩, Set.mem_univ _, hc⟩
  · intro c d h
    exact ht.2 (show into c < into d from h)

private theorem restore_numbering {s : Finset α} {a : s} {t : s.erase a.val → ℕ}
    (ht : Numbering (s.erase a.val) t) (ha : ∀ c : s, ¬ a < c) :
    Numbering s (restore t) := by
  have hcard := Finset.card_erase_add_one a.property
  have hlo : 1 ≤ s.card := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c _
    unfold restore
    split
    · exact ⟨hlo, le_rfl⟩
    · rename_i h
      obtain ⟨h₁, h₂⟩ := ht.1.1 (Set.mem_univ ⟨c, Finset.mem_erase.mpr ⟨h, c.property⟩⟩)
      exact ⟨h₁, by omega⟩
  · intro c _ d _ he
    unfold restore at he
    split at he <;> split at he
    · apply Subtype.ext
      exact ‹c.val = a.val›.trans ‹d.val = a.val›.symm
    · have hb := (ht.1.1 (Set.mem_univ ⟨d, Finset.mem_erase.mpr ⟨‹d.val ≠ a.val›, d.property⟩⟩)).2
      omega
    · have hb := (ht.1.1 (Set.mem_univ ⟨c, Finset.mem_erase.mpr ⟨‹c.val ≠ a.val›, c.property⟩⟩)).2
      omega
    · have he' := ht.1.2.1 (Set.mem_univ _) (Set.mem_univ _) he
      exact Subtype.ext (congrArg (fun x : s.erase a.val => x.val) he')
  · intro j hj
    change 1 ≤ j ∧ j ≤ s.card at hj
    by_cases h : j = s.card
    · exact ⟨a, Set.mem_univ _, by simp [restore, h]⟩
    · obtain ⟨c, _, hc⟩ :=
        ht.1.2.2 (show j ∈ Set.Icc 1 (s.erase a.val).card from ⟨hj.1, by omega⟩)
      exact ⟨into c, Set.mem_univ _, by simpa [restore, into, Finset.ne_of_mem_erase c.property] using hc⟩
  · intro c d hcd
    unfold restore
    split
    · rename_i h
      exact (ha d (show a < d from (Subtype.ext h : c = a) ▸ hcd)).elim
    · split
      · have hb := (ht.1.1 (Set.mem_univ ⟨c, Finset.mem_erase.mpr ⟨‹c.val ≠ a.val›, c.property⟩⟩)).2
        omega
      · exact ht.2 hcd

omit [PartialOrder α] in
private theorem restore_restrict {s : Finset α} {a : s} {t : s → ℕ}
    (ha : t a = s.card) :
    restore (a := a.val) (fun c => t (into c)) = t := by
  funext c
  unfold restore
  split
  · rename_i h
    rw [show c = a from Subtype.ext h, ha]
  · rfl

private theorem restore_moves {s : Finset α} {a : s} (ha : ∀ c : s, ¬ a < c)
    {t u : s.erase a.val → ℕ} (h : ReflTransGen (Move (s.erase a.val)) t u) :
    ReflTransGen (Move s) (restore t) (restore u) := by
  apply ReflTransGen.lift (restore (s := s) (a := a.val)) _ _ _ h
  intro f g hfg
  obtain ⟨hg, i, hi, hi', hswap⟩ := hfg
  have hcard := Finset.card_erase_add_one a.property
  refine ⟨restore_numbering hg ha, i, hi, by omega, ?_⟩
  intro c
  unfold restore
  split
  · exact (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm
  · exact hswap _

omit [DecidableEq α] in
private theorem top_maximal {s : Finset α} {a : s} {t : s → ℕ}
    (ht : Numbering s t) (ha : t a = s.card) (c : s) : ¬ a < c := by
  intro h
  have hlt := ht.2 h
  have hle := (ht.1.1 (Set.mem_univ c)).2
  omega

omit [DecidableEq α] in
private theorem swap_numbering {s : Finset α} {t : s → ℕ} {i : ℕ}
    (ht : Numbering s t) (hi : 1 ≤ i) (hi' : i + 1 ≤ s.card)
    (hpair : ∀ c d : s, c < d → t c = i → t d ≠ i + 1) :
    Numbering s (fun c => Equiv.swap i (i + 1) (t c)) := by
  have hmaps : Set.MapsTo (Equiv.swap i (i + 1)) (Set.Icc 1 s.card) (Set.Icc 1 s.card) := by
    intro j hj
    change 1 ≤ j ∧ j ≤ s.card at hj
    change 1 ≤ Equiv.swap i (i + 1) j ∧ Equiv.swap i (i + 1) j ≤ s.card
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hbij : Set.BijOn (Equiv.swap i (i + 1)) (Set.Icc 1 s.card) (Set.Icc 1 s.card) := by
    refine ⟨hmaps, (Equiv.swap i (i + 1)).injective.injOn, ?_⟩
    intro j hj
    exact ⟨_, hmaps hj, Equiv.swap_apply_self _ _ _⟩
  refine ⟨hbij.comp ht.1, ?_⟩
  intro c d hcd
  have hlt := ht.2 hcd
  change Equiv.swap i (i + 1) (t c) < Equiv.swap i (i + 1) (t d)
  simp only [Equiv.swap_apply_def]
  split_ifs <;> first | exact (hpair c d hcd ‹t c = i› ‹t d = i + 1›).elim | omega

private theorem numbering_connected (s : Finset α) (t u : s → ℕ)
    (ht : Numbering s t) (hu : Numbering s u) : ReflTransGen (Move s) t u := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hs : s.Nonempty
    swap
    · have he : t = u := by
        funext c
        exact (hs ⟨c.val, c.property⟩).elim
      exact he ▸ ReflTransGen.refl
    have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
    obtain ⟨a, _, ha⟩ := ht.1.2.2 (show s.card ∈ Set.Icc 1 s.card from ⟨hpos, le_rfl⟩)
    obtain ⟨b, _, hb⟩ := hu.1.2.2 (show s.card ∈ Set.Icc 1 s.card from ⟨hpos, le_rfl⟩)
    -- Numberings with the same last cell are connected by moves on the smaller poset.
    have agree (c : s) (f g : s → ℕ) (hf : Numbering s f) (hg : Numbering s g)
        (hfc : f c = s.card) (hgc : g c = s.card) : ReflTransGen (Move s) f g := by
      have hsmall := Finset.card_erase_lt_of_mem c.property
      have h := ih (s.erase c.val).card (by omega) (s.erase c.val) _ _ (restrict_numbering hf hfc)
        (restrict_numbering hg hgc) rfl
      simpa only [restore_restrict hfc, restore_restrict hgc] using
        restore_moves (top_maximal hf hfc) h
    by_cases hab : a = b
    · exact agree a t u ht hu ha (hab.symm ▸ hb)
    have hne : b.val ≠ a.val := fun he => hab (Subtype.ext he.symm)
    let b' : s.erase a.val := ⟨b, Finset.mem_erase.mpr ⟨hne, b.property⟩⟩
    have hbmax := top_maximal hu hb
    have hb'max (c : s.erase a.val) : ¬ b' < c := fun h => hbmax (into c) h
    -- Choose a numbering with the two prescribed maximal cells in the last two positions.
    obtain ⟨z, hz⟩ := numbering_exists ((s.erase a.val).erase b'.val)
    let k := (s.erase a.val).card
    have hk : k + 1 = s.card := Finset.card_erase_add_one a.property
    have hkpos : 1 ≤ k := Finset.card_pos.mpr ⟨b'.val, b'.property⟩
    let v : s → ℕ := restore (a := a.val) (restore (a := b'.val) z)
    have hv : Numbering s v := restore_numbering (restore_numbering hz hb'max) (top_maximal ht ha)
    have hva : v a = s.card := by simp [v, restore]
    have hvb : v b = k := by simp [v, restore, hne, b', k]
    let w (c : s) := Equiv.swap k (k + 1) (v c)
    have hw : Numbering s w := by
      apply swap_numbering hv hkpos hk.le
      intro c d hcd hc _
      have hcb := hv.1.2.1 (Set.mem_univ c) (Set.mem_univ b) (hc.trans hvb.symm)
      exact hbmax d (hcb ▸ hcd)
    have hwb : w b = s.card := by simp [w, hvb, hk]
    have hvw : Move s v w := ⟨hw, k, hkpos, hk.le, fun _ => rfl⟩
    exact ((agree a t v ht hv ha hva).tail hvw).trans (agree b w u hw hu hwb hb)

end FinitePoset

private theorem numbering_iff_standard (lam mu : YoungDiagram) (t : skewCells lam mu → ℕ) :
    Numbering (skewCells lam mu) t ↔ IsStandard lam mu t := by
  constructor
  · intro ⟨hbij, hmono⟩
    refine ⟨hbij, ?_, ?_⟩
    · intro c d hr hc
      apply hmono
      exact lt_of_le_of_ne (show c.val ≤ d.val from ⟨hr.le, hc.le⟩)
        (fun h => hc.ne (congrArg (fun x => x.val.2) h))
    · intro c d hc hr
      apply hmono
      exact lt_of_le_of_ne (show c.val ≤ d.val from ⟨hr.le, hc.le⟩)
        (fun h => hr.ne (congrArg (fun x => x.val.1) h))
  · intro ⟨hbij, hrow, hcol⟩
    refine ⟨hbij, ?_⟩
    intro c d hcd
    have hle : c.val ≤ d.val := le_of_lt hcd
    obtain ⟨hr, hc⟩ := hle
    rcases hr.eq_or_lt with hr | hr
    · apply hrow c d hr
      exact lt_of_le_of_ne hc (fun he => hcd.ne (Subtype.ext (Prod.ext hr he)))
    rcases hc.eq_or_lt with hc | hc
    · exact hcol c d hc hr
    -- The up-right corner of the rectangle between the two cells is in the skew shape.
    have hmid : (c.val.1, d.val.2) ∈ skewCells lam mu := by
      apply Finset.mem_sdiff.mpr
      have hcmu := (Finset.mem_sdiff.mp c.property).2
      have hdlam := (Finset.mem_sdiff.mp d.property).1
      exact ⟨lam.up_left_mem hr.le le_rfl hdlam,
        fun h => hcmu (mu.up_left_mem le_rfl hc.le h)⟩
    let m : skewCells lam mu := ⟨(c.val.1, d.val.2), hmid⟩
    exact (hrow c m rfl hc).trans (hcol m d rfl hr)

end OMA.S_arxiv_2001_11372

open OMA.S_arxiv_2001_11372 Relation

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_11372.main := by
  intro lam mu _ t u ht hu
  have h := numbering_connected (skewCells lam mu) t u
    ((numbering_iff_standard lam mu t).mpr ht) ((numbering_iff_standard lam mu u).mpr hu)
  apply ReflTransGen.mono _ _ _ h
  intro f g hfg
  exact ⟨(numbering_iff_standard lam mu g).mp hfg.1, hfg.2⟩
