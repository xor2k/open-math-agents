import OMAStatements.S_mo_323735

open OMA.S_mo_323735

private lemma stages_iff_embedding {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (f : Fin m → Fin n) : Embeds p h f ↔ ∀ i, stageOK p h f i := by
  constructor
  · intro hf i
    refine ⟨hf.2.1 i, ?_, ?_⟩
    · intro j hji he
      exact (ne_of_lt hji) (hf.1 he)
    · intro j _ key
      exact ⟨hf.2.2 j i key, hf.2.2 i j key⟩
  · intro hs
    refine ⟨?_, fun i => (hs i).1, ?_⟩
    · intro i j he
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact False.elim ((hs j).2.1 i hlt he)
      · exact heq
      · exact False.elim ((hs i).2.1 j hgt he.symm)
    · intro i j key
      rcases le_total i j with hij | hji
      · exact ((hs j).2.2 i hij key).1
      · exact ((hs i).2.2 j hji key).2

private lemma embedding_mem_pool {m n k : ℕ} {p : LogGraph m k} {h : LogGraph n k}
    {f : Fin m → Fin n} (hf : Embeds p h f) (i : Fin m) (s : Probe m k)
    (hs : justified p i s) : f i ∈ pool p h f i s := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hf.2.1 i, ?_⟩
  cases s with
  | tagOnly => trivial
  | loopAt key => exact lt_of_lt_of_le hs (hf.2.2 i i key)
  | fromEarlier j key => exact lt_of_lt_of_le hs.2 (hf.2.2 j i key)
  | toEarlier j key => exact lt_of_lt_of_le hs.2 (hf.2.2 i j key)

private lemma traces_disjoint_of_ne {m n d : ℕ} {pick : Picker m n d}
    (hc : Causal pick) {f g : Fin m → Fin n} (hne : f ≠ g) :
    Disjoint (traces pick f) (traces pick g) := by
  apply Finset.disjoint_left.mpr
  intro z hzf hzg
  have hf (i : Fin m) : pick f i (z i) = some (f i) := by
    simpa only [tickets, Finset.mem_filter, Finset.mem_univ, true_and]
      using Fintype.mem_piFinset.mp hzf i
  have hg (i : Fin m) : pick g i (z i) = some (g i) := by
    simpa only [tickets, Finset.mem_filter, Finset.mem_univ, true_and]
      using Fintype.mem_piFinset.mp hzg i
  apply hne
  funext i
  have agree : ∀ a : ℕ, ∀ j : Fin m, j.val = a → f j = g j := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro j hj
      have hp := hc f g j (fun l hl => ih l.val (hj ▸ hl) l rfl) (z j)
      exact Option.some.inj ((hf j).symm.trans (hp.trans (hg j)))
  exact agree i.val i rfl

theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  classical
  intro m n k d p h select pick cap hc hj huniform hcap
  have hcount : ∀ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d ^ m := by
    intro f hf
    have he : Embeds p h f := (Finset.mem_filter.mp hf).2
    rw [traces, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ _i : Fin m, d := by
        apply Finset.prod_congr rfl
        intro i _
        exact huniform f i (f i) (embedding_mem_pool he i (select f i) (hj f i))
      _ = d ^ m := by simp
  have hsum : (∑ f ∈ embeddings p h,
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
      (embeddings p h).card * d ^ m := by
    calc
      _ = ∑ _f ∈ embeddings p h, d ^ m := Finset.sum_congr rfl hcount
      _ = _ := by simp
  refine ⟨stages_iff_embedding p h, hcount, hsum, ?_⟩
  have hdisjoint : (↑(embeddings p h) : Set (Fin m → Fin n)).PairwiseDisjoint
      (traces pick) := by
    intro f _ g _ hne
    exact traces_disjoint_of_ne hc hne
  rw [← hsum, Finset.card_biUnion hdisjoint, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro f _
  apply Nat.mul_le_mul_left
  exact Finset.prod_le_prod' (fun i _ => hcap f i)
