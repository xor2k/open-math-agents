import OMAStatements.S_mo_241766

open OMA.S_mo_241766

theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  classical
  intro α M k hbase I _
  have hexists : (∀ B, M.IsBase B → ∃ b, Represents I B b) ↔ RankTest M I := by
    constructor
    · intro h J A hA hAout
      obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
      obtain ⟨b, hbinj, hbB, hbI⟩ := h B hB
      let K : Finset (Fin k) := Finset.univ \ J
      let T : Finset α := K.image b
      have hAT : A ⊆ (T : Set α) := by
        intro x hx
        have hxrange : x ∈ Set.range b := by
          rw [hbB]
          exact hAB hx
        obtain ⟨i, rfl⟩ := Set.mem_range.mp hxrange
        have hi : i ∉ J := by
          intro hiJ
          have hu : b i ∈ ⋃ j ∈ J, I j :=
            Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiJ, hbI i⟩⟩
          exact (hAout hx).2 hu
        change b i ∈ K.image b
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      calc
        A.ncard ≤ (T : Set α).ncard := Set.ncard_le_ncard hAT T.finite_toSet
        _ = T.card := Set.ncard_coe_finset T
        _ = K.card := Finset.card_image_of_injective K hbinj
        _ = k - J.card := by
          simpa only [K, Finset.card_univ, Fintype.card_fin] using
            Finset.card_sdiff_of_subset (Finset.subset_univ J)
    · intro hr B hB
      obtain ⟨hBfin, hBk⟩ := hbase B hB
      let t : Fin k → Finset α := fun i => hBfin.toFinset.filter (fun x => x ∈ I i)
      have ht (i : Fin k) (x : α) : x ∈ t i ↔ x ∈ B ∧ x ∈ I i := by
        simp only [t, Finset.mem_filter, Set.Finite.mem_toFinset]
      have hHall (J : Finset (Fin k)) : J.card ≤ (J.biUnion t).card := by
        let S := J.biUnion t
        have hS : S ⊆ hBfin.toFinset := by
          intro x hx
          change x ∈ J.biUnion t at hx
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
          exact hBfin.mem_toFinset.mpr ((ht i x).mp hxi).1
        let A : Set α := ↑(hBfin.toFinset \ S)
        have hAB : A ⊆ B := by
          intro x hx
          have hx' : x ∈ hBfin.toFinset \ S := hx
          exact hBfin.mem_toFinset.mp (Finset.mem_sdiff.mp hx').1
        have hAout : A ⊆ M.E \ (⋃ i ∈ J, I i) := by
          intro x hx
          refine ⟨hB.subset_ground (hAB hx), ?_⟩
          intro hu
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
          obtain ⟨hiJ, hxi⟩ := Set.mem_iUnion.mp hi
          have hx' : x ∈ hBfin.toFinset \ S := hx
          apply (Finset.mem_sdiff.mp hx').2
          change x ∈ J.biUnion t
          exact Finset.mem_biUnion.mpr ⟨i, hiJ, (ht i x).mpr ⟨hAB hx, hxi⟩⟩
        have hrest : (hBfin.toFinset \ S).card ≤ k - J.card := by
          simpa only [A, Set.ncard_coe_finset] using hr J A (hB.indep.subset hAB) hAout
        have hsum : (hBfin.toFinset \ S).card + S.card = k := by
          calc
            _ = hBfin.toFinset.card := Finset.card_sdiff_add_card_eq_card hS
            _ = B.ncard := (Set.ncard_eq_toFinset_card B hBfin).symm
            _ = k := hBk
        have hJ : J.card ≤ k := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ J
        change J.card ≤ S.card
        omega
      obtain ⟨b, hbinj, hbmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
      have hbsub : Set.range b ⊆ B := by
        intro x hx
        obtain ⟨i, rfl⟩ := Set.mem_range.mp hx
        exact ((ht i (b i)).mp (hbmem i)).1
      have hbcard : (Set.range b).ncard = k :=
        (Set.ncard_range_of_injective hbinj).trans (Nat.card_fin k)
      have hbB : Set.range b = B :=
        Set.eq_of_subset_of_ncard_le hbsub (le_of_eq (hBk.trans hbcard.symm)) hBfin
      exact ⟨b, hbinj, hbB, fun i => ((ht i (b i)).mp (hbmem i)).2⟩
  refine ⟨hexists, ?_⟩
  constructor
  · intro hu
    have he : ∀ B, M.IsBase B → ∃ b, Represents I B b := by
      intro B hB
      obtain ⟨b, hb, _⟩ := hu B hB
      exact ⟨b, hb⟩
    refine ⟨hexists.mp he, ?_⟩
    intro B hB b hb p hp
    obtain ⟨c, _, huniq⟩ := hu B hB
    let d : Fin k → α := fun i => b (p i)
    have hd : Represents I B d := by
      refine ⟨Function.Injective.comp hb.1 p.injective, ?_, hp⟩
      calc
        Set.range d = Set.range b := p.surjective.range_comp b
        _ = B := hb.2.1
    have hdb : d = b := (huniq d hd).trans (huniq b hb).symm
    apply Equiv.ext
    intro i
    change p i = i
    exact hb.1 (congrFun hdb i)
  · rintro ⟨hr, hRigid⟩ B hB
    obtain ⟨b, hb⟩ := hexists.mpr hr B hB
    refine ⟨b, hb, ?_⟩
    intro c hc
    have hpre (i : Fin k) : ∃ j : Fin k, b j = c i := by
      apply Set.mem_range.mp
      rw [hb.2.1, ← hc.2.1]
      exact Set.mem_range_self i
    choose f hf using hpre
    have hfinj : Function.Injective f := by
      intro i j hij
      apply hc.1
      calc
        c i = b (f i) := (hf i).symm
        _ = b (f j) := congrArg b hij
        _ = c j := hf j
    let p : Equiv.Perm (Fin k) :=
      Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    have hpc (i : Fin k) : b (p i) = c i := by
      change b (f i) = c i
      exact hf i
    have hp : p = 1 := hRigid B hB b hb p (by
      intro i
      rw [hpc i]
      exact hc.2.2 i)
    funext i
    calc
      c i = b (p i) := (hpc i).symm
      _ = b i := by rw [hp, Equiv.Perm.one_apply]
