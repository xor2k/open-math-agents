import OMAStatements.S_mo_326332
import Mathlib

open Set

lemma finset_delta_system {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (A : Set (Finset α)), A.Infinite → (∀ s ∈ A, s.card ≤ k) →
      ∃ B ⊆ A, B.Infinite ∧ ∃ R : Finset α, B.Pairwise (fun s t => s ∩ t = R)
  | 0, A, hA, hcard => by
    exfalso
    have hsub : A ⊆ {∅} := fun s hs => by
      simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard s hs))]
    exact hA (Set.Finite.subset (Set.finite_singleton ∅) hsub)
  | k + 1, A, hA, hcard => by
    let P : Set (Set (Finset α)) := {M | M ⊆ A ∧ M.PairwiseDisjoint id}
    have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ M ∈ c, M ⊆ ub := by
      intro c hc hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun M hM => Set.subset_sUnion_of_mem hM⟩
      · rintro s ⟨M, hM, hs⟩
        exact (hc hM).1 hs
      · rintro s ⟨M₁, hM₁, hs₁⟩ t ⟨M₂, hM₂, hs₂⟩ hne
        rcases hch.total hM₁ hM₂ with h | h
        · exact (hc hM₂).2 (h hs₁) hs₂ hne
        · exact (hc hM₁).2 hs₁ (h hs₂) hne
    obtain ⟨M, ⟨hMA, hMdisj⟩, hMmax⟩ := zorn_subset P hchain
    by_cases hMinf : M.Infinite
    · refine ⟨M, hMA, hMinf, ∅, ?_⟩
      intro s hs t ht hne
      exact Finset.disjoint_iff_inter_eq_empty.mp (hMdisj hs ht hne)
    · have hMfin : M.Finite := Set.not_infinite.mp hMinf
      let Mf : Finset (Finset α) := hMfin.toFinset
      let U : Finset α := Mf.biUnion id
      have hAM_inf : (A \ M).Infinite := hA.sdiff hMfin
      have hAM_sub : A \ M ⊆ ⋃ u ∈ (U : Set α), {s ∈ A \ M | u ∈ s} := by
        rintro s ⟨hsA, hsM⟩
        have hnot : ¬ M ∪ {s} ∈ P := by
          intro hP
          have hsub : M ∪ {s} ⊆ M := hMmax hP (Set.subset_union_left)
          exact hsM (hsub (Set.mem_union_right M rfl))
        have hnot_disj : ¬ (M ∪ {s}).PairwiseDisjoint id := by
          intro hd
          exact hnot ⟨Set.union_subset hMA (Set.singleton_subset_iff.mpr hsA), hd⟩
        have hex : ∃ t ∈ M, ¬ Disjoint s t := by
          by_contra h
          push Not at h
          apply hnot_disj
          rintro a (ha | ha) b (hb | hb) hab
          · exact hMdisj ha hb hab
          · rw [Set.mem_singleton_iff.mp hb]; exact (h a ha).symm
          · rw [Set.mem_singleton_iff.mp ha]; exact h b hb
          · exact absurd (ha.trans hb.symm) hab
        obtain ⟨t, htM, hnd⟩ := hex
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨u, hus, hut⟩ := hnd
        refine Set.mem_iUnion₂.mpr ⟨u, ?_, ⟨hsA, hsM⟩, hus⟩
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, hMfin.mem_toFinset.mpr htM, hut⟩)
      have hex_u : ∃ u ∈ (U : Set α), {s ∈ A \ M | u ∈ s}.Infinite := by
        by_contra h
        push Not at h
        have hfin : (⋃ u ∈ (U : Set α), {s ∈ A \ M | u ∈ s}).Finite :=
          U.finite_toSet.biUnion (fun u hu => h u hu)
        exact hAM_inf (hfin.subset hAM_sub)
      obtain ⟨u, _, hu_inf⟩ := hex_u
      let A' : Set (Finset α) := {s ∈ A \ M | u ∈ s}
      let A'' : Set (Finset α) := (fun s : Finset α => s.erase u) '' A'
      have hinj1 : Set.InjOn (fun s : Finset α => s.erase u) A' := by
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, heq]
      have hA''_inf : A''.Infinite := hu_inf.image hinj1
      have hA''_card : ∀ t ∈ A'', t.card ≤ k := by
        rintro t ⟨s, ⟨⟨hsA, _⟩, hus⟩, rfl⟩
        have hle := hcard s hsA
        rw [Finset.card_erase_of_mem hus]
        omega
      obtain ⟨B'', hB''A'', hB''_inf, R', hB''_pw⟩ := finset_delta_system k A'' hA''_inf hA''_card
      let B : Set (Finset α) := (fun t : Finset α => insert u t) '' B''
      have hinj2 : Set.InjOn (fun t : Finset α => insert u t) B'' := by
        intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨s₁, _, rfl⟩ := hB''A'' ht₁
        obtain ⟨s₂, _, rfl⟩ := hB''A'' ht₂
        have hu1 : u ∉ s₁.erase u := Finset.notMem_erase u s₁
        have hu2 : u ∉ s₂.erase u := Finset.notMem_erase u s₂
        have := congr_arg (fun s : Finset α => s.erase u) heq
        simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
      refine ⟨B, ?_, hB''_inf.image hinj2, insert u R', ?_⟩
      · rintro s ⟨t, ht, rfl⟩
        obtain ⟨s', ⟨⟨hs'A, _⟩, hus'⟩, rfl⟩ := hB''A'' ht
        dsimp only
        rwa [Finset.insert_erase hus']
      · rintro s₁ ⟨t₁, ht₁, rfl⟩ s₂ ⟨t₂, ht₂, rfl⟩ hne
        have htne : t₁ ≠ t₂ := fun h => hne (congrArg _ h)
        have hpw := hB''_pw ht₁ ht₂ htne
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        rw [← hpw]
        simp only [Finset.mem_inter]
        tauto

theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  intro P _ F k hF hcard
  classical
  let f : P → Finset P := fun x => if hx : x ∈ F then (hcard x hx).choose else ∅
  have hf_set : ∀ x ∈ F, ((f x : Finset P) : Set P) = Set.Iic x := by
    intro x hx
    simp only [f, dif_pos hx]
    exact (hcard x hx).choose_spec.1
  have hf_card : ∀ x ∈ F, (f x).card ≤ k := by
    intro x hx
    simp only [f, dif_pos hx]
    exact (hcard x hx).choose_spec.2
  have hinj : Set.InjOn f F := by
    intro x hx y hy hxy
    have hset : Set.Iic x = Set.Iic y := by
      rw [← hf_set x hx, ← hf_set y hy, hxy]
    have hxy_le : x ≤ y := by
      have : x ∈ Set.Iic y := hset ▸ Set.mem_Iic.mpr le_rfl
      exact Set.mem_Iic.mp this
    have hyx_le : y ≤ x := by
      have : y ∈ Set.Iic x := hset.symm ▸ Set.mem_Iic.mpr le_rfl
      exact Set.mem_Iic.mp this
    exact le_antisymm hxy_le hyx_le
  let A : Set (Finset P) := f '' F
  have hA_inf : A.Infinite := hF.image hinj
  have hA_card : ∀ s ∈ A, s.card ≤ k := by
    rintro s ⟨x, hx, rfl⟩
    exact hf_card x hx
  obtain ⟨B, hBA, hB_inf, R, hB_pw⟩ := finset_delta_system k A hA_inf hA_card
  let T : Set P := {x ∈ F | f x ∈ B}
  have hTF : T ⊆ F := fun x hx => hx.1
  have hT_inf : T.Infinite := by
    intro hT_fin
    have hB_sub : B ⊆ f '' T := by
      intro s hsB
      obtain ⟨x, hxF, rfl⟩ := hBA hsB
      exact ⟨x, ⟨hxF, hsB⟩, rfl⟩
    exact hB_inf ((hT_fin.image f).subset hB_sub)
  obtain ⟨x₀, hx₀⟩ := hT_inf.nonempty
  obtain ⟨y₀, hy₀, hy₀_ne⟩ := (hT_inf.sdiff (Set.finite_singleton x₀)).nonempty
  have hy₀_ne' : x₀ ≠ y₀ := fun h => hy₀_ne (Set.mem_singleton_iff.mpr h.symm)
  have hmem_iff : ∀ x ∈ F, ∀ y ∈ F, ∀ z : P, z ∈ f x ∩ f y ↔ z ≤ x ⊓ y := by
    intro x hx y hy z
    rw [Finset.mem_inter, ← Finset.mem_coe, ← Finset.mem_coe, hf_set x hx, hf_set y hy]
    simp only [Set.mem_Iic, le_inf_iff]
  have hR_iff : ∀ z : P, z ∈ R ↔ z ≤ x₀ ⊓ y₀ := by
    intro z
    have hpw0 : f x₀ ∩ f y₀ = R := hB_pw hx₀.2 hy₀.2 (fun h => hy₀_ne' (hinj hx₀.1 hy₀.1 h))
    rw [← hpw0]
    exact hmem_iff x₀ hx₀.1 y₀ hy₀.1 z
  refine ⟨T, hTF, hT_inf, x₀ ⊓ y₀, ?_⟩
  intro x hx y hy hxy
  have hpw : f x ∩ f y = R := hB_pw hx.2 hy.2 (fun h => hxy (hinj hx.1 hy.1 h))
  have hle_iff : ∀ z : P, z ≤ x ⊓ y ↔ z ≤ x₀ ⊓ y₀ := by
    intro z
    rw [← hmem_iff x hx.1 y hy.1 z, hpw, hR_iff z]
  exact le_antisymm ((hle_iff (x ⊓ y)).mp le_rfl) ((hle_iff (x₀ ⊓ y₀)).mpr le_rfl)
