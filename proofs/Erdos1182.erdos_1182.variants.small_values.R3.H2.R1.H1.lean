import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1

-- Credit: @GusEllerm

/-
# Proof of `Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H1`

We prove `8 ≤ Erdos1182.F 6 ∧ 12 ≤ Erdos1182.f 6` via the single universal 12-edge
graph `T6 = K_6 - P_4` on `Fin 6`:
1. `le8_embed_T6`: every graph on `Fin 6` with at most `8` edges embeds into `T6`
   (equivalently, its complement has at least `7` edges and therefore contains a `P_4`).
2. `T6_universal`: for every triangle-free graph `C` on `Fin 11`, `T6 ⊑ Cᶜ`.
   Hence `T6` is `3`-good (giving `12 ≤ f 6`), and every connected 6-vertex graph with
   at most `8` edges embeds in `T6` and is therefore `3`-good (giving `8 ≤ F 6`).
-/

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H1

open Erdos1182 SimpleGraph Finset

/-- `T6 = K_6 - P_4`, the 12-edge graph on `Fin 6` missing the path `0 - 1 - 2 - 3`. -/
private def T6Adj (i j : Fin 6) : Prop :=
  i ≠ j ∧
  ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0) ∧
  ¬ (i = 1 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 1) ∧
  ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)

private instance : DecidableRel T6Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def T6 : SimpleGraph (Fin 6) where
  Adj := T6Adj
  symm := ⟨by intro i j h; unfold T6Adj at h ⊢; refine ⟨h.1.symm, ?_⟩; tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel T6.Adj := inferInstanceAs (DecidableRel T6Adj)

private lemma T6_connected : T6.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable T6).mpr
  refine ⟨4, fun w => ?_⟩
  by_cases hw : w = 4
  · exact hw ▸ Reachable.refl _
  · exact (show T6.Adj 4 w by fin_cases w <;> simp_all [T6, T6Adj]).reachable

private lemma T6_edgeCard : T6.edgeSet.ncard = 12 := by
  rw [Set.ncard_eq_toFinset_card']
  have : T6.edgeSet.toFinset = T6.edgeFinset := by ext e; simp
  rw [this]
  decide

open scoped Classical

private lemma split_obstruction_6 {m : ℕ} (hm : m < 11)
    {G : SimpleGraph (Fin 6)} (hG : G.Connected) :
    let R : SimpleGraph (Fin m) :=
      { Adj := fun i j => ¬ (i.val < 5 ↔ j.val < 5)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ R ∨ G ⊑ Rᶜ) := by
  intro R
  rintro (h | h)
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have h01 : ¬ ((e 0).val < 5 ↔ (e 1).val < 5) := he (show (0 : Fin 3) ≠ 1 by decide)
    have h02 : ¬ ((e 0).val < 5 ↔ (e 2).val < 5) := he (show (0 : Fin 3) ≠ 2 by decide)
    have h12 : ¬ ((e 1).val < 5 ↔ (e 2).val < 5) := he (show (1 : Fin 3) ≠ 2 by decide)
    tauto
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have step {i j : Fin 6} (hij : G.Adj i j) : ((e i).val < 5 ↔ (e j).val < 5) :=
      not_not.mp ((he hij : Rᶜ.Adj (e i) (e j)).2)
    have path {i j : Fin 6} (w : G.Walk i j) : ((e i).val < 5 ↔ (e j).val < 5) := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (step h).trans ih
    have same (i j : Fin 6) : ((e i).val < 5 ↔ (e j).val < 5) :=
      (hG.preconnected i j).elim path
    let g (i : Fin 6) : Fin 5 :=
      ⟨if (e i).val < 5 then (e i).val else (e i).val - 5, by
        have := (e i).isLt
        split <;> omega⟩
    have hg : Function.Injective g := by
      intro i j hij
      apply e.injective
      apply Fin.ext
      have hh := congrArg Fin.val hij
      change (if (e i).val < 5 then (e i).val else (e i).val - 5) =
        (if (e j).val < 5 then (e j).val else (e j).val - 5) at hh
      by_cases hi : (e i).val < 5
      · simpa [hi, (same i j).mp hi] using hh
      · have hj : ¬ (e j).val < 5 := fun hj => hi ((same i j).mpr hj)
        simp only [if_neg hi, if_neg hj] at hh
        omega
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hcard
    omega

private lemma good_iff_6 {G : SimpleGraph (Fin 6)} (hG : G.Connected) :
    IsTriangleGood G ↔ ∀ C : SimpleGraph (Fin 11), C.CliqueFree 3 → G ⊑ Cᶜ := by
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S = 11 ↔ _
  constructor
  · intro h C ht
    have hne : S.Nonempty := by
      by_contra hs
      rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact (hmem C).resolve_left (by
      simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using
        not_not_intro ht)
  · intro h
    have hm : 11 ∈ S := by
      intro C
      by_cases ht : C.CliqueFree 3
      · exact Or.inr (h C ht)
      · exact Or.inl (by
          simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
    apply le_antisymm (Nat.sInf_le hm)
    by_contra! hlt
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
    let R : SimpleGraph (Fin (sInf S)) :=
      { Adj := fun i j => ¬ (i.val < 5 ↔ j.val < 5)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    exact split_obstruction_6 hlt hG (hmem R)

private lemma le_f_of_good_6 (G : SimpleGraph (Fin 6)) (gc : G.Connected)
    (size : G.edgeSet.ncard = 12) (good : IsTriangleGood G) : 12 ≤ f 6 := by
  unfold f
  apply le_csSup
  · refine ⟨(6 : ℕ).choose 2, ?_⟩
    rintro k ⟨H, _, rfl, _⟩
    rw [Set.ncard_eq_toFinset_card']
    have heq : H.edgeSet.toFinset = H.edgeFinset := by ext e; simp
    rw [heq]
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
    simpa only [Fintype.card_fin] using h
  · exact ⟨G, gc, size, good⟩

-- ============================================================================
-- Part 1: Every 6-vertex graph with at most 8 edges embeds into T6 = K_6 - P_4
-- ============================================================================

private lemma embed_T6_of_P4_in_compl (G : SimpleGraph (Fin 6))
    {a b c d : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : ¬ G.Adj a b) (e2 : ¬ G.Adj b c) (e3 : ¬ G.Adj c d) : G ⊑ T6 := by
  let S : Finset (Fin 6) := {a, b, c, d}
  have hS : S.card = 4 := by simp [S, hab, hac, had, hbc, hbd, hcd]
  have hR : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨x, y, hxy, hRxy⟩ := Finset.card_eq_two.mp hR
  have hxS : x ∉ S := (Finset.mem_sdiff.mp (hRxy ▸ Finset.mem_insert_self x {y})).2
  have hyS : y ∉ S := (Finset.mem_sdiff.mp (hRxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS hyS
  let f : Fin 6 → Fin 6 := ![a, b, c, d, x, y]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  rw [isContained_iff_exists_le_comap]
  refine ⟨eqv.symm.toEmbedding, ?_⟩
  intro u v huv
  have hne : u ≠ v := G.ne_of_adj huv
  have hne' : eqv.symm u ≠ eqv.symm v := fun h => hne (eqv.symm.injective h)
  change T6.Adj (eqv.symm u) (eqv.symm v)
  refine ⟨hne', ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩
  · have hu : u = a := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h1
    have hv : v = b := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h2
    exact e1 (hu ▸ hv ▸ huv)
  · have hu : u = b := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h1
    have hv : v = a := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h2
    exact e1 (hu ▸ hv ▸ huv.symm)
  · have hu : u = b := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h1
    have hv : v = c := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h2
    exact e2 (hu ▸ hv ▸ huv)
  · have hu : u = c := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h1
    have hv : v = b := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h2
    exact e2 (hu ▸ hv ▸ huv.symm)
  · have hu : u = c := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h1
    have hv : v = d := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h2
    exact e3 (hu ▸ hv ▸ huv)
  · have hu : u = d := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h1
    have hv : v = c := by simpa [eqv, f] using (eqv.symm_apply_eq).mp h2
    exact e3 (hu ▸ hv ▸ huv.symm)

/-- Every 6-vertex graph with at most 8 edges embeds into `T6 = K_6 - P_4`. -/
private lemma le8_embed_T6 (G : SimpleGraph (Fin 6)) (hG : G.edgeSet.ncard ≤ 8) : G ⊑ T6 := by
  let H : SimpleGraph (Fin 6) := Gᶜ
  have hGe : G.edgeFinset.card ≤ 8 := by
    rwa [Set.ncard_eq_toFinset_card'] at hG
  have hHe : 7 ≤ H.edgeFinset.card := by
    have hdisj : Disjoint G.edgeFinset H.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with
      | _ u v => exact he2.2 he1
    have hunion : G.edgeFinset ∪ H.edgeFinset = (⊤ : SimpleGraph (Fin 6)).edgeFinset := by
      ext e
      simp only [Finset.mem_union, mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet, compl_adj, top_adj, H]
        by_cases h : G.Adj u v
        · simp [h, G.ne_of_adj h]
        · simp [h]
    have htop : (⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 15 := by decide
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, htop] at hsum
    omega
  have hsumdeg : 14 ≤ ∑ v : Fin 6, H.degree v := by
    rw [H.sum_degrees_eq_twice_card_edges]
    omega
  have hex3 : ∃ v : Fin 6, 3 ≤ H.degree v := by
    by_contra! hlt
    have hle : ∑ v : Fin 6, H.degree v ≤ ∑ _v : Fin 6, 2 :=
      Finset.sum_le_sum fun v _ => Nat.le_of_lt_succ (hlt v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨v, hv⟩ := hex3
  let N := H.neighborFinset v
  have hN : 3 ≤ N.card := by rwa [H.card_neighborFinset_eq_degree]
  have hvN : v ∉ N := H.notMem_neighborFinset_self v
  -- Case 1: some u ∈ N has a neighbor w ∉ insert v N
  by_cases hcross : ∃ u ∈ N, ∃ w : Fin 6, w ∉ insert v N ∧ H.Adj u w
  · obtain ⟨u, huN, w, hw, huw⟩ := hcross
    have hex_x : ∃ x ∈ N, x ≠ u := by
      have : 1 < N.card := by omega
      exact Finset.exists_mem_ne this u
    obtain ⟨x, hxN, hxu⟩ := hex_x
    have hxv : x ≠ v := fun h => hvN (h ▸ hxN)
    have huv : u ≠ v := fun h => hvN (h ▸ huN)
    have hxw : x ≠ w := fun h => hw (Finset.mem_insert_of_mem (h ▸ hxN))
    have hvw : v ≠ w := fun h => hw (h ▸ Finset.mem_insert_self v N)
    have huw_ne : u ≠ w := H.ne_of_adj huw
    exact embed_T6_of_P4_in_compl G hxv hxu hxw huv.symm hvw huw_ne
      ((H.mem_neighborFinset v x).mp hxN).symm.2
      ((H.mem_neighborFinset v u).mp huN).2
      huw.2
  · push Not at hcross
    -- Case 2: some edge inside N! Then pick a third vertex x ∈ N \ {u, w}: x - v - u - w is P_4!
    by_cases hinside : ∃ u ∈ N, ∃ w ∈ N, H.Adj u w
    · obtain ⟨u, huN, w, hwN, huw⟩ := hinside
      have huw_ne : u ≠ w := H.ne_of_adj huw
      have hcard_er : 1 ≤ ((N.erase u).erase w).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw_ne.symm, hwN⟩),
            Finset.card_erase_of_mem huN]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase u).erase w).card)
      have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
      have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxN : x ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      have hxv : x ≠ v := fun h => hvN (h ▸ hxN)
      have huv : u ≠ v := fun h => hvN (h ▸ huN)
      have hvw : v ≠ w := fun h => hvN (h ▸ hwN)
      exact embed_T6_of_P4_in_compl G hxv hxu hxw huv.symm hvw huw_ne
        ((H.mem_neighborFinset v x).mp hxN).symm.2
        ((H.mem_neighborFinset v u).mp huN).2
        huw.2
    · -- Case 3: NO edge touching N except edges to v!
      -- Then every u ∈ N has degree 1, v has degree N.card, and vertices in R = univ \ insert v N
      -- only have edges among themselves! Since |R| = 5 - |N| ≤ 2, |R| has at most 1 edge!
      -- Total degree sum ≤ 2 * |N| + |R| * (|R| - 1) ≤ 10 + 0 = 10 < 14, contradiction!
      push Not at hinside
      have hdeg_N : ∀ u ∈ N, H.degree u ≤ 1 := by
        intro u huN
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : H.neighborFinset u ⊆ {v} := by
          intro w hw
          rw [H.mem_neighborFinset] at hw
          rw [Finset.mem_singleton]
          by_contra hwv
          by_cases hwN : w ∈ N
          · exact hinside u huN w hwN hw
          · exact hcross u huN w (by simp [hwv, hwN]) hw
        exact (Finset.card_le_card hsub).trans (by simp)
      let R := Finset.univ \ insert v N
      have hRcard : R.card = 5 - N.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem hvN]
        omega
      have hdeg_R : ∀ w ∈ R, H.degree w ≤ R.card - 1 := by
        intro w hwR
        rw [← H.card_neighborFinset_eq_degree]
        have hsub : H.neighborFinset w ⊆ R.erase w := by
          intro z hz
          rw [H.mem_neighborFinset] at hz
          rw [Finset.mem_erase]
          refine ⟨(H.ne_of_adj hz).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          intro hzI
          rcases Finset.mem_insert.mp hzI with rfl | hzN
          · exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_insert_of_mem ((H.mem_neighborFinset z w).mpr hz.symm))
          · exact hcross z hzN w (Finset.mem_sdiff.mp hwR).2 hz.symm
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hwR])
      have hpart : ∑ x : Fin 6, H.degree x =
          H.degree v + ∑ x ∈ N, H.degree x + ∑ x ∈ R, H.degree x := by
        have h1 : (Finset.univ : Finset (Fin 6)) = insert v N ∪ R := by
          ext x; simp [R]
        have h2 : Disjoint (insert v N) R := disjoint_sdiff_self_right
        rw [h1, Finset.sum_union h2, Finset.sum_insert hvN, add_assoc]
      have hsN : ∑ x ∈ N, H.degree x ≤ N.card := by
        calc ∑ x ∈ N, H.degree x ≤ ∑ _x ∈ N, 1 := Finset.sum_le_sum hdeg_N
          _ = N.card := by simp
      have hsR : ∑ x ∈ R, H.degree x ≤ R.card * (R.card - 1) := by
        calc ∑ x ∈ R, H.degree x ≤ ∑ _x ∈ R, (R.card - 1) := Finset.sum_le_sum hdeg_R
          _ = R.card * (R.card - 1) := by simp [smul_eq_mul]
      have hNle : N.card ≤ 5 := by
        have := Finset.card_le_card (show insert v N ⊆ Finset.univ from Finset.subset_univ _)
        rw [Finset.card_insert_of_notMem hvN, Finset.card_univ, Fintype.card_fin] at this
        omega
      have hdv : H.degree v = N.card := (H.card_neighborFinset_eq_degree v).symm
      have hRprod : R.card * (R.card - 1) ≤ 2 := by
        have : R.card ≤ 2 := by omega
        interval_cases hrc : R.card <;> decide
      omega

-- ============================================================================
-- Part 2: T6 = K_6 - P_4 embeds into Cᶜ for every triangle-free C on Fin 11
-- ============================================================================

private lemma not_adj_of_tri {C : SimpleGraph (Fin 11)} (ht : C.CliqueFree 3)
    {u v w : Fin 11} (huv : C.Adj u v) (huw : C.Adj u w) : ¬ C.Adj v w := by
  intro hvw
  exact ht {u, v, w} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)

private lemma embed_T6_six {C : SimpleGraph (Fin 11)}
    (x0 x1 x2 x3 x4 x5 : Fin 11)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5)
    (na02 : ¬ C.Adj x0 x2) (na03 : ¬ C.Adj x0 x3) (na13 : ¬ C.Adj x1 x3)
    (na45 : ¬ C.Adj x4 x5)
    (na40 : ¬ C.Adj x4 x0) (na41 : ¬ C.Adj x4 x1) (na42 : ¬ C.Adj x4 x2) (na43 : ¬ C.Adj x4 x3)
    (na50 : ¬ C.Adj x5 x0) (na51 : ¬ C.Adj x5 x1) (na52 : ¬ C.Adj x5 x2) (na53 : ¬ C.Adj x5 x3) :
    T6 ⊑ Cᶜ := by
  let f : Fin 6 → Fin 11 := ![x0, x1, x2, x3, x4, x5]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  rw [isContained_iff_exists_le_comap]
  refine ⟨⟨f, hf⟩, ?_⟩
  intro i j hij
  refine ⟨fun h => hij.1 (hf h), ?_⟩
  fin_cases i <;> fin_cases j <;> simp [T6, T6Adj, f] at hij ⊢ <;>
    first | exact na02 | exact fun h => na02 h.symm
          | exact na03 | exact fun h => na03 h.symm
          | exact na13 | exact fun h => na13 h.symm
          | exact na45 | exact fun h => na45 h.symm
          | exact na40 | exact fun h => na40 h.symm
          | exact na41 | exact fun h => na41 h.symm
          | exact na42 | exact fun h => na42 h.symm
          | exact na43 | exact fun h => na43 h.symm
          | exact na50 | exact fun h => na50 h.symm
          | exact na51 | exact fun h => na51 h.symm
          | exact na52 | exact fun h => na52 h.symm
          | exact na53 | exact fun h => na53 h.symm

/-- Lemma 1: Any independent set of size 5 in a triangle-free graph on 11 vertices gives `T6 ⊑ Cᶜ`. -/
private lemma embed_T6_of_indep5 {C : SimpleGraph (Fin 11)} (ht : C.CliqueFree 3)
    (I : Finset (Fin 11)) (hI : I.card = 5) (hInd : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) :
    T6 ⊑ Cᶜ := by
  by_cases hw : ∃ w : Fin 11, w ∉ I ∧ (I.filter (C.Adj w)).card ≤ 2
  · obtain ⟨w, hwI, hle⟩ := hw
    have hrem : 2 - (I.filter (C.Adj w)).card ≤ (I \ I.filter (C.Adj w)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hI]; omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hrem
    let K := I.filter (C.Adj w) ∪ J
    have hdisjFJ : Disjoint (I.filter (C.Adj w)) J :=
      Finset.disjoint_of_subset_right hJsub disjoint_sdiff_self_right
    have hsubK : I.filter (C.Adj w) ⊆ K := Finset.subset_union_left
    have hKI : K ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (hJsub.trans Finset.sdiff_subset)
    have hK2 : K.card = 2 := by rw [Finset.card_union_of_disjoint hdisjFJ, hJcard]; omega
    obtain ⟨x0, x2, h02, hKeq⟩ := Finset.card_eq_two.mp hK2
    rw [hKeq] at hsubK hKI
    have hIK3 : (I \ {x0, x2}).card = 3 := by
      rw [Finset.card_sdiff_of_subset hKI, hI, Finset.card_pair h02]
    obtain ⟨x3, x4, x5, h34, h35, h45, hIKeq⟩ := Finset.card_eq_three.mp hIK3
    have mem_I : ∀ z, z ∈ ({x0, x2} : Finset (Fin 11)) ∨ z ∈ ({x3, x4, x5} : Finset (Fin 11)) → z ∈ I := by
      intro z hz
      rcases hz with h | h
      · exact hKI h
      · exact (Finset.mem_sdiff.mp (hIKeq ▸ h)).1
    have hx0 : x0 ∈ I := mem_I x0 (Or.inl (by simp))
    have hx2 : x2 ∈ I := mem_I x2 (Or.inl (by simp))
    have hx3 : x3 ∈ I := mem_I x3 (Or.inr (by simp))
    have hx4 : x4 ∈ I := mem_I x4 (Or.inr (by simp))
    have hx5 : x5 ∈ I := mem_I x5 (Or.inr (by simp))
    have not_in_K : ∀ z ∈ ({x3, x4, x5} : Finset (Fin 11)), z ≠ x0 ∧ z ≠ x2 ∧ ¬ C.Adj w z := by
      intro z hz
      have hsd := Finset.mem_sdiff.mp (hIKeq ▸ hz)
      have hzK : z ∉ ({x0, x2} : Finset (Fin 11)) := hsd.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzK
      refine ⟨hzK.1, hzK.2, fun hadj => hsd.2 (hsubK (Finset.mem_filter.mpr ⟨hsd.1, hadj⟩))⟩
    have h3 := not_in_K x3 (by simp)
    have h4 := not_in_K x4 (by simp)
    have h5 := not_in_K x5 (by simp)
    exact embed_T6_six x0 w x2 x3 x4 x5
      (fun h => hwI (h ▸ hx0)) h02 h3.1.symm h4.1.symm h5.1.symm
      (fun h => hwI (h ▸ hx2)) (fun h => hwI (h ▸ hx3)) (fun h => hwI (h ▸ hx4)) (fun h => hwI (h ▸ hx5))
      h3.2.1.symm h4.2.1.symm h5.2.1.symm h34 h35 h45
      (hInd x0 hx0 x2 hx2) (hInd x0 hx0 x3 hx3) h3.2.2
      (hInd x4 hx4 x5 hx5)
      (hInd x4 hx4 x0 hx0) (fun h => h4.2.2 h.symm) (hInd x4 hx4 x2 hx2) (hInd x4 hx4 x3 hx3)
      (hInd x5 hx5 x0 hx0) (fun h => h5.2.2 h.symm) (hInd x5 hx5 x2 hx2) (hInd x5 hx5 x3 hx3)
  · push Not at hw
    let R := Finset.univ \ I
    have hR : R.card = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]
    have hRind : ∀ u ∈ R, ∀ w ∈ R, ¬ C.Adj u w := by
      intro u hu w hwR hadj
      have huI : u ∉ I := (Finset.mem_sdiff.mp hu).2
      have hwI : w ∉ I := (Finset.mem_sdiff.mp hwR).2
      have hdisj : Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj w)) := by
        rw [Finset.disjoint_left]
        intro z hzu hzw
        exact not_adj_of_tri ht (Finset.mem_filter.mp hzu).2.symm (Finset.mem_filter.mp hzw).2.symm hadj
      have hcard := Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset (C.Adj u) I) (Finset.filter_subset (C.Adj w) I))
      rw [Finset.card_union_of_disjoint hdisj, hI] at hcard
      have h1 := hw u huI
      have h2 := hw w hwI
      omega
    let e : Fin 6 ≃ R := (Fintype.equivFinOfCardEq (by simp [hR])).symm
    rw [isContained_iff_exists_le_comap]
    refine ⟨⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h)⟩, ?_⟩
    intro i j hij
    exact ⟨fun h => hij.1 (e.injective (Subtype.ext h)), hRind _ (e i).property _ (e j).property⟩

private lemma embed_T6_of_five_indep {C : SimpleGraph (Fin 11)} (ht : C.CliqueFree 3)
    (a b c d e : Fin 11)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (eab : ¬ C.Adj a b) (eac : ¬ C.Adj a c) (ead : ¬ C.Adj a d) (eae : ¬ C.Adj a e)
    (ebc : ¬ C.Adj b c) (ebd : ¬ C.Adj b d) (ebe : ¬ C.Adj b e)
    (ecd : ¬ C.Adj c d) (ece : ¬ C.Adj c e) (ede : ¬ C.Adj d e) : T6 ⊑ Cᶜ := by
  let I : Finset (Fin 11) := {a, b, c, d, e}
  have hI5 : I.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
        Finset.card_insert_of_notMem (by simp [hcd, hce]),
        Finset.card_pair hde]
  apply embed_T6_of_indep5 ht I hI5
  intro x hx y hy
  simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact C.loopless.irrefl _
    | exact eab | exact fun h => eab h.symm
    | exact eac | exact fun h => eac h.symm
    | exact ead | exact fun h => ead h.symm
    | exact eae | exact fun h => eae h.symm
    | exact ebc | exact fun h => ebc h.symm
    | exact ebd | exact fun h => ebd h.symm
    | exact ebe | exact fun h => ebe h.symm
    | exact ecd | exact fun h => ecd h.symm
    | exact ece | exact fun h => ece h.symm
    | exact ede | exact fun h => ede h.symm

/-- Lemma 2: A non-edge `{x4, x5}` isolated from a 4-set `Q` that is not 2-regular yields `T6 ⊑ Cᶜ`. -/
private lemma embed_T6_of_pair_and_quad {C : SimpleGraph (Fin 11)} (ht : C.CliqueFree 3)
    (x4 x5 : Fin 11) (Q : Finset (Fin 11))
    (h45 : x4 ≠ x5) (hna45 : ¬ C.Adj x4 x5)
    (hQ : Q.card = 4) (h4Q : x4 ∉ Q) (h5Q : x5 ∉ Q)
    (hiso : ∀ q ∈ Q, ¬ C.Adj x4 q ∧ ¬ C.Adj x5 q)
    (hnotC4 : ¬ ∀ q ∈ Q, (Q.filter (C.Adj q)).card = 2) : T6 ⊑ Cᶜ := by
  by_cases h3 : ∃ a ∈ Q, 3 ≤ (Q.filter (C.Adj a)).card
  · obtain ⟨a, haQ, ha3⟩ := h3
    have hsub : Q.filter (C.Adj a) ⊆ Q.erase a := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨(C.ne_of_adj h.2).symm, h.1⟩
    have her : (Q.erase a).card = 3 := by rw [Finset.card_erase_of_mem haQ, hQ]
    have heq : Q.filter (C.Adj a) = Q.erase a :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    let I := insert x4 (insert x5 (Q.erase a))
    have hI5 : I.card = 5 := by
      have h5' : x5 ∉ Q.erase a := fun h => h5Q (Finset.mem_of_mem_erase h)
      have h4' : x4 ∉ insert x5 (Q.erase a) := by
        simp [h45, h4Q]
      rw [Finset.card_insert_of_notMem h4', Finset.card_insert_of_notMem h5', her]
    apply embed_T6_of_indep5 ht I hI5
    intro u hu v hv
    simp only [I, Finset.mem_insert] at hu hv
    rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
    · exact C.loopless.irrefl _
    · exact hna45
    · exact (hiso v (Finset.mem_of_mem_erase hv)).1
    · exact fun h => hna45 h.symm
    · exact C.loopless.irrefl _
    · exact (hiso v (Finset.mem_of_mem_erase hv)).2
    · exact fun h => (hiso u (Finset.mem_of_mem_erase hu)).1 h.symm
    · exact fun h => (hiso u (Finset.mem_of_mem_erase hu)).2 h.symm
    · have hau : C.Adj a u := (Finset.mem_filter.mp (heq.symm ▸ hu)).2
      have hav : C.Adj a v := (Finset.mem_filter.mp (heq.symm ▸ hv)).2
      exact not_adj_of_tri ht hau hav
  · push Not at h3
    have hex1 : ∃ a ∈ Q, (Q.filter (C.Adj a)).card ≤ 1 := by
      by_contra! hge
      apply hnotC4
      intro q hq
      have h1 := h3 q hq
      have h2 := hge q hq
      omega
    obtain ⟨a, haQ, ha1⟩ := hex1
    by_cases ha0 : (Q.filter (C.Adj a)).card = 0
    · have hna_a : ∀ q ∈ Q, ¬ C.Adj a q := fun q hq hadj => by
        have := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hadj⟩⟩
        omega
      have her3 : (Q.erase a).card = 3 := by rw [Finset.card_erase_of_mem haQ, hQ]
      obtain ⟨b, c, d, hbc, hbd, hcd, hQeq⟩ := Finset.card_eq_three.mp her3
      have hb : b ∈ Q ∧ b ≠ a := by
        have := Finset.mem_erase.mp (hQeq ▸ (by simp : b ∈ ({b, c, d} : Finset (Fin 11))))
        exact ⟨this.2, this.1⟩
      have hc : c ∈ Q ∧ c ≠ a := by
        have := Finset.mem_erase.mp (hQeq ▸ (by simp : c ∈ ({b, c, d} : Finset (Fin 11))))
        exact ⟨this.2, this.1⟩
      have hd : d ∈ Q ∧ d ≠ a := by
        have := Finset.mem_erase.mp (hQeq ▸ (by simp : d ∈ ({b, c, d} : Finset (Fin 11))))
        exact ⟨this.2, this.1⟩
      have hnt : ¬ C.Adj b c ∨ ¬ C.Adj b d ∨ ¬ C.Adj c d := by
        by_contra! h
        exact not_adj_of_tri ht h.1 h.2.1 h.2.2
      have ne4 : ∀ q ∈ Q, q ≠ x4 := fun q hq h => h4Q (h ▸ hq)
      have ne5 : ∀ q ∈ Q, q ≠ x5 := fun q hq h => h5Q (h ▸ hq)
      rcases hnt with hna | hna | hna
      · exact embed_T6_six b d c a x4 x5
          hbd hbc hb.2 (ne4 b hb.1) (ne5 b hb.1)
          hcd.symm hd.2 (ne4 d hd.1) (ne5 d hd.1)
          hc.2 (ne4 c hc.1) (ne5 c hc.1) (ne4 a haQ) (ne5 a haQ) h45
          hna (fun h => hna_a b hb.1 h.symm) (fun h => hna_a d hd.1 h.symm) hna45
          (hiso b hb.1).1 (hiso d hd.1).1 (hiso c hc.1).1 (hiso a haQ).1
          (hiso b hb.1).2 (hiso d hd.1).2 (hiso c hc.1).2 (hiso a haQ).2
      · exact embed_T6_six b c d a x4 x5
          hbc hbd hb.2 (ne4 b hb.1) (ne5 b hb.1)
          hcd hc.2 (ne4 c hc.1) (ne5 c hc.1)
          hd.2 (ne4 d hd.1) (ne5 d hd.1) (ne4 a haQ) (ne5 a haQ) h45
          hna (fun h => hna_a b hb.1 h.symm) (fun h => hna_a c hc.1 h.symm) hna45
          (hiso b hb.1).1 (hiso c hc.1).1 (hiso d hd.1).1 (hiso a haQ).1
          (hiso b hb.1).2 (hiso c hc.1).2 (hiso d hd.1).2 (hiso a haQ).2
      · exact embed_T6_six c b d a x4 x5
          hbc.symm hcd hc.2 (ne4 c hc.1) (ne5 c hc.1)
          hbd hb.2 (ne4 b hb.1) (ne5 b hb.1)
          hd.2 (ne4 d hd.1) (ne5 d hd.1) (ne4 a haQ) (ne5 a haQ) h45
          hna (fun h => hna_a c hc.1 h.symm) (fun h => hna_a b hb.1 h.symm) hna45
          (hiso c hc.1).1 (hiso b hb.1).1 (hiso d hd.1).1 (hiso a haQ).1
          (hiso c hc.1).2 (hiso b hb.1).2 (hiso d hd.1).2 (hiso a haQ).2
    · have ha_eq1 : (Q.filter (C.Adj a)).card = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp ha_eq1
      have hb_mem : b ∈ Q.filter (C.Adj a) := hb_eq ▸ Finset.mem_singleton_self b
      have hbQ : b ∈ Q := (Finset.mem_filter.mp hb_mem).1
      have hab_adj : C.Adj a b := (Finset.mem_filter.mp hb_mem).2
      have hab : a ≠ b := C.ne_of_adj hab_adj
      have hcd2 : ((Q.erase a).erase b).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbQ⟩),
            Finset.card_erase_of_mem haQ, hQ]
      obtain ⟨c, d, hcd, hQeq⟩ := Finset.card_eq_two.mp hcd2
      have mem_cd : ∀ z ∈ ({c, d} : Finset (Fin 11)), z ∈ Q ∧ z ≠ a ∧ z ≠ b ∧ ¬ C.Adj a z := by
        intro z hz
        have h1 := Finset.mem_erase.mp (hQeq ▸ hz)
        have h2 := Finset.mem_erase.mp h1.2
        refine ⟨h2.2, h2.1, h1.1, fun hadj => ?_⟩
        have : z ∈ ({b} : Finset (Fin 11)) := hb_eq ▸ Finset.mem_filter.mpr ⟨h2.2, hadj⟩
        exact h1.1 (Finset.mem_singleton.mp this)
      have hc := mem_cd c (by simp)
      have hd := mem_cd d (by simp)
      have hb_not_both : ¬ C.Adj b d ∨ ¬ C.Adj b c := by
        by_contra! h
        have hsub : ({a, c, d} : Finset (Fin 11)) ⊆ Q.filter (C.Adj b) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haQ, hab_adj.symm⟩
          · exact Finset.mem_filter.mpr ⟨hc.1, h.2⟩
          · exact Finset.mem_filter.mpr ⟨hd.1, h.1⟩
        have hcard3 : ({a, c, d} : Finset (Fin 11)).card = 3 := by
          simp [hc.2.1.symm, hd.2.1.symm, hcd]
        have hle := Finset.card_le_card hsub
        have hlt := h3 b hbQ
        omega
      have ne4 : ∀ q ∈ Q, q ≠ x4 := fun q hq h => h4Q (h ▸ hq)
      have ne5 : ∀ q ∈ Q, q ≠ x5 := fun q hq h => h5Q (h ▸ hq)
      rcases hb_not_both with hbd | hbc
      · exact embed_T6_six a b c d x4 x5
          hab hc.2.1.symm hd.2.1.symm (ne4 a haQ) (ne5 a haQ)
          hc.2.2.1.symm hd.2.2.1.symm (ne4 b hbQ) (ne5 b hbQ)
          hcd (ne4 c hc.1) (ne5 c hc.1) (ne4 d hd.1) (ne5 d hd.1) h45
          hc.2.2.2 hd.2.2.2 hbd hna45
          (hiso a haQ).1 (hiso b hbQ).1 (hiso c hc.1).1 (hiso d hd.1).1
          (hiso a haQ).2 (hiso b hbQ).2 (hiso c hc.1).2 (hiso d hd.1).2
      · exact embed_T6_six a b d c x4 x5
          hab hd.2.1.symm hc.2.1.symm (ne4 a haQ) (ne5 a haQ)
          hd.2.2.1.symm hc.2.2.1.symm (ne4 b hbQ) (ne5 b hbQ)
          hcd.symm (ne4 d hd.1) (ne5 d hd.1) (ne4 c hc.1) (ne5 c hc.1) h45
          hd.2.2.2 hc.2.2.2 hbc hna45
          (hiso a haQ).1 (hiso b hbQ).1 (hiso d hd.1).1 (hiso c hc.1).1
          (hiso a haQ).2 (hiso b hbQ).2 (hiso d hd.1).2 (hiso c hc.1).2

/-- A 2-regular triangle-free 4-vertex set `Q` is `C_4`, with explicit bipartition `{q1,q2} × {r1,r2}`. -/
private lemma c4_bipartition {C : SimpleGraph (Fin 11)} (ht : C.CliqueFree 3)
    (Q : Finset (Fin 11)) (hQ : Q.card = 4)
    (hreg : ∀ q ∈ Q, (Q.filter (C.Adj q)).card = 2) :
    ∃ q1 q2 r1 r2 : Fin 11,
      q1 ≠ q2 ∧ q1 ≠ r1 ∧ q1 ≠ r2 ∧ q2 ≠ r1 ∧ q2 ≠ r2 ∧ r1 ≠ r2 ∧
      Q = {q1, q2, r1, r2} ∧
      C.Adj q1 r1 ∧ C.Adj q1 r2 ∧ C.Adj q2 r1 ∧ C.Adj q2 r2 ∧
      ¬ C.Adj q1 q2 ∧ ¬ C.Adj r1 r2 := by
  obtain ⟨q1, hq1Q⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨r1, r2, hr12, hr_eq⟩ := Finset.card_eq_two.mp (hreg q1 hq1Q)
  have hr1_mem : r1 ∈ Q.filter (C.Adj q1) := hr_eq ▸ by simp
  have hr2_mem : r2 ∈ Q.filter (C.Adj q1) := hr_eq ▸ by simp
  have hr1Q : r1 ∈ Q := (Finset.mem_filter.mp hr1_mem).1
  have hr2Q : r2 ∈ Q := (Finset.mem_filter.mp hr2_mem).1
  have hq1r1 : C.Adj q1 r1 := (Finset.mem_filter.mp hr1_mem).2
  have hq1r2 : C.Adj q1 r2 := (Finset.mem_filter.mp hr2_mem).2
  have hq1_r1 : q1 ≠ r1 := C.ne_of_adj hq1r1
  have hq1_r2 : q1 ≠ r2 := C.ne_of_adj hq1r2
  have hna_r : ¬ C.Adj r1 r2 := not_adj_of_tri ht hq1r1 hq1r2
  have hsub3 : ({q1, r1, r2} : Finset (Fin 11)) ⊆ Q := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({q1, r1, r2} : Finset (Fin 11)).card = 3 := by
    simp [hq1_r1, hq1_r2, hr12]
  have hq2_card : (Q \ {q1, r1, r2}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub3, hQ, hcard3]
  obtain ⟨q2, hq2_eq⟩ := Finset.card_eq_one.mp hq2_card
  have hq2_mem : q2 ∈ Q \ {q1, r1, r2} := hq2_eq ▸ Finset.mem_singleton_self q2
  have hq2Q : q2 ∈ Q := (Finset.mem_sdiff.mp hq2_mem).1
  have hq2_not : q2 ∉ ({q1, r1, r2} : Finset (Fin 11)) := (Finset.mem_sdiff.mp hq2_mem).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq2_not
  have hq12 : q1 ≠ q2 := Ne.symm hq2_not.1
  have hQeq : Q = {q1, q2, r1, r2} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hx3 : x ∈ ({q1, r1, r2} : Finset (Fin 11))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢; tauto
      · have : x ∈ ({q2} : Finset (Fin 11)) := hq2_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hx3⟩
        simp [Finset.mem_singleton.mp this]
    · have h4 : ({q1, q2, r1, r2} : Finset (Fin 11)).card = 4 := by
        simp [hq12, hq1_r1, hq1_r2, hq2_not.2.1, hq2_not.2.2, hr12]
      omega
  have hna_q : ¬ C.Adj q1 q2 := fun hadj => by
    have : q2 ∈ ({r1, r2} : Finset (Fin 11)) := hr_eq ▸ Finset.mem_filter.mpr ⟨hq2Q, hadj⟩
    simp [hq2_not.2.1, hq2_not.2.2] at this
  have hq2r1 : C.Adj q2 r1 := by
    have hsub_r1 : Q.filter (C.Adj r1) ⊆ {q1, q2} := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      have hxQ : x ∈ ({q1, q2, r1, r2} : Finset (Fin 11)) := hQeq ▸ h.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ ⊢
      rcases hxQ with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h.2 (C.loopless.irrefl _)
      · exact absurd h.2 hna_r
    have heq_r1 : Q.filter (C.Adj r1) = {q1, q2} :=
      Finset.eq_of_subset_of_card_le hsub_r1 (by rw [hreg r1 hr1Q, Finset.card_pair hq12])
    exact (Finset.mem_filter.mp (heq_r1.symm ▸ (by simp : q2 ∈ ({q1, q2} : Finset (Fin 11))))).2.symm
  have hq2r2 : C.Adj q2 r2 := by
    have hsub_r2 : Q.filter (C.Adj r2) ⊆ {q1, q2} := by
      intro x hx
      have h := Finset.mem_filter.mp hx
      have hxQ : x ∈ ({q1, q2, r1, r2} : Finset (Fin 11)) := hQeq ▸ h.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ ⊢
      rcases hxQ with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h.2.symm hna_r
      · exact absurd h.2 (C.loopless.irrefl _)
    have heq_r2 : Q.filter (C.Adj r2) = {q1, q2} :=
      Finset.eq_of_subset_of_card_le hsub_r2 (by rw [hreg r2 hr2Q, Finset.card_pair hq12])
    exact (Finset.mem_filter.mp (heq_r2.symm ▸ (by simp : q2 ∈ ({q1, q2} : Finset (Fin 11))))).2.symm
  exact ⟨q1, q2, r1, r2, hq12, hq1_r1, hq1_r2, hq2_not.2.1, hq2_not.2.2, hr12,
    hQeq, hq1r1, hq1r2, hq2r1, hq2r2, hna_q, hna_r⟩

/-- Even degree-sum on an induced finset `B`. -/
private lemma even_sum_deg_on (C : SimpleGraph (Fin 11)) (B : Finset (Fin 11)) :
    Even (∑ b ∈ B, (B.filter (C.Adj b)).card) := by
  let H : SimpleGraph (Fin 11) :=
    { Adj := fun x y => x ∈ B ∧ y ∈ B ∧ C.Adj x y
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => C.loopless.irrefl _ h.2.2⟩ }
  have hsum : ∑ b ∈ B, (B.filter (C.Adj b)).card = ∑ x : Fin 11, H.degree x := by
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [← H.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [H, hb]
    · intro x _ hxB
      rw [← H.card_neighborFinset_eq_degree]
      have : H.neighborFinset x = ∅ := by
        ext y; simp [H, hxB]
      rw [this, Finset.card_empty]
  rw [hsum, H.sum_degrees_eq_twice_card_edges]
  exact ⟨H.edgeFinset.card, by ring⟩

/-- A 2-regular triangle-free 6-vertex set `B` with basepoint `b0 ∈ B` is a 6-cycle
`b0 - b1 - b2 - b3 - b4 - b5 - b0` with independent triple `{b0, b2, b4}`. -/
private lemma six_cycle_of_two_reg {C : SimpleGraph (Fin 11)} (ht : C.CliqueFree 3)
    (B : Finset (Fin 11)) (hB : B.card = 6)
    (hreg : ∀ b ∈ B, (B.filter (C.Adj b)).card = 2)
    (b0 : Fin 11) (hb0 : b0 ∈ B) :
    ∃ b1 b2 b3 b4 b5 : Fin 11,
      b1 ∈ B ∧ b2 ∈ B ∧ b3 ∈ B ∧ b4 ∈ B ∧ b5 ∈ B ∧
      b0 ≠ b2 ∧ b0 ≠ b4 ∧ b2 ≠ b4 ∧
      C.Adj b0 b1 ∧ C.Adj b1 b2 ∧ C.Adj b2 b3 ∧ C.Adj b3 b4 ∧ C.Adj b4 b5 ∧
      ¬ C.Adj b0 b2 ∧ ¬ C.Adj b0 b4 ∧ ¬ C.Adj b2 b4 := by
  obtain ⟨b1, b5, h15, hN0⟩ := Finset.card_eq_two.mp (hreg b0 hb0)
  have hb1m : b1 ∈ B.filter (C.Adj b0) := hN0 ▸ by simp
  have hb5m : b5 ∈ B.filter (C.Adj b0) := hN0 ▸ by simp
  have hb1 : b1 ∈ B := (Finset.mem_filter.mp hb1m).1
  have hb5 : b5 ∈ B := (Finset.mem_filter.mp hb5m).1
  have h01a : C.Adj b0 b1 := (Finset.mem_filter.mp hb1m).2
  have h05a : C.Adj b0 b5 := (Finset.mem_filter.mp hb5m).2
  have hna15 : ¬ C.Adj b1 b5 := not_adj_of_tri ht h01a h05a
  have h01 : b0 ≠ b1 := C.ne_of_adj h01a
  have h05 : b0 ≠ b5 := C.ne_of_adj h05a
  have hN1_er : ((B.filter (C.Adj b1)).erase b0).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb0, h01a.symm⟩), hreg b1 hb1]
  obtain ⟨b2, hN1_eq⟩ := Finset.card_eq_one.mp hN1_er
  have hb2m := Finset.mem_erase.mp (hN1_eq ▸ Finset.mem_singleton_self b2)
  have h20 : b2 ≠ b0 := hb2m.1
  have hb2 : b2 ∈ B := (Finset.mem_filter.mp hb2m.2).1
  have h12a : C.Adj b1 b2 := (Finset.mem_filter.mp hb2m.2).2
  have h12 : b1 ≠ b2 := C.ne_of_adj h12a
  have h25 : b2 ≠ b5 := fun h => hna15 (h ▸ h12a)
  have hN5_er : ((B.filter (C.Adj b5)).erase b0).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb0, h05a.symm⟩), hreg b5 hb5]
  obtain ⟨b4, hN5_eq⟩ := Finset.card_eq_one.mp hN5_er
  have hb4m := Finset.mem_erase.mp (hN5_eq ▸ Finset.mem_singleton_self b4)
  have h40 : b4 ≠ b0 := hb4m.1
  have hb4 : b4 ∈ B := (Finset.mem_filter.mp hb4m.2).1
  have h54a : C.Adj b5 b4 := (Finset.mem_filter.mp hb4m.2).2
  have h45 : b4 ≠ b5 := (C.ne_of_adj h54a).symm
  have h41 : b4 ≠ b1 := fun h => hna15 (h ▸ h54a).symm
  -- Show b2 ≠ b4: otherwise {b0, b1, b2, b5} is closed and the remaining 2 vertices of B can't have deg 2
  have h24 : b2 ≠ b4 := by
    intro h24eq
    subst h24eq
    let K : Finset (Fin 11) := {b0, b1, b2, b5}
    have hKsub : K ⊆ B := by
      intro x hx; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hK4 : K.card = 4 := by simp [K, h01, h20.symm, h05, h12, h15, h25]
    have hrem2 : (B \ K).card = 2 := by rw [Finset.card_sdiff_of_subset hKsub, hB, hK4]
    obtain ⟨u, v, huv, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hu_mem : u ∈ B \ K := hrem_eq ▸ by simp
    have huB : u ∈ B := (Finset.mem_sdiff.mp hu_mem).1
    have huK : u ∉ K := (Finset.mem_sdiff.mp hu_mem).2
    have hN2_eq : B.filter (C.Adj b2) = {b1, b5} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hx15
        have hsub : ({b1, b5, x} : Finset (Fin 11)) ⊆ B.filter (C.Adj b2) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hb1, h12a.symm⟩
          · exact Finset.mem_filter.mpr ⟨hb5, h54a.symm⟩
          · exact hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx15
        have h3 : ({b1, b5, x} : Finset (Fin 11)).card = 3 := by
          simp [h15, Ne.symm hx15.1, Ne.symm hx15.2]
        have := Finset.card_le_card hsub
        rw [h3, hreg b2 hb2] at this
        omega
      · rw [Finset.card_pair h15, hreg b2 hb2]
    have hsub_u : B.filter (C.Adj u) ⊆ {v} := by
      intro z hz
      have hzm := Finset.mem_filter.mp hz
      rw [Finset.mem_singleton]
      by_cases hzK : z ∈ K
      · exfalso
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hzK
        rcases hzK with rfl | rfl | rfl | rfl
        · have : u ∈ ({b1, b5} : Finset (Fin 11)) := hN0 ▸ Finset.mem_filter.mpr ⟨huB, hzm.2.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> exact huK (by simp [K])
        · have : u ∈ ({b2} : Finset (Fin 11)) := hN1_eq ▸ Finset.mem_erase.mpr
            ⟨fun h => huK (by simp [K, h]), Finset.mem_filter.mpr ⟨huB, hzm.2.symm⟩⟩
          exact huK (by simp [K, Finset.mem_singleton.mp this])
        · have : u ∈ ({b1, b5} : Finset (Fin 11)) := hN2_eq ▸ Finset.mem_filter.mpr ⟨huB, hzm.2.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> exact huK (by simp [K])
        · have : u ∈ ({b2} : Finset (Fin 11)) := hN5_eq ▸ Finset.mem_erase.mpr
            ⟨fun h => huK (by simp [K, h]), Finset.mem_filter.mpr ⟨huB, hzm.2.symm⟩⟩
          exact huK (by simp [K, Finset.mem_singleton.mp this])
      · have : z ∈ ({u, v} : Finset (Fin 11)) := hrem_eq ▸ Finset.mem_sdiff.mpr ⟨hzm.1, hzK⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left (C.ne_of_adj hzm.2).symm
    have := Finset.card_le_card hsub_u
    rw [hreg u huB, Finset.card_singleton] at this
    omega
  -- Now {b0, b1, b2, b4, b5} has card 5, leaving a unique 6th vertex b3 ∈ B
  let K5 : Finset (Fin 11) := {b0, b1, b2, b4, b5}
  have hK5sub : K5 ⊆ B := by
    intro x hx; simp only [K5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hK5card : K5.card = 5 := by
    simp [K5, h01, h20.symm, h40.symm, h05, h12, h41.symm, h15, h24, h25, h45]
  have hb3_card : (B \ K5).card = 1 := by rw [Finset.card_sdiff_of_subset hK5sub, hB, hK5card]
  obtain ⟨b3, hb3_eq⟩ := Finset.card_eq_one.mp hb3_card
  have hb3_mem : b3 ∈ B \ K5 := hb3_eq ▸ Finset.mem_singleton_self b3
  have hb3 : b3 ∈ B := (Finset.mem_sdiff.mp hb3_mem).1
  have hb3K5 : b3 ∉ K5 := (Finset.mem_sdiff.mp hb3_mem).2
  have hBeq : B = insert b3 K5 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hxK : x ∈ K5
      · exact Finset.mem_insert_of_mem hxK
      · have : x ∈ ({b3} : Finset (Fin 11)) := hb3_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxK⟩
        rw [Finset.mem_singleton.mp this]
        exact Finset.mem_insert_self _ _
    · rw [Finset.card_insert_of_notMem hb3K5, hK5card, hB]
  have hsub_b3 : B.filter (C.Adj b3) ⊆ {b2, b4} := by
    intro z hz
    have hzm := Finset.mem_filter.mp hz
    have hzB : z ∈ insert b3 K5 := hBeq ▸ hzm.1
    simp only [K5, Finset.mem_insert, Finset.mem_singleton] at hzB ⊢
    rcases hzB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hzm.2 (C.loopless.irrefl _)
    · exfalso
      have : b3 ∈ ({b1, b5} : Finset (Fin 11)) := hN0 ▸ Finset.mem_filter.mpr ⟨hb3, hzm.2.symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> exact hb3K5 (by simp [K5])
    · exfalso
      have : b3 ∈ ({b2} : Finset (Fin 11)) := hN1_eq ▸ Finset.mem_erase.mpr
        ⟨fun h => hb3K5 (by simp [K5, h]), Finset.mem_filter.mpr ⟨hb3, hzm.2.symm⟩⟩
      exact hb3K5 (by simp [K5, Finset.mem_singleton.mp this])
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have : b3 ∈ ({b2} : Finset (Fin 11)) := by
        have := hN5_eq ▸ Finset.mem_erase.mpr
          ⟨fun h => hb3K5 (by simp [K5, h]), Finset.mem_filter.mpr ⟨hb3, hzm.2.symm⟩⟩
        exact absurd (Finset.mem_singleton.mp this) (fun h => hb3K5 (by simp [K5, h]))
      exact hb3K5 (by simp [K5, Finset.mem_singleton.mp this])
  have hN3_eq : B.filter (C.Adj b3) = {b2, b4} :=
    Finset.eq_of_subset_of_card_le hsub_b3 (by rw [hreg b3 hb3, Finset.card_pair h24])
  have h23a : C.Adj b2 b3 :=
    (Finset.mem_filter.mp (hN3_eq.symm ▸ (by simp : b2 ∈ ({b2, b4} : Finset (Fin 11))))).2.symm
  have h34a : C.Adj b3 b4 :=
    (Finset.mem_filter.mp (hN3_eq.symm ▸ (by simp : b4 ∈ ({b2, b4} : Finset (Fin 11))))).2
  have hna02 : ¬ C.Adj b0 b2 := fun hadj => by
    have : b2 ∈ ({b1, b5} : Finset (Fin 11)) := hN0 ▸ Finset.mem_filter.mpr ⟨hb2, hadj⟩
    simp [h12.symm, h25] at this
  have hna04 : ¬ C.Adj b0 b4 := fun hadj => by
    have : b4 ∈ ({b1, b5} : Finset (Fin 11)) := hN0 ▸ Finset.mem_filter.mpr ⟨hb4, hadj⟩
    simp [h41, h45] at this
  have hna24 : ¬ C.Adj b2 b4 := not_adj_of_tri ht h23a.symm h34a
  exact ⟨b1, b2, b3, b4, b5, hb1, hb2, hb3, hb4, hb5, h20.symm, h40.symm, h24,
    h01a, h12a, h23a, h34a, h54a.symm, hna02, hna04, hna24⟩

/-- Helper for two disjoint 2-subsets of a 4-set `A`: complement is forced. -/
private lemma eq_sdiff_of_disj_card2 {A X Y : Finset (Fin 11)}
    (hA : A.card = 4) (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hX : X.card = 2) (hY : Y.card = 2) (hdisj : Disjoint X Y) : Y = A \ X := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    exact Finset.mem_sdiff.mpr ⟨hYA hz, Finset.disjoint_right.mp hdisj hz⟩
  · rw [Finset.card_sdiff_of_subset hXA, hA, hX, hY]

/-- Helper for Case 3: `b1, b2 ∈ B` with `d_A(b1) = 1`, `d_A(b2) = 1` gives `T6 ⊑ Cᶜ`. -/
private lemma embed_T6_of_two_deg1 {C : SimpleGraph (Fin 11)} (ht : C.CliqueFree 3)
    {A : Finset (Fin 11)} (hA : A.card = 4) (hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y)
    {b1 b2 : Fin 11} (h12 : b1 ≠ b2) (hb1A : b1 ∉ A) (hb2A : b2 ∉ A)
    (hd1 : (A.filter (C.Adj b1)).card = 1) (hd2 : (A.filter (C.Adj b2)).card = 1) :
    T6 ⊑ Cᶜ := by
  obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp hd1
  obtain ⟨a2, ha2_eq⟩ := Finset.card_eq_one.mp hd2
  have ha1m := Finset.mem_filter.mp (ha1_eq ▸ Finset.mem_singleton_self a1)
  have ha2m := Finset.mem_filter.mp (ha2_eq ▸ Finset.mem_singleton_self a2)
  have hna1 : ∀ a ∈ A, a ≠ a1 → ¬ C.Adj b1 a := fun a ha hne hadj =>
    hne (Finset.mem_singleton.mp (ha1_eq ▸ Finset.mem_filter.mpr ⟨ha, hadj⟩))
  have hna2 : ∀ a ∈ A, a ≠ a2 → ¬ C.Adj b2 a := fun a ha hne hadj =>
    hne (Finset.mem_singleton.mp (ha2_eq ▸ Finset.mem_filter.mpr ⟨ha, hadj⟩))
  by_cases ha12 : a1 = a2
  · subst ha12
    have hnab12 : ¬ C.Adj b1 b2 := not_adj_of_tri ht ha1m.2.symm ha2m.2.symm
    have hA3 : (A.erase a1).card = 3 := by rw [Finset.card_erase_of_mem ha1m.1, hA]
    obtain ⟨a', a3, a4, ha'3, ha'4, h34, hAeq⟩ := Finset.card_eq_three.mp hA3
    have mem_er : ∀ z ∈ ({a', a3, a4} : Finset (Fin 11)), z ∈ A ∧ z ≠ a1 := fun z hz => by
      have h := Finset.mem_erase.mp (hAeq ▸ hz); exact ⟨h.2, h.1⟩
    have ha' := mem_er a' (by simp)
    have ha3 := mem_er a3 (by simp)
    have ha4 := mem_er a4 (by simp)
    exact embed_T6_six b1 a1 b2 a' a3 a4
      (fun h => hb1A (h ▸ ha1m.1)) h12 (fun h => hb1A (h ▸ ha'.1))
      (fun h => hb1A (h ▸ ha3.1)) (fun h => hb1A (h ▸ ha4.1))
      (fun h => hb2A (h ▸ ha1m.1)) ha'.2.symm ha3.2.symm ha4.2.symm
      (fun h => hb2A (h ▸ ha'.1)) (fun h => hb2A (h ▸ ha3.1)) (fun h => hb2A (h ▸ ha4.1))
      ha'3 ha'4 h34
      hnab12 (hna1 a' ha'.1 ha'.2) (hAind a1 ha1m.1 a' ha'.1)
      (hAind a3 ha3.1 a4 ha4.1)
      (fun h => hna1 a3 ha3.1 ha3.2 h.symm) (hAind a3 ha3.1 a1 ha1m.1)
      (fun h => hna2 a3 ha3.1 ha3.2 h.symm) (hAind a3 ha3.1 a' ha'.1)
      (fun h => hna1 a4 ha4.1 ha4.2 h.symm) (hAind a4 ha4.1 a1 ha1m.1)
      (fun h => hna2 a4 ha4.1 ha4.2 h.symm) (hAind a4 ha4.1 a' ha'.1)
  · have hA2 : ((A.erase a1).erase a2).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha12, ha2m.1⟩),
          Finset.card_erase_of_mem ha1m.1, hA]
    obtain ⟨a3, a4, h34, hAeq⟩ := Finset.card_eq_two.mp hA2
    have mem_er : ∀ z ∈ ({a3, a4} : Finset (Fin 11)), z ∈ A ∧ z ≠ a1 ∧ z ≠ a2 := fun z hz => by
      have h1 := Finset.mem_erase.mp (hAeq ▸ hz)
      have h2 := Finset.mem_erase.mp h1.2
      exact ⟨h2.2, h2.1, h1.1⟩
    have ha3 := mem_er a3 (by simp)
    have ha4 := mem_er a4 (by simp)
    exact embed_T6_six a1 b1 b2 a2 a3 a4
      (fun h => hb1A (h ▸ ha1m.1)) (fun h => hb2A (h ▸ ha1m.1)) ha12
      ha3.2.1.symm ha4.2.1.symm
      h12 (fun h => hb1A (h ▸ ha2m.1)) (fun h => hb1A (h ▸ ha3.1)) (fun h => hb1A (h ▸ ha4.1))
      (fun h => hb2A (h ▸ ha2m.1)) (fun h => hb2A (h ▸ ha3.1)) (fun h => hb2A (h ▸ ha4.1))
      ha3.2.2.symm ha4.2.2.symm h34
      (fun h => hna2 a1 ha1m.1 ha12 h.symm) (hAind a1 ha1m.1 a2 ha2m.1) (hna1 a2 ha2m.1 (Ne.symm ha12))
      (hAind a3 ha3.1 a4 ha4.1)
      (hAind a3 ha3.1 a1 ha1m.1) (fun h => hna1 a3 ha3.1 ha3.2.1 h.symm)
      (fun h => hna2 a3 ha3.1 ha3.2.2 h.symm) (hAind a3 ha3.1 a2 ha2m.1)
      (hAind a4 ha4.1 a1 ha1m.1) (fun h => hna1 a4 ha4.1 ha4.2.1 h.symm)
      (fun h => hna2 a4 ha4.1 ha4.2.2 h.symm) (hAind a4 ha4.1 a2 ha2m.1)

/-- Main universality theorem: every triangle-free graph on 11 vertices embeds `T6 = K_6 - P_4` in `Cᶜ`. -/
private theorem T6_universal (C : SimpleGraph (Fin 11)) (ht : C.CliqueFree 3) : T6 ⊑ Cᶜ := by
  -- Case 1: some vertex has degree ≥ 5 -> its neighborhood contains an independent 5-set.
  by_cases h5 : ∃ v : Fin 11, 5 ≤ C.degree v
  · obtain ⟨v, hv⟩ := h5
    have hN : 5 ≤ (C.neighborFinset v).card := by rwa [C.card_neighborFinset_eq_degree]
    obtain ⟨I, hIN, hI5⟩ := Finset.exists_subset_card_eq hN
    apply embed_T6_of_indep5 ht I hI5
    intro x hx y hy
    exact not_adj_of_tri ht ((C.mem_neighborFinset v x).mp (hIN hx))
      ((C.mem_neighborFinset v y).mp (hIN hy))
  push Not at h5
  -- Now every vertex has degree ≤ 4.
  -- Case 2: every vertex has degree ≤ 3.
  by_cases h3 : ∀ v : Fin 11, C.degree v ≤ 3
  · -- Since 11 is odd, ∑ deg = 2|E| cannot be 33, so some vertex v1 has degree ≤ 2.
    have hex2 : ∃ v1 : Fin 11, C.degree v1 ≤ 2 := by
      by_contra! hge
      have heq3 : ∀ v : Fin 11, C.degree v = 3 := fun v => by have := h3 v; have := hge v; omega
      have hsum : ∑ v : Fin 11, C.degree v = 33 := by
        simp [heq3]
      rw [C.sum_degrees_eq_twice_card_edges] at hsum
      omega
    obtain ⟨v1, hv1⟩ := hex2
    let H := Finset.univ.filter (fun x : Fin 11 => x ≠ v1 ∧ ¬ C.Adj v1 x)
    have hH_card : 8 ≤ H.card := by
      have hunion : H ∪ insert v1 (C.neighborFinset v1) = Finset.univ := by
        ext x; simp [H, C.mem_neighborFinset]; tauto
      have hdisj : Disjoint H (insert v1 (C.neighborFinset v1)) := by
        rw [Finset.disjoint_left]
        intro x hx
        have hxm := (Finset.mem_filter.mp hx).2
        simp [C.mem_neighborFinset, hxm.1, hxm.2]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem (C.notMem_neighborFinset_self v1),
          C.card_neighborFinset_eq_degree] at hsum
      omega
    obtain ⟨u, huH⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hu_prop := (Finset.mem_filter.mp huH).2
    let NH := H.filter (C.Adj u)
    let R := H.filter (fun x => x ≠ u ∧ ¬ C.Adj u x)
    have hNH_le : NH.card ≤ 3 := by
      have hsub : NH ⊆ C.neighborFinset u := fun x hx =>
        (C.mem_neighborFinset u x).mpr (Finset.mem_filter.mp hx).2
      exact (Finset.card_le_card hsub).trans (by rw [C.card_neighborFinset_eq_degree]; exact h3 u)
    have hR_sum : R.card + NH.card + 1 = H.card := by
      have hun : R ∪ insert u NH = H := by
        ext x; simp only [R, NH, Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _, _⟩ | rfl | ⟨hx, _⟩) <;> assumption
        · intro hx
          by_cases hxu : x = u
          · exact Or.inr (Or.inl hxu)
          · by_cases hadj : C.Adj u x
            · exact Or.inr (Or.inr ⟨hx, hadj⟩)
            · exact Or.inl ⟨hx, hxu, hadj⟩
      have hdisj : Disjoint R (insert u NH) := by
        rw [Finset.disjoint_left]
        intro x hx
        have hxm := (Finset.mem_filter.mp hx).2
        simp [NH, hxm.1, hxm.2]
      have huNH : u ∉ NH := fun h => C.loopless.irrefl u (Finset.mem_filter.mp h).2
      have := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_insert_of_notMem huNH] at this
      omega
    have hR4 : 4 ≤ R.card := by omega
    obtain ⟨Q, hQR, hQ4⟩ := Finset.exists_subset_card_eq hR4
    have hv1Q : v1 ∉ Q := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp (hQR h)).1).2.1 rfl
    have huQ : u ∉ Q := fun h => (Finset.mem_filter.mp (hQR h)).2.1 rfl
    have hiso : ∀ q ∈ Q, ¬ C.Adj v1 q ∧ ¬ C.Adj u q := fun q hq =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (hQR hq)).1).2.2,
       (Finset.mem_filter.mp (hQR hq)).2.2⟩
    by_cases hC4 : ∀ q ∈ Q, (Q.filter (C.Adj q)).card = 2
    · obtain ⟨q1, q2, r1, r2, hq12, hq1r1_ne, hq1r2_ne, hq2r1_ne, hq2r2_ne, hr12,
        hQeq, hq1r1, hq1r2, hq2r1, hq2r2, hna_q, hna_r⟩ := c4_bipartition ht Q hQ4 hC4
      by_cases hR5 : 5 ≤ R.card
      · have hRQ : 1 ≤ (R \ Q).card := by rw [Finset.card_sdiff_of_subset hQR, hQ4]; omega
        obtain ⟨w, hwRQ⟩ := Finset.card_pos.mp (by omega : 0 < (R \ Q).card)
        have hwR : w ∈ R := (Finset.mem_sdiff.mp hwRQ).1
        have hwQ : w ∉ Q := (Finset.mem_sdiff.mp hwRQ).2
        have hw_v1 : ¬ C.Adj v1 w := (Finset.mem_filter.mp (Finset.mem_filter.mp hwR).1).2.2
        have hw_v1_ne : w ≠ v1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hwR).1).2.1
        have hw_u : ¬ C.Adj u w := (Finset.mem_filter.mp hwR).2.2
        have hw_u_ne : w ≠ u := (Finset.mem_filter.mp hwR).2.1
        have hdisj_w : (¬ C.Adj w q1 ∧ ¬ C.Adj w q2) ∨ (¬ C.Adj w r1 ∧ ¬ C.Adj w r2) := by
          by_contra! h
          obtain ⟨h1, h2⟩ := h
          by_cases hq1w : C.Adj w q1
          · by_cases hr1w : C.Adj w r1
            · exact not_adj_of_tri ht hq1w hr1w hq1r1
            · exact not_adj_of_tri ht hq1w (h2 hr1w) hq1r2
          · have hq2w := h1 hq1w
            by_cases hr1w : C.Adj w r1
            · exact not_adj_of_tri ht hq2w hr1w hq2r1
            · exact not_adj_of_tri ht hq2w (h2 hr1w) hq2r2
        have mem_q1 : q1 ∈ Q := hQeq ▸ by simp
        have mem_q2 : q2 ∈ Q := hQeq ▸ by simp
        have mem_r1 : r1 ∈ Q := hQeq ▸ by simp
        have mem_r2 : r2 ∈ Q := hQeq ▸ by simp
        rcases hdisj_w with ⟨hwq1, hwq2⟩ | ⟨hwr1, hwr2⟩
        · exact embed_T6_of_five_indep ht v1 u w q1 q2
            hu_prop.1.symm hw_v1_ne.symm (fun h => hv1Q (h ▸ mem_q1)) (fun h => hv1Q (h ▸ mem_q2))
            hw_u_ne.symm (fun h => huQ (h ▸ mem_q1)) (fun h => huQ (h ▸ mem_q2))
            (fun h => hwQ (h ▸ mem_q1)) (fun h => hwQ (h ▸ mem_q2)) hq12
            hu_prop.2 hw_v1 (hiso q1 mem_q1).1 (hiso q2 mem_q2).1
            hw_u (hiso q1 mem_q1).2 (hiso q2 mem_q2).2 hwq1 hwq2 hna_q
        · exact embed_T6_of_five_indep ht v1 u w r1 r2
            hu_prop.1.symm hw_v1_ne.symm (fun h => hv1Q (h ▸ mem_r1)) (fun h => hv1Q (h ▸ mem_r2))
            hw_u_ne.symm (fun h => huQ (h ▸ mem_r1)) (fun h => huQ (h ▸ mem_r2))
            (fun h => hwQ (h ▸ mem_r1)) (fun h => hwQ (h ▸ mem_r2)) hr12
            hu_prop.2 hw_v1 (hiso r1 mem_r1).1 (hiso r2 mem_r2).1
            hw_u (hiso r1 mem_r1).2 (hiso r2 mem_r2).2 hwr1 hwr2 hna_r
      · -- R.card = 4, so NH.card = 3. Each of q1, q2 has 2 neighbors in Q (disjoint from NH) and deg ≤ 3,
        -- hence ≤ 1 neighbor in NH. Thus some z ∈ NH misses both q1 and q2!
        have hNH3 : NH.card = 3 := by omega
        have hq1_NH : (NH.filter (C.Adj q1)).card ≤ 1 := by
          have hdisj : Disjoint (NH.filter (C.Adj q1)) {r1, r2} := by
            rw [Finset.disjoint_left]
            intro x hx hx12
            have hxNH := (Finset.mem_filter.mp hx).1
            have hxQ : x ∈ Q := hQeq ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 ⊢; tauto)
            exact (Finset.mem_filter.mp (hQR hxQ)).2.2 (Finset.mem_filter.mp hxNH).2
          have hsub : NH.filter (C.Adj q1) ∪ {r1, r2} ⊆ C.neighborFinset q1 := by
            intro x hx
            rw [C.mem_neighborFinset]
            rcases Finset.mem_union.mp hx with h | h
            · exact (Finset.mem_filter.mp h).2
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hr12,
              C.card_neighborFinset_eq_degree] at hle
          have := h3 q1
          omega
        have hq2_NH : (NH.filter (C.Adj q2)).card ≤ 1 := by
          have hdisj : Disjoint (NH.filter (C.Adj q2)) {r1, r2} := by
            rw [Finset.disjoint_left]
            intro x hx hx12
            have hxNH := (Finset.mem_filter.mp hx).1
            have hxQ : x ∈ Q := hQeq ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 ⊢; tauto)
            exact (Finset.mem_filter.mp (hQR hxQ)).2.2 (Finset.mem_filter.mp hxNH).2
          have hsub : NH.filter (C.Adj q2) ∪ {r1, r2} ⊆ C.neighborFinset q2 := by
            intro x hx
            rw [C.mem_neighborFinset]
            rcases Finset.mem_union.mp hx with h | h
            · exact (Finset.mem_filter.mp h).2
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hr12,
              C.card_neighborFinset_eq_degree] at hle
          have := h3 q2
          omega
        have hex_z : ∃ z ∈ NH, ¬ C.Adj q1 z ∧ ¬ C.Adj q2 z := by
          have hcard_u := Finset.card_union_le (NH.filter (C.Adj q1)) (NH.filter (C.Adj q2))
          have hsub : NH.filter (C.Adj q1) ∪ NH.filter (C.Adj q2) ⊆ NH :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hpos : 0 < (NH \ (NH.filter (C.Adj q1) ∪ NH.filter (C.Adj q2))).card := by
            rw [Finset.card_sdiff_of_subset hsub]; omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
          obtain ⟨hzNH, hznot⟩ := Finset.mem_sdiff.mp hz
          simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hznot
          exact ⟨z, hzNH, hznot.1 hzNH, hznot.2 hzNH⟩
        obtain ⟨z, hzNH, hna_q1z, hna_q2z⟩ := hex_z
        obtain ⟨y1, y2, hy12, hNH_er⟩ := Finset.card_eq_two.mp (show (NH.erase z).card = 2 by
          rw [Finset.card_erase_of_mem hzNH, hNH3])
        have hy1_er : y1 ∈ NH.erase z := hNH_er ▸ by simp
        have hy2_er : y2 ∈ NH.erase z := hNH_er ▸ by simp
        have hy1NH : y1 ∈ NH := (Finset.mem_erase.mp hy1_er).2
        have hy2NH : y2 ∈ NH := (Finset.mem_erase.mp hy2_er).2
        have hz_y1 : y1 ≠ z := (Finset.mem_erase.mp hy1_er).1
        have hz_y2 : y2 ≠ z := (Finset.mem_erase.mp hy2_er).1
        have hNH_ind : ∀ a ∈ NH, ∀ b ∈ NH, ¬ C.Adj a b := fun a ha b hb =>
          not_adj_of_tri ht (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        have hNH_no_v1 : ∀ a ∈ NH, a ≠ v1 ∧ ¬ C.Adj v1 a := fun a ha =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have hNH_disj_Q : ∀ a ∈ NH, ∀ q ∈ Q, a ≠ q := fun a ha q hq h =>
          (Finset.mem_filter.mp (hQR hq)).2.2 (h ▸ (Finset.mem_filter.mp ha).2)
        have mem_q1 : q1 ∈ Q := hQeq ▸ by simp
        have mem_q2 : q2 ∈ Q := hQeq ▸ by simp
        let Q' : Finset (Fin 11) := {q1, q2, y1, y2}
        have hQ'4 : Q'.card = 4 := by
          simp [Q', hq12, (hNH_disj_Q y1 hy1NH q1 mem_q1).symm, (hNH_disj_Q y2 hy2NH q1 mem_q1).symm,
            (hNH_disj_Q y1 hy1NH q2 mem_q2).symm, (hNH_disj_Q y2 hy2NH q2 mem_q2).symm, hy12]
        have hv1_q1 : v1 ≠ q1 := fun h => hv1Q (h ▸ mem_q1)
        have hv1_q2 : v1 ≠ q2 := fun h => hv1Q (h ▸ mem_q2)
        apply embed_T6_of_pair_and_quad ht v1 z Q'
          (hNH_no_v1 z hzNH).1.symm (hNH_no_v1 z hzNH).2 hQ'4
          (by simp [Q', hv1_q1, hv1_q2, (hNH_no_v1 y1 hy1NH).1.symm, (hNH_no_v1 y2 hy2NH).1.symm])
          (by simp [Q', hNH_disj_Q z hzNH q1 mem_q1, hNH_disj_Q z hzNH q2 mem_q2, hz_y1.symm, hz_y2.symm])
          (by
            intro q hq
            simp only [Q', Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · exact ⟨(hiso q mem_q1).1, fun h => hna_q1z h.symm⟩
            · exact ⟨(hiso q mem_q2).1, fun h => hna_q2z h.symm⟩
            · exact ⟨(hNH_no_v1 q hy1NH).2, hNH_ind z hzNH q hy1NH⟩
            · exact ⟨(hNH_no_v1 q hy2NH).2, hNH_ind z hzNH q hy2NH⟩)
        intro hreg'
        have hq1_deg2 := hreg' q1 (by simp [Q'])
        have hsub : Q'.filter (C.Adj q1) ⊆ NH.filter (C.Adj q1) := by
          intro x hx
          have hxm := Finset.mem_filter.mp hx
          have hxQ' : x ∈ Q' := hxm.1
          simp only [Q', Finset.mem_insert, Finset.mem_singleton] at hxQ'
          rcases hxQ' with rfl | rfl | rfl | rfl
          · exact absurd hxm.2 (C.loopless.irrefl _)
          · exact absurd hxm.2 hna_q
          · exact Finset.mem_filter.mpr ⟨hy1NH, hxm.2⟩
          · exact Finset.mem_filter.mpr ⟨hy2NH, hxm.2⟩
        have := Finset.card_le_card hsub
        omega
    · exact embed_T6_of_pair_and_quad ht v1 u Q hu_prop.1.symm hu_prop.2 hQ4 hv1Q huQ hiso hC4
  -- Case 3: maximum degree is 4!
  push Not at h3
  obtain ⟨v, hv_gt⟩ := h3
  have hv4 : C.degree v = 4 := by have := h5 v; omega
  let A := C.neighborFinset v
  have hA4 : A.card = 4 := by rw [C.card_neighborFinset_eq_degree, hv4]
  have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y := fun x hx y hy =>
    not_adj_of_tri ht ((C.mem_neighborFinset v x).mp hx) ((C.mem_neighborFinset v y).mp hy)
  let B := Finset.univ.filter (fun x : Fin 11 => x ≠ v ∧ ¬ C.Adj v x)
  have hB6 : B.card = 6 := by
    have hun : B ∪ insert v A = Finset.univ := by
      ext x; simp [B, A, C.mem_neighborFinset]; tauto
    have hdisj : Disjoint B (insert v A) := by
      rw [Finset.disjoint_left]
      intro x hx
      have hxm := (Finset.mem_filter.mp hx).2
      simp [A, C.mem_neighborFinset, hxm.1, hxm.2]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (C.notMem_neighborFinset_self v), hA4] at hsum
    omega
  have hBA_disj : ∀ b ∈ B, b ∉ A := fun b hb h =>
    (Finset.mem_filter.mp hb).2.2 ((C.mem_neighborFinset v b).mp h)
  have hdeg_split : ∀ b ∈ B, (A.filter (C.Adj b)).card + (B.filter (C.Adj b)).card ≤ 4 := by
    intro b hb
    have hdisj : Disjoint (A.filter (C.Adj b)) (B.filter (C.Adj b)) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact hBA_disj x (Finset.mem_filter.mp hxB).1 (Finset.mem_filter.mp hxA).1
    have hsub : A.filter (C.Adj b) ∪ B.filter (C.Adj b) ⊆ C.neighborFinset b := by
      intro x hx
      rw [C.mem_neighborFinset]
      rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, C.card_neighborFinset_eq_degree] at hle
    have := h5 b
    omega
  -- Subcase 3.1: some b ∈ B has no neighbor in A -> A ∪ {b} is independent of size 5
  by_cases h0 : ∃ b ∈ B, (A.filter (C.Adj b)).card = 0
  · obtain ⟨b, hbB, hb0⟩ := h0
    have hnab : ∀ a ∈ A, ¬ C.Adj b a := fun a ha hadj => by
      have := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hadj⟩⟩
      omega
    apply embed_T6_of_indep5 ht (insert b A) (by rw [Finset.card_insert_of_notMem (hBA_disj b hbB), hA4])
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact C.loopless.irrefl _
      · exact hnab y hyA
    · rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact fun h => hnab x hxA h.symm
      · exact hAind x hxA y hyA
  push Not at h0
  -- Subcase 3.2: two distinct vertices in B have d_A = 1
  by_cases htwo1 : ∃ b1 ∈ B, ∃ b2 ∈ B, b1 ≠ b2 ∧
      (A.filter (C.Adj b1)).card = 1 ∧ (A.filter (C.Adj b2)).card = 1
  · obtain ⟨b1, hb1, b2, hb2, h12, hd1, hd2⟩ := htwo1
    exact embed_T6_of_two_deg1 ht hA4 hAind h12 (hBA_disj b1 hb1) (hBA_disj b2 hb2) hd1 hd2
  push Not at htwo1
  -- Subcase 3.3: some w ∈ B and iso ∈ B.erase w with iso isolated in B.erase w and remaining 4 not C_4
  by_cases hdrop : ∃ w ∈ B, ∃ iso ∈ B.erase w,
      (∀ y ∈ B.erase w, ¬ C.Adj iso y) ∧
      ¬ ∀ q ∈ (B.erase w).erase iso, (((B.erase w).erase iso).filter (C.Adj q)).card = 2
  · obtain ⟨w, hwB, iso, hiso, hiso_na, hnotC4⟩ := hdrop
    have hisoB : iso ∈ B := Finset.mem_of_mem_erase hiso
    have hiso_ne_v : v ≠ iso := (Finset.mem_filter.mp hisoB).2.1.symm
    have hiso_na_v : ¬ C.Adj v iso := (Finset.mem_filter.mp hisoB).2.2
    let Q := (B.erase w).erase iso
    have hQ4 : Q.card = 4 := by
      rw [Finset.card_erase_of_mem hiso, Finset.card_erase_of_mem hwB, hB6]
    have hvQ : v ∉ Q := fun h =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).2.1 rfl
    have hisoQ : iso ∉ Q := Finset.notMem_erase _ _
    apply embed_T6_of_pair_and_quad ht v iso Q hiso_ne_v hiso_na_v hQ4 hvQ hisoQ _ hnotC4
    intro q hq
    have hqBw : q ∈ B.erase w := Finset.mem_of_mem_erase hq
    exact ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hqBw)).2.2, hiso_na q hqBw⟩
  push Not at hdrop
  -- Now no vertex of B has d_B = 0 (else deleting any other vertex leaves a 2-regular 4-set, impossible on 5 verts!)
  have hdB_pos : ∀ x ∈ B, 1 ≤ (B.filter (C.Adj x)).card := by
    intro x hxB
    by_contra! hlt
    have hx0 : ∀ y ∈ B, ¬ C.Adj x y := fun y hy hadj => by
      have := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
      omega
    let B' := B.erase x
    have hB'5 : B'.card = 5 := by rw [Finset.card_erase_of_mem hxB, hB6]
    have hreg_drop : ∀ w ∈ B', ∀ q ∈ B'.erase w, ((B'.erase w).filter (C.Adj q)).card = 2 := by
      intro w hw q hq
      have hwB : w ∈ B := Finset.mem_of_mem_erase hw
      have hxw : x ≠ w := (Finset.mem_erase.mp hw).1.symm
      have hxBw : x ∈ B.erase w := Finset.mem_erase.mpr ⟨hxw, hxB⟩
      have heq_er : B'.erase w = (B.erase w).erase x := Finset.erase_right_comm
      rw [heq_er] at hq ⊢
      exact hdrop w hwB x hxBw (fun y hy => hx0 y (Finset.mem_of_mem_erase hy)) q hq
    obtain ⟨u, huB'⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
    have hdeg_step : ∀ w ∈ B'.erase u,
        (B'.filter (C.Adj u)).card = 2 + if C.Adj u w then 1 else 0 := by
      intro w hw
      have hwB' : w ∈ B' := Finset.mem_of_mem_erase hw
      have huw : u ≠ w := (Finset.mem_erase.mp hw).1.symm
      have huB'w : u ∈ B'.erase w := Finset.mem_erase.mpr ⟨huw, huB'⟩
      have h2 := hreg_drop w hwB' u huB'w
      by_cases hadj : C.Adj u w
      · have hfeq : B'.filter (C.Adj u) = insert w ((B'.erase w).filter (C.Adj u)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro ⟨hz, hzu⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · exact Or.inr ⟨⟨hzw, hz⟩, hzu⟩
          · rintro (rfl | ⟨⟨_, hz⟩, hzu⟩)
            · exact ⟨hwB', hadj⟩
            · exact ⟨hz, hzu⟩
        rw [hfeq, Finset.card_insert_of_notMem (by simp), h2, if_pos hadj]
      · have hfeq : B'.filter (C.Adj u) = (B'.erase w).filter (C.Adj u) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨hz, hzu⟩
            exact ⟨⟨fun h => hadj (h ▸ hzu), hz⟩, hzu⟩
          · exact fun ⟨⟨_, hz⟩, hzu⟩ => ⟨hz, hzu⟩
        rw [hfeq, h2, if_neg hadj]
    by_cases hadj_ex : ∃ w ∈ B'.erase u, C.Adj u w
    · obtain ⟨w, hw, hadjw⟩ := hadj_ex
      have h3 := hdeg_step w hw
      rw [if_pos hadjw] at h3
      have hsub : B'.filter (C.Adj u) ⊆ B'.erase u := fun z hz =>
        Finset.mem_erase.mpr ⟨(C.ne_of_adj (Finset.mem_filter.mp hz).2).symm, (Finset.mem_filter.mp hz).1⟩
      have hsdiff : 0 < ((B'.erase u) \ (B'.filter (C.Adj u))).card := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem huB', hB'5, h3]; omega
      obtain ⟨w', hw'⟩ := Finset.card_pos.mp hsdiff
      obtain ⟨hw'u, hw'na⟩ := Finset.mem_sdiff.mp hw'
      have h2 := hdeg_step w' hw'u
      have hna' : ¬ C.Adj u w' := fun h => hw'na (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hw'u, h⟩)
      rw [if_neg hna'] at h2
      omega
    · push Not at hadj_ex
      have h0u : (B'.filter (C.Adj u)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hadj
        exact hadj_ex w (Finset.mem_erase.mpr ⟨(C.ne_of_adj hadj).symm, hw⟩) hadj
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huB', hB'5]; omega : 0 < (B'.erase u).card)
      have h2 := hdeg_step w hw
      rw [if_neg (hadj_ex w hw)] at h2
      omega
  -- Subcase 3.4a: some x ∈ B has d_B(x) = 1!
  by_cases h1 : ∃ x ∈ B, (B.filter (C.Adj x)).card = 1
  · obtain ⟨x, hxB, hx1⟩ := h1
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hx1
    have hym := Finset.mem_filter.mp (hy_eq ▸ Finset.mem_singleton_self y)
    have hyB : y ∈ B := hym.1
    have hxy_adj : C.Adj x y := hym.2
    have hxy : x ≠ y := C.ne_of_adj hxy_adj
    have hx_By : x ∈ B.erase y := Finset.mem_erase.mpr ⟨hxy, hxB⟩
    have hx_iso : ∀ z ∈ B.erase y, ¬ C.Adj x z := fun z hz hadj => by
      have hzB : z ∈ B := Finset.mem_of_mem_erase hz
      have : z ∈ ({y} : Finset (Fin 11)) := hy_eq ▸ Finset.mem_filter.mpr ⟨hzB, hadj⟩
      exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp this)
    let Q := (B.erase y).erase x
    have hQ4 : Q.card = 4 := by rw [Finset.card_erase_of_mem hx_By, Finset.card_erase_of_mem hyB, hB6]
    have hQreg : ∀ q ∈ Q, (Q.filter (C.Adj q)).card = 2 := hdrop y hyB x hx_By hx_iso
    have hQsubB : Q ⊆ B := fun q hq => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    -- Case (ii): y has a neighbor u ∈ Q!
    by_cases hyQ : ∃ u ∈ Q, C.Adj y u
    · obtain ⟨u, huQ, hyu⟩ := hyQ
      have huB : u ∈ B := hQsubB huQ
      have hux : u ≠ x := (Finset.mem_erase.mp huQ).1
      have huy : u ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp huQ).2).1
      have hna_ux : ¬ C.Adj u x := fun h => hx_iso u (Finset.mem_of_mem_erase huQ) h.symm
      -- u has 2 neighbors in Q plus y, so d_B(u) ≥ 3, hence d_A(u) = 1!
      have hdB_u : 3 ≤ (B.filter (C.Adj u)).card := by
        have hsub : insert y (Q.filter (C.Adj u)) ⊆ B.filter (C.Adj u) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_filter.mpr ⟨hyB, hyu.symm⟩
          · have hzm := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hQsubB hzm.1, hzm.2⟩
        have hyQ' : y ∉ Q.filter (C.Adj u) := fun h =>
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)).1 rfl
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hyQ', hQreg u huQ] at hle
        exact hle
      have hdA_u : (A.filter (C.Adj u)).card = 1 := by
        have := hdeg_split u huB; have := h0 u huB; omega
      -- Since u has d_A = 1, every other vertex of B (in particular x and y) has d_A ≥ 2!
      have hdA_x_ge2 : 2 ≤ (A.filter (C.Adj x)).card := by
        have h1' := h0 x hxB
        have hne1 : (A.filter (C.Adj x)).card ≠ 1 := fun hx1' => htwo1 u huB x hxB hux hdA_u hx1'
        omega
      have hdA_y_ge2 : 2 ≤ (A.filter (C.Adj y)).card := by
        have h1' := h0 y hyB
        have hne1 : (A.filter (C.Adj y)).card ≠ 1 := fun hy1' => htwo1 u huB y hyB huy hdA_u hy1'
        omega
      have hdisj_xy : Disjoint (A.filter (C.Adj x)) (A.filter (C.Adj y)) := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm hxy_adj
      have hsum_xy : (A.filter (C.Adj x)).card + (A.filter (C.Adj y)).card ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hdisj_xy, ← hA4]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hdA_x2 : (A.filter (C.Adj x)).card = 2 := by omega
      have hdA_y2 : (A.filter (C.Adj y)).card = 2 := by omega
      have hNx_eq : A.filter (C.Adj x) = A \ A.filter (C.Adj y) :=
        eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdA_y2 hdA_x2 hdisj_xy.symm
      obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp hdA_u
      have ha1m := Finset.mem_filter.mp (ha1_eq ▸ Finset.mem_singleton_self a1)
      have ha1_in_Nx : a1 ∈ A.filter (C.Adj x) := by
        rw [hNx_eq, Finset.mem_sdiff]
        refine ⟨ha1m.1, fun hy1 => not_adj_of_tri ht ha1m.2.symm (Finset.mem_filter.mp hy1).2.symm hyu.symm⟩
      have hNx_er : ((A.filter (C.Adj x)).erase a1).card = 1 := by
        rw [Finset.card_erase_of_mem ha1_in_Nx, hdA_x2]
      obtain ⟨a2, ha2_eq⟩ := Finset.card_eq_one.mp hNx_er
      have ha2m := Finset.mem_erase.mp (ha2_eq ▸ Finset.mem_singleton_self a2)
      have ha12 : a1 ≠ a2 := ha2m.1.symm
      have ha2A : a2 ∈ A := (Finset.mem_filter.mp ha2m.2).1
      have hNx_pair : A.filter (C.Adj x) = {a1, a2} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          by_cases hza1 : z = a1
          · simp [hza1]
          · have : z ∈ ({a2} : Finset (Fin 11)) := ha2_eq ▸ Finset.mem_erase.mpr ⟨hza1, hz⟩
            simp [Finset.mem_singleton.mp this]
        · rw [Finset.card_pair ha12, hdA_x2]
      have hA_er : ((A.erase a1).erase a2).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha12.symm, ha2A⟩),
            Finset.card_erase_of_mem ha1m.1, hA4]
      obtain ⟨a3, a4, h34, hAeq⟩ := Finset.card_eq_two.mp hA_er
      have mem_er : ∀ z ∈ ({a3, a4} : Finset (Fin 11)), z ∈ A ∧ z ≠ a1 ∧ z ≠ a2 := fun z hz => by
        have h1' := Finset.mem_erase.mp (hAeq ▸ hz)
        have h2' := Finset.mem_erase.mp h1'.2
        exact ⟨h2'.2, h2'.1, h1'.1⟩
      have ha3 := mem_er a3 (by simp)
      have ha4 := mem_er a4 (by simp)
      have hna_u : ∀ z ∈ A, z ≠ a1 → ¬ C.Adj u z := fun z hz hne hadj =>
        hne (Finset.mem_singleton.mp (ha1_eq ▸ Finset.mem_filter.mpr ⟨hz, hadj⟩))
      have hna_x : ∀ z ∈ A, z ≠ a1 → z ≠ a2 → ¬ C.Adj x z := fun z hz h1' h2' hadj => by
        have : z ∈ ({a1, a2} : Finset (Fin 11)) := hNx_pair ▸ Finset.mem_filter.mpr ⟨hz, hadj⟩
        simp [h1', h2'] at this
      exact embed_T6_six u a1 x a2 a3 a4
        (fun h => hBA_disj u huB (h ▸ ha1m.1)) hux (fun h => hBA_disj u huB (h ▸ ha2A))
        (fun h => hBA_disj u huB (h ▸ ha3.1)) (fun h => hBA_disj u huB (h ▸ ha4.1))
        (fun h => hBA_disj x hxB (h ▸ ha1m.1)) ha12 ha3.2.1.symm ha4.2.1.symm
        (fun h => hBA_disj x hxB (h ▸ ha2A)) (fun h => hBA_disj x hxB (h ▸ ha3.1))
        (fun h => hBA_disj x hxB (h ▸ ha4.1)) ha3.2.2.symm ha4.2.2.symm h34
        hna_ux (hna_u a2 ha2A ha12.symm) (hAind a1 ha1m.1 a2 ha2A)
        (hAind a3 ha3.1 a4 ha4.1)
        (fun h => hna_u a3 ha3.1 ha3.2.1 h.symm) (hAind a3 ha3.1 a1 ha1m.1)
        (fun h => hna_x a3 ha3.1 ha3.2.1 ha3.2.2 h.symm) (hAind a3 ha3.1 a2 ha2A)
        (fun h => hna_u a4 ha4.1 ha4.2.1 h.symm) (hAind a4 ha4.1 a1 ha1m.1)
        (fun h => hna_x a4 ha4.1 ha4.2.1 ha4.2.2 h.symm) (hAind a4 ha4.1 a2 ha2A)
    · -- Case (i): y has NO neighbor in Q! (C_4 ⊔ K_2)
      push Not at hyQ
      obtain ⟨q1, q2, r1, r2, hq12, hq1r1_ne, hq1r2_ne, hq2r1_ne, hq2r2_ne, hr12,
        hQeq, hq1r1, hq1r2, hq2r1, hq2r2, hna_q, hna_r⟩ := c4_bipartition ht Q hQ4 hQreg
      have memQ : ∀ z, z = q1 ∨ z = q2 ∨ z = r1 ∨ z = r2 → z ∈ Q := by
        intro z hz; rw [hQeq]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hq1Q := memQ q1 (Or.inl rfl)
      have hq2Q := memQ q2 (Or.inr (Or.inl rfl))
      have hr1Q := memQ r1 (Or.inr (Or.inr (Or.inl rfl)))
      have hr2Q := memQ r2 (Or.inr (Or.inr (Or.inr rfl)))
      have hQ_dA_le2 : ∀ q ∈ Q, (A.filter (C.Adj q)).card ≤ 2 := fun q hq => by
        have hsub : Q.filter (C.Adj q) ⊆ B.filter (C.Adj q) := fun z hz =>
          Finset.mem_filter.mpr ⟨hQsubB (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
        have hdB_q : 2 ≤ (B.filter (C.Adj q)).card :=
          (hQreg q hq).symm.le.trans (Finset.card_le_card hsub)
        have := hdeg_split q (hQsubB hq)
        omega
      -- Helper: given a side {u1, u2} of Q (non-adjacent) and a 2-subset T ⊆ A non-adjacent to both u1, u2
      -- with {x, y} isolated from {u1, u2}, either an independent 5-set or (t1, x, y, t2, u1, u2) embeds T6!
      have finish_side : ∀ (u1 u2 : Fin 11) (T : Finset (Fin 11)),
          u1 ∈ Q → u2 ∈ Q → u1 ≠ u2 → ¬ C.Adj u1 u2 →
          T ⊆ A → T.card = 2 →
          (∀ t ∈ T, ¬ C.Adj u1 t ∧ ¬ C.Adj u2 t) →
          (∀ w ∈ ({x, y} : Finset (Fin 11)), ∀ t ∈ T, ¬ C.Adj w t) ∨
          (∃ w ∈ ({x, y} : Finset (Fin 11)), ∀ t ∈ T, ¬ C.Adj w t) ∨
          (∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2 ∧ ¬ C.Adj y t1 ∧ ¬ C.Adj x t2) := by
        intro u1 u2 T _ _ _ _ _ hT2 _
        obtain ⟨t1, t2, ht12, rfl⟩ := Finset.card_eq_two.mp hT2
        by_cases hx1 : C.Adj x t1
        · have hy1 : ¬ C.Adj y t1 := not_adj_of_tri ht hxy_adj hx1
          by_cases hx2 : C.Adj x t2
          · have hy2 : ¬ C.Adj y t2 := not_adj_of_tri ht hxy_adj hx2
            exact Or.inr (Or.inl ⟨y, by simp, fun t ht' => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
              rcases ht' with rfl | rfl <;> assumption⟩)
          · exact Or.inr (Or.inr ⟨t1, by simp, t2, by simp, ht12, hy1, hx2⟩)
        · by_cases hx2 : C.Adj x t2
          · have hy2 : ¬ C.Adj y t2 := not_adj_of_tri ht hxy_adj hx2
            exact Or.inr (Or.inr ⟨t2, by simp, t1, by simp, ht12.symm, hy2, hx1⟩)
          · exact Or.inr (Or.inl ⟨x, by simp, fun t ht' => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
              rcases ht' with rfl | rfl <;> assumption⟩)
      have run_side : ∀ (u1 u2 : Fin 11) (T : Finset (Fin 11)),
          u1 ∈ Q → u2 ∈ Q → u1 ≠ u2 → ¬ C.Adj u1 u2 →
          T ⊆ A → T.card = 2 →
          (∀ t ∈ T, ¬ C.Adj u1 t ∧ ¬ C.Adj u2 t) → T6 ⊑ Cᶜ := by
        intro u1 u2 T hu1Q hu2Q hu12 hna_u hTA hT2 hno_uT
        have hu1_x : u1 ≠ x := (Finset.mem_erase.mp hu1Q).1
        have hu2_x : u2 ≠ x := (Finset.mem_erase.mp hu2Q).1
        have hu1_y : u1 ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hu1Q).2).1
        have hu2_y : u2 ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2Q).2).1
        have hna_xu1 : ¬ C.Adj x u1 := hx_iso u1 (Finset.mem_of_mem_erase hu1Q)
        have hna_xu2 : ¬ C.Adj x u2 := hx_iso u2 (Finset.mem_of_mem_erase hu2Q)
        have hna_yu1 : ¬ C.Adj y u1 := hyQ u1 hu1Q
        have hna_yu2 : ¬ C.Adj y u2 := hyQ u2 hu2Q
        have hne_BT : ∀ b ∈ B, ∀ t ∈ T, b ≠ t := fun b hb t ht' h => hBA_disj b hb (h ▸ hTA ht')
        rcases finish_side u1 u2 T hu1Q hu2Q hu12 hna_u hTA hT2 hno_uT with h | ⟨w, hw, hno_w⟩ | ⟨t1, ht1, t2, ht2, ht12, hy1, hx2⟩
        · obtain ⟨t1, t2, ht12, hTeq⟩ := Finset.card_eq_two.mp hT2
          have ht1 : t1 ∈ T := hTeq ▸ by simp
          have ht2 : t2 ∈ T := hTeq ▸ by simp
          exact embed_T6_of_five_indep ht u1 u2 x t1 t2
            hu12 hu1_x (hne_BT u1 (hQsubB hu1Q) t1 ht1) (hne_BT u1 (hQsubB hu1Q) t2 ht2)
            hu2_x (hne_BT u2 (hQsubB hu2Q) t1 ht1) (hne_BT u2 (hQsubB hu2Q) t2 ht2)
            (hne_BT x hxB t1 ht1) (hne_BT x hxB t2 ht2) ht12
            hna_u (fun hh => hna_xu1 hh.symm) (hno_uT t1 ht1).1 (hno_uT t2 ht2).1
            (fun hh => hna_xu2 hh.symm) (hno_uT t1 ht1).2 (hno_uT t2 ht2).2
            (h x (by simp) t1 ht1) (h x (by simp) t2 ht2) (hAind t1 (hTA ht1) t2 (hTA ht2))
        · obtain ⟨t1, t2, ht12, hTeq⟩ := Finset.card_eq_two.mp hT2
          have ht1 : t1 ∈ T := hTeq ▸ by simp
          have ht2 : t2 ∈ T := hTeq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          have hwB : w ∈ B := by rcases hw with rfl | rfl <;> assumption
          have hwu1_ne : u1 ≠ w := by rcases hw with rfl | rfl <;> assumption
          have hwu2_ne : u2 ≠ w := by rcases hw with rfl | rfl <;> assumption
          have hna_wu1 : ¬ C.Adj w u1 := by rcases hw with rfl | rfl <;> assumption
          have hna_wu2 : ¬ C.Adj w u2 := by rcases hw with rfl | rfl <;> assumption
          exact embed_T6_of_five_indep ht u1 u2 w t1 t2
            hu12 hwu1_ne (hne_BT u1 (hQsubB hu1Q) t1 ht1) (hne_BT u1 (hQsubB hu1Q) t2 ht2)
            hwu2_ne (hne_BT u2 (hQsubB hu2Q) t1 ht1) (hne_BT u2 (hQsubB hu2Q) t2 ht2)
            (hne_BT w hwB t1 ht1) (hne_BT w hwB t2 ht2) ht12
            hna_u (fun hh => hna_wu1 hh.symm) (hno_uT t1 ht1).1 (hno_uT t2 ht2).1
            (fun hh => hna_wu2 hh.symm) (hno_uT t1 ht1).2 (hno_uT t2 ht2).2
            (hno_w t1 ht1) (hno_w t2 ht2) (hAind t1 (hTA ht1) t2 (hTA ht2))
        · exact embed_T6_six t1 x y t2 u1 u2
            (hne_BT x hxB t1 ht1).symm (hne_BT y hyB t1 ht1).symm ht12
            (hne_BT u1 (hQsubB hu1Q) t1 ht1).symm (hne_BT u2 (hQsubB hu2Q) t1 ht1).symm
            hxy (hne_BT x hxB t2 ht2) hu1_x.symm hu2_x.symm
            (hne_BT y hyB t2 ht2) hu1_y.symm hu2_y.symm
            (hne_BT u1 (hQsubB hu1Q) t2 ht2).symm (hne_BT u2 (hQsubB hu2Q) t2 ht2).symm hu12
            (fun hh => hy1 hh.symm) (hAind t1 (hTA ht1) t2 (hTA ht2)) hx2
            hna_u
            (hno_uT t1 ht1).1 (fun hh => hna_xu1 hh.symm) (fun hh => hna_yu1 hh.symm) (hno_uT t2 ht2).1
            (hno_uT t1 ht1).2 (fun hh => hna_xu2 hh.symm) (fun hh => hna_yu2 hh.symm) (hno_uT t2 ht2).2
      -- Find a side {u1, u2} of Q with a common 2-element non-neighborhood T ⊆ A!
      -- At least 3 of {q1, q2, r1, r2} have d_A = 2 (since at most one vertex of B has d_A = 1).
      by_cases hr1_2 : (A.filter (C.Adj r1)).card = 2
      · by_cases hr2_2 : (A.filter (C.Adj r2)).card = 2
        · -- Both r1, r2 have d_A = 2; at least one of q1, q2 has d_A = 2!
          have hq_ex : (A.filter (C.Adj q1)).card = 2 ∨ (A.filter (C.Adj q2)).card = 2 := by
            by_contra! h
            have h1' : (A.filter (C.Adj q1)).card = 1 := by
              have := hQ_dA_le2 q1 hq1Q; have := h0 q1 (hQsubB hq1Q); omega
            have h2' : (A.filter (C.Adj q2)).card = 1 := by
              have := hQ_dA_le2 q2 hq2Q; have := h0 q2 (hQsubB hq2Q); omega
            exact htwo1 q1 (hQsubB hq1Q) q2 (hQsubB hq2Q) hq12 h1' h2'
          have hNr_eq : A.filter (C.Adj r1) = A.filter (C.Adj r2) := by
            rcases hq_ex with hq1_2 | hq2_2
            · have d1 : Disjoint (A.filter (C.Adj q1)) (A.filter (C.Adj r1)) := by
                rw [Finset.disjoint_left]; intro a ha1 ha2
                exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm hq1r1
              have d2 : Disjoint (A.filter (C.Adj q1)) (A.filter (C.Adj r2)) := by
                rw [Finset.disjoint_left]; intro a ha1 ha2
                exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm hq1r2
              rw [eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hq1_2 hr1_2 d1,
                  eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hq1_2 hr2_2 d2]
            · have d1 : Disjoint (A.filter (C.Adj q2)) (A.filter (C.Adj r1)) := by
                rw [Finset.disjoint_left]; intro a ha1 ha2
                exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm hq2r1
              have d2 : Disjoint (A.filter (C.Adj q2)) (A.filter (C.Adj r2)) := by
                rw [Finset.disjoint_left]; intro a ha1 ha2
                exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm hq2r2
              rw [eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hq2_2 hr1_2 d1,
                  eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hq2_2 hr2_2 d2]
          apply run_side q1 q2 (A.filter (C.Adj r1)) hq1Q hq2Q hq12 hna_q (Finset.filter_subset _ _) hr1_2
          intro t ht'
          have htr1 : C.Adj r1 t := (Finset.mem_filter.mp ht').2
          exact ⟨fun h => not_adj_of_tri ht h.symm htr1.symm hq1r1,
                 fun h => not_adj_of_tri ht h.symm htr1.symm hq2r1⟩
        · -- r2 has d_A = 1, so q1 and q2 BOTH have d_A = 2!
          have hr2_1 : (A.filter (C.Adj r2)).card = 1 := by
            have := hQ_dA_le2 r2 hr2Q; have := h0 r2 (hQsubB hr2Q); omega
          have hq1_2 : (A.filter (C.Adj q1)).card = 2 := by
            have h1' := hQ_dA_le2 q1 hq1Q; have h2' := h0 q1 (hQsubB hq1Q)
            have hne1 : (A.filter (C.Adj q1)).card ≠ 1 := fun hc =>
              htwo1 q1 (hQsubB hq1Q) r2 (hQsubB hr2Q) hq1r2_ne hc hr2_1
            omega
          apply run_side r1 r2 (A.filter (C.Adj q1)) hr1Q hr2Q hr12 hna_r (Finset.filter_subset _ _) hq1_2
          intro t ht'
          have htq1 : C.Adj q1 t := (Finset.mem_filter.mp ht').2
          exact ⟨fun h => not_adj_of_tri ht htq1.symm h.symm hq1r1,
                 fun h => not_adj_of_tri ht htq1.symm h.symm hq1r2⟩
      · -- r1 has d_A = 1, so q1 has d_A = 2!
        have hr1_1 : (A.filter (C.Adj r1)).card = 1 := by
          have := hQ_dA_le2 r1 hr1Q; have := h0 r1 (hQsubB hr1Q); omega
        have hq1_2 : (A.filter (C.Adj q1)).card = 2 := by
          have h1' := hQ_dA_le2 q1 hq1Q; have h2' := h0 q1 (hQsubB hq1Q)
          have hne1 : (A.filter (C.Adj q1)).card ≠ 1 := fun hc =>
            htwo1 q1 (hQsubB hq1Q) r1 (hQsubB hr1Q) hq1r1_ne hc hr1_1
          omega
        apply run_side r1 r2 (A.filter (C.Adj q1)) hr1Q hr2Q hr12 hna_r (Finset.filter_subset _ _) hq1_2
        intro t ht'
        have htq1 : C.Adj q1 t := (Finset.mem_filter.mp ht').2
        exact ⟨fun h => not_adj_of_tri ht htq1.symm h.symm hq1r1,
               fun h => not_adj_of_tri ht htq1.symm h.symm hq1r2⟩
  -- Subcase 3.4b: every vertex of B has d_B ≥ 2!
  push Not at h1
  have hdB_ge2 : ∀ b ∈ B, 2 ≤ (B.filter (C.Adj b)).card := fun b hb => by
    have := hdB_pos b hb; have := h1 b hb; omega
  have hdB_le3 : ∀ b ∈ B, (B.filter (C.Adj b)).card ≤ 3 := fun b hb => by
    have := hdeg_split b hb; have := h0 b hb; omega
  have hdB_eq2 : ∀ b ∈ B, (B.filter (C.Adj b)).card = 2 := by
    by_contra! hex
    obtain ⟨b0, hb0, hb0_ne2⟩ := hex
    have hb0_3 : (B.filter (C.Adj b0)).card = 3 := by
      have := hdB_ge2 b0 hb0; have := hdB_le3 b0 hb0; omega
    have hb0_A1 : (A.filter (C.Adj b0)).card = 1 := by
      have := hdeg_split b0 hb0; have := h0 b0 hb0; omega
    have hother_2 : ∀ b ∈ B, b ≠ b0 → (B.filter (C.Adj b)).card = 2 := by
      intro b hb hne
      have hA_ne1 : (A.filter (C.Adj b)).card ≠ 1 := fun h => htwo1 b0 hb0 b hb hne.symm hb0_A1 h
      have h1' := h0 b hb; have h2' := hdeg_split b hb; have h3' := hdB_ge2 b hb
      omega
    have hsum : ∑ b ∈ B, (B.filter (C.Adj b)).card = 13 := by
      rw [← Finset.add_sum_erase _ _ hb0, hb0_3]
      have hrest : ∑ b ∈ B.erase b0, (B.filter (C.Adj b)).card = ∑ _b ∈ B.erase b0, 2 :=
        Finset.sum_congr rfl fun b hb => hother_2 b (Finset.mem_of_mem_erase hb) (Finset.mem_erase.mp hb).1
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hb0, hB6]
      norm_num
    obtain ⟨k, hk⟩ := even_sum_deg_on C B
    omega
  -- Pick b0 ∈ B minimizing d_A(b0) (either the unique vertex with d_A = 1, or any vertex of B)
  have hex_b0 : ∃ b0 ∈ B, ∀ b ∈ B, b ≠ b0 → (A.filter (C.Adj b)).card = 2 := by
    by_cases h1A : ∃ b0 ∈ B, (A.filter (C.Adj b0)).card = 1
    · obtain ⟨b0, hb0, hb0_1⟩ := h1A
      refine ⟨b0, hb0, fun b hb hne => ?_⟩
      have hA_ne1 : (A.filter (C.Adj b)).card ≠ 1 := fun h => htwo1 b0 hb0 b hb hne.symm hb0_1 h
      have h1' := h0 b hb; have h2' := hdeg_split b hb; have h3' := hdB_eq2 b hb
      omega
    · push Not at h1A
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      refine ⟨b0, hb0, fun b hb _ => ?_⟩
      have h1' := h0 b hb; have h2' := hdeg_split b hb; have h3' := hdB_eq2 b hb; have h4' := h1A b hb
      omega
  obtain ⟨b0, hb0, hotherA2⟩ := hex_b0
  obtain ⟨b1, b2, b3, b4, b5, hb1, hb2, hb3, hb4, hb5, h02, h04, h24,
    h01a, h12a, h23a, h34a, h45a, hna02, hna04, hna24⟩ :=
    six_cycle_of_two_reg ht B hB6 hdB_eq2 b0 hb0
  have hb1_ne0 : b1 ≠ b0 := (C.ne_of_adj h01a).symm
  have hb3_ne0 : b3 ≠ b0 := fun h => hna02 (h ▸ h23a).symm
  have hA1 : (A.filter (C.Adj b1)).card = 2 := hotherA2 b1 hb1 hb1_ne0
  have hA2 : (A.filter (C.Adj b2)).card = 2 := hotherA2 b2 hb2 h02.symm
  have hA3 : (A.filter (C.Adj b3)).card = 2 := hotherA2 b3 hb3 hb3_ne0
  have hA4' : (A.filter (C.Adj b4)).card = 2 := hotherA2 b4 hb4 h04.symm
  let T := A.filter (C.Adj b1)
  have hN2 : A.filter (C.Adj b2) = A \ T := by
    apply eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hA1 hA2
    rw [Finset.disjoint_left]; intro a ha1 ha2
    exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm h12a
  have hN3 : A.filter (C.Adj b3) = T := by
    have hdisj : Disjoint (A.filter (C.Adj b2)) (A.filter (C.Adj b3)) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm h23a
    have h1' := eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hA2 hA3 hdisj
    rw [hN2] at h1'
    ext a
    simp only [h1', Finset.mem_sdiff]
    constructor
    · intro ha; exact by_contra fun hnt => ha.2 ⟨ha.1, hnt⟩
    · intro ha; exact ⟨(Finset.filter_subset _ A) ha, fun h => h.2 ha⟩
  have hN4 : A.filter (C.Adj b4) = A \ T := by
    apply eq_sdiff_of_disj_card2 hA4 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hA1 hA4'
    change Disjoint T (A.filter (C.Adj b4))
    rw [← hN3, Finset.disjoint_left]; intro a ha1 ha2
    exact not_adj_of_tri ht (Finset.mem_filter.mp ha1).2.symm (Finset.mem_filter.mp ha2).2.symm h34a
  obtain ⟨t1, t2, ht12, hTeq⟩ := Finset.card_eq_two.mp hA1
  have hTeq' : T = {t1, t2} := hTeq
  have ht1T : t1 ∈ T := hTeq' ▸ by simp
  have ht2T : t2 ∈ T := hTeq' ▸ by simp
  have ht1A : t1 ∈ A := (Finset.filter_subset _ A) ht1T
  have ht2A : t2 ∈ A := (Finset.filter_subset _ A) ht2T
  have hno_b0T : ∀ t ∈ T, ¬ C.Adj b0 t := fun t ht' h =>
    not_adj_of_tri ht h.symm (Finset.mem_filter.mp ht').2.symm h01a
  have hno_b2T : ∀ t ∈ T, ¬ C.Adj b2 t := fun t ht' h =>
    (Finset.mem_sdiff.mp (hN2 ▸ Finset.mem_filter.mpr ⟨(Finset.filter_subset _ A) ht', h⟩)).2 ht'
  have hno_b4T : ∀ t ∈ T, ¬ C.Adj b4 t := fun t ht' h =>
    (Finset.mem_sdiff.mp (hN4 ▸ Finset.mem_filter.mpr ⟨(Finset.filter_subset _ A) ht', h⟩)).2 ht'
  have hne_BT : ∀ b ∈ B, ∀ t ∈ T, b ≠ t := fun b hb t ht' h =>
    hBA_disj b hb (h ▸ (Finset.filter_subset _ A) ht')
  exact embed_T6_of_five_indep ht b0 b2 b4 t1 t2
    h02 h04 (hne_BT b0 hb0 t1 ht1T) (hne_BT b0 hb0 t2 ht2T)
    h24 (hne_BT b2 hb2 t1 ht1T) (hne_BT b2 hb2 t2 ht2T)
    (hne_BT b4 hb4 t1 ht1T) (hne_BT b4 hb4 t2 ht2T) ht12
    hna02 hna04 (hno_b0T t1 ht1T) (hno_b0T t2 ht2T)
    hna24 (hno_b2T t1 ht1T) (hno_b2T t2 ht2T)
    (hno_b4T t1 ht1T) (hno_b4T t2 ht2T) (hAind t1 ht1A t2 ht2A)

theorem solution_aux :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · refine le_F (by decide) fun G hGc hGe => ?_
    rw [good_iff_6 hGc]
    intro C ht
    exact (le8_embed_T6 G hGe).trans (T6_universal C ht)
  · exact le_f_of_good_6 T6 T6_connected T6_edgeCard
      ((good_iff_6 T6_connected).mpr fun C ht => T6_universal C ht)

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1.H1 :=
  OMA.P_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H1.solution_aux
