import OMAStatements.S_arxiv_2501_08735
import Mathlib

open OMA.S_arxiv_2501_08735

lemma oma_aux_card_filter_bool {V : Type} [DecidableEq V] (c : V → Bool) (S : Finset V) :
    (S.filter (fun x => c x = true)).card + (S.filter (fun x => c x = false)).card = S.card := by
  have hunion : S.filter (fun x => c x = true) ∪ S.filter (fun x => c x = false) = S := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    cases c u <;> simp
  have hinter : S.filter (fun x => c x = true) ∩ S.filter (fun x => c x = false) = ∅ := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter]
    cases c u <;> simp
  have hcard := Finset.card_union_add_card_inter
    (S.filter (fun x => c x = true)) (S.filter (fun x => c x = false))
  rw [hunion, hinter, Finset.card_empty, add_zero] at hcard
  exact hcard.symm

lemma oma_aux_card_le_of_adj_ne {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hcol : IsRedBlueDColouring G d c) (v : V) (T : Finset V)
    (hsub : ∀ w ∈ T, G.Adj v w ∧ c w ≠ c v) :
    T.card ≤ d := by
  unfold IsRedBlueDColouring at hcol
  rcases hcol with ⟨_, _, hdeg⟩
  have hT : T ⊆ Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsub w hw⟩
  exact le_trans (Finset.card_le_card hT) (hdeg v)

lemma oma_aux_opp_false_card_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hcol : IsRedBlueDColouring G d c)
    (X Y : Finset V) (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (x : V) (hx : x ∈ X) (hx_col : c x = true) :
    (Y.filter (fun y => c y = false)).card ≤ d := by
  apply oma_aux_card_le_of_adj_ne G d c hcol x (Y.filter (fun y => c y = false))
  intro y hy
  rw [Finset.mem_filter] at hy
  refine ⟨hXY x hx y hy.1, ?_⟩
  rw [hy.2, hx_col]
  intro h
  cases h

lemma oma_aux_opp_true_card_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hcol : IsRedBlueDColouring G d c)
    (X Y : Finset V) (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (x : V) (hx : x ∈ X) (hx_col : c x = false) :
    (Y.filter (fun y => c y = true)).card ≤ d := by
  apply oma_aux_card_le_of_adj_ne G d c hcol x (Y.filter (fun y => c y = true))
  intro y hy
  rw [Finset.mem_filter] at hy
  refine ⟨hXY x hx y hy.1, ?_⟩
  rw [hy.2, hx_col]
  intro h
  cases h

lemma oma_aux_exists_true_in_left {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hd : 1 ≤ d) (hcol : IsRedBlueDColouring G d c)
    (X Y : Finset V) (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (hX_ge : 2 * d ≤ X.card) (hu : ∃ u ∈ X ∪ Y, c u = true) :
    ∃ x ∈ X, c x = true := by
  rcases hu with ⟨u, hu_mem, hu_col⟩
  rw [Finset.mem_union] at hu_mem
  rcases hu_mem with huX | huY
  · exact ⟨u, huX, hu_col⟩
  · have hYX : ∀ y ∈ Y, ∀ x ∈ X, G.Adj y x := fun y hy x hx => G.adj_symm (hXY x hx y hy)
    have hle : (X.filter (fun x => c x = false)).card ≤ d :=
      oma_aux_opp_false_card_le G d c hcol Y X hYX u huY hu_col
    have hsum : (X.filter (fun x => c x = true)).card +
        (X.filter (fun x => c x = false)).card = X.card :=
      oma_aux_card_filter_bool c X
    have hpos : 0 < (X.filter (fun x => c x = true)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.1, hx.2⟩

lemma oma_aux_exists_false_in_left {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hd : 1 ≤ d) (hcol : IsRedBlueDColouring G d c)
    (X Y : Finset V) (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (hX_ge : 2 * d ≤ X.card) (hu : ∃ u ∈ X ∪ Y, c u = false) :
    ∃ x ∈ X, c x = false := by
  rcases hu with ⟨u, hu_mem, hu_col⟩
  rw [Finset.mem_union] at hu_mem
  rcases hu_mem with huX | huY
  · exact ⟨u, huX, hu_col⟩
  · have hYX : ∀ y ∈ Y, ∀ x ∈ X, G.Adj y x := fun y hy x hx => G.adj_symm (hXY x hx y hy)
    have hle : (X.filter (fun x => c x = true)).card ≤ d :=
      oma_aux_opp_true_card_le G d c hcol Y X hYX u huY hu_col
    have hsum : (X.filter (fun x => c x = true)).card +
        (X.filter (fun x => c x = false)).card = X.card :=
      oma_aux_card_filter_bool c X
    have hpos : 0 < (X.filter (fun x => c x = false)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.1, hx.2⟩

lemma oma_aux_clique_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hcol : IsRedBlueDColouring G d c) :
    ∀ (r : ℕ) (K : Finset V), 2 * d + 1 ≤ r → G.IsNClique r K →
      ∀ v ∈ K, ∀ w ∈ K, c v = c w := by
  intro r K hr hK v hv w hw
  by_contra hne_col
  rcases hK with ⟨hclique, hcard⟩
  have hadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y :=
    fun x hx y hy hxy => hclique (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
  have hex : (∃ u ∈ K, c u = true) ∧ (∃ u ∈ K, c u = false) := by
    cases hv_col : c v <;> cases hw_col : c w
    · exact absurd (hv_col.trans hw_col.symm) hne_col
    · exact ⟨⟨w, hw, hw_col⟩, ⟨v, hv, hv_col⟩⟩
    · exact ⟨⟨v, hv, hv_col⟩, ⟨w, hw, hw_col⟩⟩
    · exact absurd (hv_col.trans hw_col.symm) hne_col
  rcases hex with ⟨⟨uR, huR, huR_col⟩, ⟨uB, huB, huB_col⟩⟩
  have hK_false : (K.filter (fun u => c u = false)).card ≤ d := by
    apply oma_aux_card_le_of_adj_ne G d c hcol uR (K.filter (fun u => c u = false))
    intro u hu
    rw [Finset.mem_filter] at hu
    have hne : uR ≠ u := by
      intro heq
      rw [heq, hu.2] at huR_col
      cases huR_col
    refine ⟨hadj uR huR u hu.1 hne, ?_⟩
    rw [hu.2, huR_col]
    intro h
    cases h
  have hK_true : (K.filter (fun u => c u = true)).card ≤ d := by
    apply oma_aux_card_le_of_adj_ne G d c hcol uB (K.filter (fun u => c u = true))
    intro u hu
    rw [Finset.mem_filter] at hu
    have hne : uB ≠ u := by
      intro heq
      rw [heq, hu.2] at huB_col
      cases huB_col
    refine ⟨hadj uB huB u hu.1 hne, ?_⟩
    rw [hu.2, huB_col]
    intro h
    cases h
  have hsum : (K.filter (fun u => c u = true)).card +
      (K.filter (fun u => c u = false)).card = K.card :=
    oma_aux_card_filter_bool c K
  omega

lemma oma_aux_biclique_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hd : 1 ≤ d) (hcol : IsRedBlueDColouring G d c) :
    ∀ (r s : ℕ) (A B : Finset V), Disjoint A B → A.card = r → B.card = s →
      (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) → 2 * d ≤ min r s → 2 * d + 1 ≤ max r s →
      ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, c v = c w := by
  intro r s A B _ hA hB hadj hmin hmax v hv w hw
  by_contra hne_col
  have hex : (∃ u ∈ A ∪ B, c u = true) ∧ (∃ u ∈ A ∪ B, c u = false) := by
    cases hv_col : c v <;> cases hw_col : c w
    · exact absurd (hv_col.trans hw_col.symm) hne_col
    · exact ⟨⟨w, hw, hw_col⟩, ⟨v, hv, hv_col⟩⟩
    · exact ⟨⟨v, hv, hv_col⟩, ⟨w, hw, hw_col⟩⟩
    · exact absurd (hv_col.trans hw_col.symm) hne_col
  rcases hex with ⟨hexR, hexB⟩
  have hr_ge : 2 * d ≤ r := le_trans hmin (min_le_left r s)
  have hs_ge : 2 * d ≤ s := le_trans hmin (min_le_right r s)
  have hA_ge : 2 * d ≤ A.card := by rw [hA]; exact hr_ge
  have hB_ge : 2 * d ≤ B.card := by rw [hB]; exact hs_ge
  have hBA : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a := fun b hb a ha => G.adj_symm (hadj a ha b hb)
  have hexR' : ∃ u ∈ B ∪ A, c u = true := by
    rcases hexR with ⟨u, hu, hu_col⟩
    rw [Finset.mem_union] at hu
    rcases hu with huA | huB
    · exact ⟨u, Finset.mem_union.mpr (Or.inr huA), hu_col⟩
    · exact ⟨u, Finset.mem_union.mpr (Or.inl huB), hu_col⟩
  have hexB' : ∃ u ∈ B ∪ A, c u = false := by
    rcases hexB with ⟨u, hu, hu_col⟩
    rw [Finset.mem_union] at hu
    rcases hu with huA | huB
    · exact ⟨u, Finset.mem_union.mpr (Or.inr huA), hu_col⟩
    · exact ⟨u, Finset.mem_union.mpr (Or.inl huB), hu_col⟩
  rcases oma_aux_exists_true_in_left G d c hd hcol A B hadj hA_ge hexR with ⟨aR, haR, haR_col⟩
  rcases oma_aux_exists_false_in_left G d c hd hcol A B hadj hA_ge hexB with ⟨aB, haB, haB_col⟩
  rcases oma_aux_exists_true_in_left G d c hd hcol B A hBA hB_ge hexR' with ⟨bR, hbR, hbR_col⟩
  rcases oma_aux_exists_false_in_left G d c hd hcol B A hBA hB_ge hexB' with ⟨bB, hbB, hbB_col⟩
  have hB_false : (B.filter (fun y => c y = false)).card ≤ d :=
    oma_aux_opp_false_card_le G d c hcol A B hadj aR haR haR_col
  have hB_true : (B.filter (fun y => c y = true)).card ≤ d :=
    oma_aux_opp_true_card_le G d c hcol A B hadj aB haB haB_col
  have hA_false : (A.filter (fun x => c x = false)).card ≤ d :=
    oma_aux_opp_false_card_le G d c hcol B A hBA bR hbR hbR_col
  have hA_true : (A.filter (fun x => c x = true)).card ≤ d :=
    oma_aux_opp_true_card_le G d c hcol B A hBA bB hbB hbB_col
  have hA_sum : (A.filter (fun x => c x = true)).card +
      (A.filter (fun x => c x = false)).card = A.card :=
    oma_aux_card_filter_bool c A
  have hB_sum : (B.filter (fun y => c y = true)).card +
      (B.filter (fun y => c y = false)).card = B.card :=
    oma_aux_card_filter_bool c B
  have hr_le : r ≤ 2 * d := by omega
  have hs_le : s ≤ 2 * d := by omega
  have hmax_le : max r s ≤ 2 * d := max_le hr_le hs_le
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd hcol
  exact ⟨oma_aux_clique_mono G d c hcol, oma_aux_biclique_mono G d c hd hcol⟩
