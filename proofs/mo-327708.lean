import OMAStatements.S_mo_327708
open OMA.S_mo_327708

lemma oma_hasse_triangle {V : Type*} [PartialOrder V] {a b c : V}
    (hab : (SimpleGraph.hasse V).Adj a b) (hbc : (SimpleGraph.hasse V).Adj b c)
    (hac : (SimpleGraph.hasse V).Adj a c) : False := by
  have aux {x y z : V} (hxy : x ⋖ y) (hyz : y ⋖ z) :
      ¬ (SimpleGraph.hasse V).Adj x z := by
    rintro (hxz | hzx)
    · exact hxz.2 hxy.1 hyz.1
    · exact (lt_asymm (lt_trans hxy.1 hyz.1)) hzx.1
  rcases hab with hab | hba
  · rcases hbc with hbc | hcb
    · exact aux hab hbc hac
    · rcases hac with hac | hca
      · exact aux hac hcb (Or.inl hab)
      · exact aux hca hab (Or.inl hcb)
  · rcases hbc with hbc | hcb
    · rcases hac with hac | hca
      · exact aux hba hac (Or.inl hbc)
      · exact aux hbc hca (Or.inl hba)
    · exact aux hcb hba (Or.symm hac)

lemma oma_hasse_cliqueFree (V : Type*) [PartialOrder V] :
    (SimpleGraph.hasse V).CliqueFree 3 := by
  rw [SimpleGraph.cliqueFree_iff]
  refine ⟨fun f => ?_⟩
  have adj (i j : Fin 3) (h : i ≠ j) : (SimpleGraph.hasse V).Adj (f i) (f j) := by
    have h' : (SimpleGraph.completeGraph (Fin 3)).Adj i j := by simpa using h
    exact f.toHom.map_adj h'
  exact oma_hasse_triangle (adj 0 1 (by decide)) (adj 1 2 (by decide)) (adj 0 2 (by decide))

lemma oma_hasse_bound (V : Type*) [Fintype V] [PartialOrder V] :
    (SimpleGraph.hasse V).edgeSet.ncard ≤ Fintype.card V ^ 2 / 4 := by
  classical
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) (oma_hasse_cliqueFree V)
  have hmod : Fintype.card V % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  norm_num [Nat.choose_eq_zero_of_lt hmod] at h
  exact h.trans (Nat.div_le_div_right (Nat.sub_le _ _))

lemma oma_no_lt_of_semisimple {A M V : Type*} [Ring A] [AddCommGroup M]
    [Module A M] [PartialOrder V] [IsSemisimpleModule A M]
    (diagram : LowerSet V ≃o Submodule A M) {a b : V} (hab : a < b) : False := by
  let s := LowerSet.Iic a
  obtain ⟨N, hN⟩ := exists_isCompl (diagram s)
  let t := diagram.symm N
  have hinf : s ⊓ t = ⊥ := by
    apply diagram.injective
    rw [diagram.map_inf, diagram.map_bot]
    simpa [t] using hN.inf_eq_bot
  have hsup : s ⊔ t = ⊤ := by
    apply diagram.injective
    rw [diagram.map_sup, diagram.map_top]
    simpa [t] using hN.sup_eq_top
  have hb : b ∈ s ⊔ t := by
    rw [hsup]
    trivial
  change b ≤ a ∨ b ∈ t at hb
  have hbt : b ∈ t := hb.resolve_left (not_le_of_gt hab)
  have hat : a ∈ t := t.2 hab.le hbt
  have ha : a ∈ s ⊓ t := ⟨le_rfl, hat⟩
  rw [hinf] at ha
  exact ha

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  classical
  intro k A M V _ _ _ _ _ _ _ _ _ _ diagram
  refine ⟨oma_hasse_bound V, ?_, ?_⟩
  · intro hs
    ext a b
    change (a ⋖ b ∨ b ⋖ a) ↔ False
    constructor
    · rintro (h | h)
      · exact oma_no_lt_of_semisimple diagram h.1
      · exact oma_no_lt_of_semisimple diagram h.1
    · exact False.elim
  · intro ht
    by_contra! h
    obtain ⟨f⟩ : Nonempty (Fin 3 ↪ V) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    have adj (i j : Fin 3) (hij : i ≠ j) : (SimpleGraph.hasse V).Adj (f i) (f j) := by
      rw [ht]
      simpa using (fun he => hij (f.injective he) : f i ≠ f j)
    exact oma_hasse_triangle (adj 0 1 (by decide)) (adj 1 2 (by decide)) (adj 0 2 (by decide))
