import OMAStatements.S_mo_419631
open OMA.S_mo_419631

noncomputable def OMA.indexLabel {G : Type} [Group G] {m : ℕ} (hm : 0 < m)
    (H : Subgroup G) (hH : H.index = m) : (G ⧸ H) ≃ Fin m := by
  classical
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hH.symm ▸ Nat.ne_of_gt hm)
  let e : (G ⧸ H) ≃ Fin m := hH ▸ Finite.equivFin (G ⧸ H)
  exact e.trans (Equiv.swap (e (QuotientGroup.mk 1)) ⟨0, hm⟩)

lemma OMA.indexLabel_base {G : Type} [Group G] {m : ℕ} (hm : 0 < m)
    (H : Subgroup G) (hH : H.index = m) :
    OMA.indexLabel hm H hH (QuotientGroup.mk 1) = ⟨0, hm⟩ := by
  classical
  simp [OMA.indexLabel]

noncomputable def OMA.indexAction {G : Type} [Group G] {m : ℕ} (hm : 0 < m)
    (H : Subgroup G) (hH : H.index = m) : G →* Equiv.Perm (Fin m) :=
  (OMA.indexLabel hm H hH).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))

lemma OMA.indexAction_fixes {G : Type} [Group G] {m : ℕ} (hm : 0 < m)
    (H : Subgroup G) (hH : H.index = m) (g : G) :
    OMA.indexAction hm H hH g ⟨0, hm⟩ = ⟨0, hm⟩ ↔ g ∈ H := by
  rw [← OMA.indexLabel_base hm H hH]
  change ((OMA.indexLabel hm H hH).permCongr (MulAction.toPermHom G (G ⧸ H) g))
    (OMA.indexLabel hm H hH (QuotientGroup.mk 1)) = _ ↔ _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, (OMA.indexLabel hm H hH).injective.eq_iff,
    MulAction.toPermHom_apply, MulAction.toPerm_apply]
  have h : g • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk g := by
    change QuotientGroup.mk (g * 1) = _
    rw [mul_one]
  rw [h, eq_comm, QuotientGroup.eq]
  simp

lemma OMA.map_pow_iterate {G : Type} [Group G] (φ : MulAut G) (n : ℕ)
    (H : Subgroup G) :
    (Subgroup.map φ.toMonoidHom)^[n] H = H.map (φ ^ n).toMonoidHom := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    change H = H.map (MonoidHom.id G)
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Subgroup.map_map, pow_succ']
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_419631.main := by
  classical
  intro G _ S hS m hm
  let X := {H : Subgroup G | H.index = m}
  let f : X → (S → Equiv.Perm (Fin m)) :=
    fun H s => OMA.indexAction hm H.val H.property s.val
  have hf : Function.Injective f := by
    intro H K h
    have ha : OMA.indexAction hm H.val H.property = OMA.indexAction hm K.val K.property :=
      MonoidHom.eq_of_eqOn_dense hS fun g hg => congrFun h ⟨g, hg⟩
    apply Subtype.ext
    ext g
    rw [← OMA.indexAction_fixes hm H.val H.property,
      ← OMA.indexAction_fixes hm K.val K.property, ha]
  let : Finite X := Finite.of_injective f hf
  have hc : Nat.card X ≤ m.factorial ^ S.card := by
    calc
      Nat.card X ≤ Nat.card (S → Equiv.Perm (Fin m)) :=
        Nat.card_le_card_of_injective f hf
      _ = m.factorial ^ S.card := by
        rw [Nat.card_fun, Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card,
          Fintype.card_coe]
  refine ⟨Set.toFinite _, hc, ?_⟩
  intro H hH φ
  let T : X → X := fun K =>
    ⟨K.val.map φ.toMonoidHom, (Subgroup.index_map_equiv K.val φ).trans K.property⟩
  have hT : Function.Injective T := by
    intro K L h
    exact Subtype.ext (Subgroup.map_injective φ.injective (congrArg Subtype.val h))
  let x : X := ⟨H, hH⟩
  let : Fintype X := Fintype.ofFinite X
  let n := Function.minimalPeriod T x
  have hn : n ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    exact Function.minimalPeriod_le_card
  have hp : T^[n] x = x := Function.isPeriodicPt_minimalPeriod T x
  have hiter (k : ℕ) : (T^[k] x).val = (Subgroup.map φ.toMonoidHom)^[k] H := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ((T^[k] x).val).map φ.toMonoidHom = _
      rw [ih]
  refine ⟨n, Function.minimalPeriod_pos_of_mem_periodicPts (hT.mem_periodicPts x),
    hn.trans hc, ?_⟩
  rw [← OMA.map_pow_iterate φ n H, ← hiter n, hp]
