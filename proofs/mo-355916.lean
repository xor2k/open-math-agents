import OMAStatements.S_mo_355916

open OMA.S_mo_355916

theorem OMA.solution : type_of% @OMA.S_mo_355916.main := by
  intro A B D _ _ _ π l hl h
  have shift (a : A) (e : D) : π (a +ᵥ e) = π e + polar π l a := by
    apply sub_eq_iff_eq_add.mp
    simpa [polar, hl] using h a e l
  have ht (p : LinearSystem π × A) : π (translate π p) = polar π l p.2 := by
    rw [OMA.S_mo_355916.translate, shift, p.1.property, zero_add]
  have hb (e : D) (a : A) : π (back e a) = 0 ↔ π e = polar π l a := by
    have he := shift a (back e a)
    rw [back, vadd_neg_vadd] at he
    rw [he, back, add_eq_right]
  let F : (LinearSystem π × A) ≃ {q : D × A // π q.1 = polar π l q.2} :=
    { toFun := fun p => ⟨(translate π p, p.2), ht p⟩
      invFun := fun q => (⟨back q.val.1 q.val.2, (hb _ _).mpr q.property⟩, q.val.2)
      left_inv := by
        intro p
        refine Prod.ext ?_ rfl
        apply Subtype.ext
        exact neg_vadd_vadd p.2 p.1.val
      right_inv := by
        intro q
        apply Subtype.ext
        exact Prod.ext (vadd_neg_vadd q.val.2 q.val.1) rfl }
  have move (p q : LinearSystem π × A) (k : A)
      (he : q.1.val = back p.1.val k) (ha : q.2 = p.2 + k) :
      translate π p = translate π q := by
    rw [OMA.S_mo_355916.translate, OMA.S_mo_355916.translate, he, ha, back, add_vadd, vadd_neg_vadd]
  refine ⟨?_, ⟨F, fun _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a b
    change π ((a + b) +ᵥ l) = _
    rw [add_vadd, shift, add_comm]
    rfl
  · intro p q
    constructor
    · intro he
      let k := -p.2 + q.2
      have ha : q.2 = p.2 + k := by simp [k]
      have hp : p.1.val = k +ᵥ q.1.val := by
        unfold OMA.S_mo_355916.translate at he
        rw [ha, add_vadd] at he
        simpa using congrArg (fun e => (-p.2) +ᵥ e) he
      have hk := p.1.property
      rw [hp, shift, q.1.property, zero_add] at hk
      refine ⟨k, ⟨hk, ?_, ha⟩, ?_⟩
      · rw [hp, back, neg_vadd_vadd]
      · intro j hj
        exact add_left_cancel (hj.2.2.symm.trans ha)
    · rintro ⟨k, ⟨_, he, ha⟩, _⟩
      exact move p q k he ha
  · intro p k hk
    let q : LinearSystem π × A :=
      (⟨back p.1.val k, (hb _ _).mpr (p.1.property.trans hk.symm)⟩, p.2 + k)
    refine ⟨q, rfl, rfl, (move p q k rfl rfl).symm, ?_⟩
    constructor
    · intro he
      have ha : p.2 + k = p.2 := congrArg Prod.snd he
      exact add_eq_left.mp ha
    · intro he
      apply Prod.ext
      · apply Subtype.ext
        change back p.1.val k = p.1.val
        simp [back, he]
      · exact show p.2 + k = p.2 by rw [he, add_zero]
  · constructor
    · rintro ⟨hi, hs⟩
      constructor
      · intro a b hab
        let p := F.symm ⟨(a +ᵥ l, b), hab⟩
        have he : translate π p = translate π (⟨l, hl⟩, a) :=
          vadd_neg_vadd b (a +ᵥ l)
        exact (congrArg Prod.snd (hi he)).symm
      · rintro _ ⟨e, rfl⟩
        obtain ⟨p, rfl⟩ := hs e
        exact ⟨p.2, (ht p).symm⟩
    · rintro ⟨hi, hs⟩
      constructor
      · intro p q he
        have ha := hi ((ht p).symm.trans ((congrArg π he).trans (ht q)))
        apply F.injective
        exact Subtype.ext (Prod.ext he ha)
      · intro e
        obtain ⟨a, ha⟩ := hs (Set.mem_range_self e)
        exact ⟨F.symm ⟨(e, a), ha.symm⟩, vadd_neg_vadd a e⟩
  · intro A' B' D' _ _ _ π' u v r hr hv
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [polar, ← hr, hv, polar]
    · intro p
      have he : π' (r p.1.val) = 0 := by rw [hv, p.1.property, map_zero]
      exact ⟨(⟨_, he⟩, u p.2), rfl, rfl, (hr _ _).symm⟩
    · intro e a
      rw [back, hr, map_neg, back]
