import OMAStatements.S_mo_395421
import Mathlib

open OMA.S_mo_395421

theorem OMA.solution : type_of% @OMA.S_mo_395421.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z _ E1 E2 h
    let q : (Z ⧸ E1) →+ (Z ⧸ E2) :=
      QuotientAddGroup.map E1 E2 (AddMonoidHom.id Z) h
    have hsurj : Function.Surjective q := fun y => by
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨QuotientAddGroup.mk z, rfl⟩
    have hker : q.ker = E2.map (QuotientAddGroup.mk' E1) := by
      ext x
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_map]
      constructor
      · intro hx
        have hz : z ∈ E2 := (QuotientAddGroup.eq_zero_iff z).mp hx
        exact ⟨z, hz, rfl⟩
      · rintro ⟨w, hw, hwx⟩
        have hdiff : -w + z ∈ E1 := QuotientAddGroup.eq.mp hwx
        have hz : z ∈ E2 := by
          have := E2.add_mem hw (h hdiff)
          simpa using this
        exact (QuotientAddGroup.eq_zero_iff z).mpr hz
    have h3 : Nonempty (((Z ⧸ E1) ⧸ q.ker) ≃+ (Z ⧸ E2)) :=
      ⟨QuotientAddGroup.quotientKerEquivOfSurjective q hsurj⟩
    let i : E2 →+ (Z ⧸ E1) := (QuotientAddGroup.mk' E1).comp E2.subtype
    have hirng : i.range = q.ker := by
      rw [hker]
      ext x
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_map, i, AddMonoidHom.comp_apply,
        AddSubgroup.coe_subtype]
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
    have hiker : i.ker = E1.comap E2.subtype := by
      ext ⟨w, hw⟩
      change (QuotientAddGroup.mk w : Z ⧸ E1) = 0 ↔ w ∈ E1
      exact QuotientAddGroup.eq_zero_iff w
    have h1 : Nonempty ((E2 ⧸ E1.comap E2.subtype) ≃+ q.ker) := by
      let e1 : (E2 ⧸ i.ker) ≃+ i.range := QuotientAddGroup.quotientKerEquivRange i
      let e2 : (E2 ⧸ E1.comap E2.subtype) ≃+ (E2 ⧸ i.ker) :=
        { toFun := QuotientAddGroup.map (E1.comap E2.subtype) i.ker (AddMonoidHom.id E2) hiker.ge
          invFun := QuotientAddGroup.map i.ker (E1.comap E2.subtype) (AddMonoidHom.id E2) hiker.le
          map_add' := map_add _
          left_inv := fun x => by obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl
          right_inv := fun x => by obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective x; rfl }
      let e3 : i.range ≃+ q.ker :=
        { toFun := fun x => ⟨x.1, hirng ▸ x.2⟩
          invFun := fun x => ⟨x.1, hirng.symm ▸ x.2⟩
          map_add' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact ⟨(e2.trans e1).trans e3⟩
    exact ⟨q, hsurj, fun _ => rfl, hker, h3, hirng, hiker, h1⟩
  · intro Z W _ _ pair
    refine ⟨?_, fun E hE z hz => hE z hz⟩
    let pbar : (Z ⧸ numKer pair) →+ (W →+ ℤ) :=
      QuotientAddGroup.lift (numKer pair) pair fun z hz => hz
    refine ⟨pbar, fun _ => rfl, fun x hx => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff z).mpr hx
  · let pair : (ℤ × ℤ) →+ (ℤ →+ ℤ) :=
      { toFun := fun p =>
          { toFun := fun c => p.1 * c
            map_zero' := mul_zero _
            map_add' := fun a b => mul_add _ a b }
        map_zero' := by apply AddMonoidHom.ext; intro c; simp
        map_add' := fun a b => by apply AddMonoidHom.ext; intro c; simp [add_mul] }
    let E1 : AddSubgroup (ℤ × ℤ) := ⊥
    let E2 : AddSubgroup (ℤ × ℤ) :=
      { carrier := { p | p.1 = 0 ∧ 2 ∣ p.2 }
        zero_mem' := ⟨rfl, dvd_zero 2⟩
        add_mem' := fun {a b} ha hb => ⟨by change a.1 + b.1 = 0; rw [ha.1, hb.1, add_zero],
          dvd_add ha.2 hb.2⟩
        neg_mem' := fun {a} ha => ⟨by change -a.1 = 0; rw [ha.1, neg_zero], dvd_neg.mpr ha.2⟩ }
    refine ⟨E1, E2, pair, ?_, ?_, ?_, ?_⟩
    · refine lt_of_le_of_ne bot_le fun heq => ?_
      have hmem : ((0 : ℤ), (2 : ℤ)) ∈ E2 := ⟨rfl, dvd_refl 2⟩
      rw [← heq] at hmem
      have : ((0 : ℤ), (2 : ℤ)) = (0, 0) := hmem
      have := congrArg Prod.snd this
      omega
    · refine lt_of_le_of_ne (fun p hp => by apply AddMonoidHom.ext; intro c; change p.1 * c = 0; rw [hp.1, zero_mul])
        fun heq => ?_
      have hmem : ((0 : ℤ), (1 : ℤ)) ∈ numKer pair := by
        change pair (0, 1) = 0; apply AddMonoidHom.ext; intro c; simp [pair]
      rw [← heq] at hmem
      have hdvd : (2 : ℤ) ∣ 1 := hmem.2
      omega
    · rintro p hp
      have hp0 : p = 0 := hp
      subst hp0
      exact map_zero pair
    · intro p hp
      apply AddMonoidHom.ext; intro c
      change p.1 * c = 0
      rw [hp.1, zero_mul]
