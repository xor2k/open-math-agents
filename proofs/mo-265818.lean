import OMAStatements.S_mo_265818

open OMA.S_mo_265818

theorem OMA.solution : type_of% @OMA.S_mo_265818.main := by
  intro E _ _ G hIndex
  let normal : G.Normal := G.normal_of_index_eq_two hIndex
  have innerOfMem (x : E) (hx : x ∈ G) :
      ConjClasses.mk x ∈ Set.range (ConjClasses.map G.subtype) :=
    ⟨ConjClasses.mk (⟨x, hx⟩ : G), rfl⟩
  have hColumns : outerColumns G = (Set.range (ConjClasses.map G.subtype))ᶜ := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨d, hd⟩
      obtain ⟨y, rfl⟩ := ConjClasses.exists_rep d
      change ConjClasses.mk (y : E) = ConjClasses.mk x at hd
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hd)
      exact hx (hg ▸ normal.conj_mem y y.property g)
    · intro hc
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      exact ⟨x, fun hx => hc (innerOfMem x hx), rfl⟩
  refine ⟨hColumns, fun x hOdd => ?_⟩
  let q := QuotientGroup.mk' G
  have hCard : Nat.card (E ⧸ G) = 2 := G.index_eq_card.symm.trans hIndex
  have hDivTwo : orderOf (q x) ∣ 2 := hCard ▸ orderOf_dvd_natCard (q x)
  have hDivOdd : orderOf (q x) ∣ orderOf x := orderOf_map_dvd q x
  have hOrder : orderOf (q x) = 1 :=
    ((Nat.dvd_prime Nat.prime_two).mp hDivTwo).resolve_right
      (fun h => hOdd.not_two_dvd_nat (h ▸ hDivOdd))
  have hx : x ∈ G := (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hOrder)
  have hxClass := innerOfMem x hx
  refine ⟨hxClass, ?_⟩
  rw [hColumns]
  exact fun h => h hxClass
