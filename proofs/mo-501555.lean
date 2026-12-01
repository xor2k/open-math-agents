import OMAStatements.S_mo_501555

open Cardinal Ordinal

namespace OMA.S_mo_501555

private noncomputable abbrev familyCardinal : Cardinal.{0} := Order.succ 𝔠

/-- The slices of a pairing bijection are disjoint and each has full cardinality. -/
private theorem hasFamily_succ_continuum :
    Order.IsSuccLimit familyCardinal.ord ∧ HasFamily familyCardinal.ord := by
  have hκ : ℵ₀ ≤ familyCardinal := aleph0_le_continuum.trans (Order.le_succ _)
  have hlim := isSuccLimit_ord hκ
  have hcard : #(Set.Iio familyCardinal.ord × Set.Iio familyCardinal.ord) =
      #(Set.Iio familyCardinal.ord) := by
    simp only [mk_prod, Cardinal.mk_Iio_ordinal, card_ord, Cardinal.lift_id]
    exact mul_eq_self (Cardinal.aleph0_le_lift.mpr hκ)
  let e := (Cardinal.eq.mp hcard).some
  let X (i : Set.Iio familyCardinal.ord) : Set Ordinal := Set.range fun j => (e (i, j)).val
  refine ⟨hlim, X, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact (e (i, j)).property
    · intro β hβ
      by_contra! h
      let g : Set.Iio familyCardinal.ord → Set.Iio β := fun j =>
        ⟨(e (i, j)).val, h _ ⟨j, rfl⟩⟩
      have hg : Function.Injective g := by
        intro a b hab
        have hab' : (e (i, a)).val = (e (i, b)).val :=
          congrArg (fun x : Set.Iio β => x.val) hab
        exact congrArg Prod.snd (e.injective (Subtype.ext hab'))
      have hc := Cardinal.mk_le_of_injective hg
      simp only [Cardinal.mk_Iio_ordinal, card_ord, Cardinal.lift_le] at hc
      exact (Cardinal.lt_ord.mp hβ).not_ge hc
  · intro i j hij
    refine ⟨0, hlim.bot_lt, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    exact (hij.ne (congrArg Prod.fst (e.injective (Subtype.ext hb.symm)))).elim

/-- A family with bounded pairwise intersections gives distinct cofinal sequences. -/
private theorem not_hasFamily_of_cof_eq_aleph0 {α : Ordinal.{0}}
    (hα : α < familyCardinal.ord) (hcof : α.cof = ℵ₀) : ¬ HasFamily α := by
  classical
  rintro ⟨X, hX, hbound⟩
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq
    (show α.cof.ord = ω by rw [hcof, Cardinal.ord_aleph0])
  have hchoose (i : Set.Iio familyCardinal.ord) (n : Set.Iio (ω : Ordinal.{0})) :=
    (hX i).2 (f n).val (f n).property
  choose g hgMem hgGe using hchoose
  let F (i : Set.Iio familyCardinal.ord) (n : Set.Iio (ω : Ordinal.{0})) : Set.Iio α :=
    ⟨g i n, (hX i).1 (hgMem i n)⟩
  have hne {i j : Set.Iio familyCardinal.ord} (hij : i < j) : F i ≠ F j := by
    intro heq
    obtain ⟨β, hβ, hb⟩ := hbound i j hij
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hf.isCofinal_range ⟨β, hβ⟩
    have hgEq : g i n = g j n := congrArg Subtype.val (congrFun heq n)
    have hmem : g i n ∈ X j := hgEq.symm ▸ hgMem j n
    exact (not_lt_of_ge ((show β ≤ (f n).val from hn).trans (hgGe i n)))
      (hb ⟨hgMem i n, hmem⟩)
  have hF : Function.Injective F := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hne hij h).elim
    · exact hij
    · exact (hne hij h.symm).elim
  have hsize := Cardinal.mk_le_of_injective hF
  simp only [Cardinal.mk_Iio_ordinal, card_ord, mk_arrow, Cardinal.lift_id,
    card_omega0, lift_aleph0] at hsize
  have hpower : (Cardinal.lift.{1} α.card) ^ ℵ₀ ≤ (𝔠 : Cardinal.{1}) := by
    rw [← continuum_power_aleph0]
    exact power_le_power_right (Cardinal.lift_le_continuum.mpr (Cardinal.card_le_iff.mpr hα))
  exact (Order.lt_succ _).not_ge (Cardinal.lift_le_continuum.mp (hsize.trans hpower))

end OMA.S_mo_501555

open OMA.S_mo_501555 in
theorem OMA.solution : type_of% @OMA.S_mo_501555.main := by
  let S := {β : Ordinal.{0} | Order.IsSuccLimit β ∧ HasFamily β}
  have hκ : familyCardinal.ord ∈ S := hasFamily_succ_continuum
  obtain ⟨α, hα, hmin⟩ := wellFounded_lt.has_min S ⟨familyCardinal.ord, hκ⟩
  have hleast : IsLeast S α := ⟨hα, fun β hβ => le_of_not_gt (hmin β hβ)⟩
  refine ⟨α, hleast, ?_⟩
  rcases (hleast.2 hκ).lt_or_eq with hlt | heq
  · by_contra! hcof
    have heqCof := hcof.antisymm (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hα.1))
    exact not_hasFamily_of_cof_eq_aleph0 hlt heqCof hα.2
  · rw [heq, (Cardinal.isRegular_succ aleph0_le_continuum).cof_ord]
    exact aleph0_le_continuum.trans_lt (Order.lt_succ _)
