import OMAStatements.S_arxiv_2111_13398

open OMA.S_arxiv_2111_13398

private theorem periodic_two_zero : periodicHomologyIs 2 0 2 := by
  let cycles := (AddMonoidHom.mulLeft (0 : ℤ)).ker
  let reduction : cycles →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp cycles.subtype
  have hsurj : Function.Surjective reduction := by
    intro x
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
    refine ⟨⟨a, ?_⟩, ha⟩
    change 0 * a = 0
    simp
  have hker : (AddMonoidHom.mulLeft (2 : ℤ)).range.comap cycles.subtype = reduction.ker := by
    ext a
    change (∃ b : ℤ, 2 * b = (a : ℤ)) ↔ ((a : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun _ => eq_comm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective reduction hsurj)⟩

private theorem periodic_zero_two : periodicHomologyIs 0 2 1 := by
  let : Subsingleton (AddMonoidHom.mulLeft (2 : ℤ)).ker := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have hzero (x : (AddMonoidHom.mulLeft (2 : ℤ)).ker) : (x : ℤ) = 0 := by
      have hx : 2 * (x : ℤ) = 0 := x.property
      exact (mul_eq_zero.mp hx).resolve_left (by decide)
    exact (hzero a).trans (hzero b).symm
  let h : Subsingleton (periodicHomology 0 2) := by
    unfold periodicHomology
    exact (QuotientAddGroup.mk'_surjective _).subsingleton
  let : Unique (periodicHomology 0 2) := @Unique.mk' _ ⟨0⟩ h
  exact ⟨AddEquiv.ofUnique⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have hneg : ¬ Even (-1 : ℤ) := by decide
  by_cases hn : Even n
  · simpa [tateRealPlaceIs, conjugationSign, hn, hneg] using
      And.intro periodic_two_zero periodic_zero_two
  · simpa [tateRealPlaceIs, conjugationSign, hn, hneg] using
      And.intro periodic_zero_two periodic_two_zero
