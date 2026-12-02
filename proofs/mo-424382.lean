import OMAStatements.S_mo_424382

open scoped Cardinal
open Set
open OMA.S_mo_424382 (PerfectRealSet)

-- Adapted from @LordMike's countable-basis cardinality argument for weakly first countable spaces.
private theorem mk_perfectRealSet_le : #PerfectRealSet ≤ 𝔠 := by
  let B := TopologicalSpace.countableBasis ℝ
  let code : PerfectRealSet → Set B := fun P => {U | (U : Set ℝ) ⊆ P.valᶜ}
  have decode (P : PerfectRealSet) : P.valᶜ = ⋃₀ (Subtype.val '' code P) := by
    have hCode : Subtype.val '' code P = {U ∈ B | U ⊆ P.valᶜ} := by
      ext U
      constructor
      · rintro ⟨⟨V, hV⟩, h, rfl⟩
        exact ⟨hV, h⟩
      · rintro ⟨hU, h⟩
        exact ⟨⟨U, hU⟩, h, rfl⟩
    rw [hCode]
    exact (TopologicalSpace.isBasis_countableBasis ℝ).open_eq_sUnion'
      P.property.1.closed.isOpen_compl
  have hInjective : Function.Injective code := by
    intro P Q h
    apply Subtype.ext
    apply compl_injective
    rw [decode P, decode Q, h]
  calc
    #PerfectRealSet ≤ #(Set B) := Cardinal.mk_le_of_injective hInjective
    _ = 2 ^ #B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero
      (TopologicalSpace.countable_countableBasis ℝ).le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

private theorem continuum_le_mk_perfect (P : PerfectRealSet) : 𝔠 ≤ #P.val := by
  obtain ⟨u, hRange, _, hu⟩ := P.property.1.exists_nat_bool_injection P.property.2
  have hCard : #(ℕ → Bool) ≤ #P.val :=
    Cardinal.mk_le_of_injective
      (f := fun z => ⟨u z, hRange (mem_range_self z)⟩)
      (fun _ _ h => hu (congrArg Subtype.val h))
  simpa only [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mk_bool,
    Cardinal.two_power_aleph0] using hCard

-- Each proper initial segment of the initial ordinal is smaller than every set in the family.
private theorem exists_distinct_representatives {α β : Type} (S : α → Set β)
    (hS : ∀ a, #α ≤ #(S a)) : ∃ x : α → β, Function.Injective x ∧ ∀ a, x a ∈ S a := by
  classical
  let ι := (Cardinal.ord (#α)).ToType
  have hι : #ι = #α := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp hι
  have hIio (i : ι) : #(Iio i) < #α := by
    calc
      #(Iio i) < #ι := Cardinal.mk_Iio_lt i (by simp [ι])
      _ = #α := hι
  have exists_fresh (i : ι) (previous : ∀ j : ι, j < i → β) :
      ∃ x ∈ S (e i), x ∉ range (fun j : Iio i => previous j.1 j.2) := by
    apply Set.not_subset.mp
    intro h
    exact (hIio i).not_ge <|
      (hS (e i)).trans ((Cardinal.mk_le_mk_of_subset h).trans Cardinal.mk_range_le)
  let chooseFresh (i : ι) (previous : ∀ j : ι, j < i → β) : β :=
    (exists_fresh i previous).choose
  let x : ι → β := wellFounded_lt.fix chooseFresh
  have hx (i : ι) : x i ∈ S (e i) ∧ x i ∉ range (fun j : Iio i => x j.1) := by
    have hStep : x i = chooseFresh i (fun j _ => x j) := WellFounded.fix_eq _ _ _
    rw [hStep]
    exact (exists_fresh i (fun j _ => x j)).choose_spec
  have hInjective : Function.Injective x := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim ((hx j).2 ⟨⟨i, hij⟩, h⟩)
    · exact hij
    · exact False.elim ((hx i).2 ⟨⟨j, hji⟩, h.symm⟩)
  refine ⟨x ∘ e.symm, hInjective.comp e.symm.injective, fun a => ?_⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (hx (e.symm a)).1

private theorem exists_outside {K : Set ℝ} (hK : K ≠ univ) : ∃ y, y ∉ K := by
  obtain ⟨y, _, hy⟩ := Set.not_subset.mp (mt Set.univ_subset_iff.mp hK)
  exact ⟨y, hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_424382.main := by
  constructor
  · intro K hK
    rintro ⟨g, hg⟩
    obtain ⟨y, hy⟩ := exists_outside hK
    obtain ⟨x, hx⟩ := K.property.2
    apply hy ((hg (y - g x) K).1 ?_)
    refine ⟨x, hx, ?_⟩
    change g x + (y - g x) = y
    rw [add_comm, sub_add_cancel]
  · intro f K
    constructor
    · rintro ⟨g, hg⟩ hK
      apply hg 0 K
      rw [hK]
      exact subset_univ _
    · intro hK
      obtain ⟨y, hy⟩ := exists_outside hK
      have hPairs : #(ℝ × PerfectRealSet) ≤ 𝔠 := calc
        #(ℝ × PerfectRealSet) = 𝔠 * #PerfectRealSet := by
          simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real]
        _ ≤ 𝔠 * 𝔠 := mul_le_mul_right mk_perfectRealSet_le _
        _ = 𝔠 := Cardinal.continuum_mul_self
      -- 00GB's MathOverflow construction assigns each pair a fresh point in its perfect set.
      obtain ⟨x, hInjective, hx⟩ := exists_distinct_representatives
        (fun p : ℝ × PerfectRealSet => p.2.val)
        (fun p => hPairs.trans (continuum_le_mk_perfect p.2))
      let : Nonempty (ℝ × PerfectRealSet) := ⟨(0, K)⟩
      let index := Function.invFun x
      have hIndex : Function.LeftInverse index x := Function.leftInverse_invFun hInjective
      refine ⟨fun z => y - f (index z).1 z, fun i P hsub => hy (hsub ?_)⟩
      refine ⟨x (i, P), hx (i, P), ?_⟩
      change y - f (index (x (i, P))).1 (x (i, P)) + f i (x (i, P)) = y
      rw [hIndex (i, P), sub_add_cancel]
