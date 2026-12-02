import OMAStatements.S_mo_442553

open Set Filter Topology OMA.S_mo_442553
open scoped Cardinal Ordinal

namespace OMA.S_mo_442553

private theorem canonical_injective {X : Type*} [TopologicalSpace X] :
    Function.Injective (canonical (X := X)) := by
  intro a b h
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  apply Quotient.sound
  intro U hU
  let Q := DiscreteQuotient.ofIsClopen hU
  exact Quotient.exact (congrArg (fun z : ProDiscrete X => z.1 Q) h)

private theorem continuous_canonical {X : Type*} [TopologicalSpace X] :
    Continuous (canonical (X := X)) := by
  apply continuous_quot_lift
  exact (continuous_pi fun Q => Q.proj_continuous).subtype_mk _

/-- In a compact space the selected classes have the finite intersection property. -/
private theorem compact_homeomorphism (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    ∃ e : Quotient (quasicomponentSetoid X) ≃ₜ ProDiscrete X,
      (e : Quotient (quasicomponentSetoid X) → ProDiscrete X) = canonical := by
  have hsurj : Function.Surjective (canonical (X := X)) := by
    intro a
    obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat a.1 a.2
    exact ⟨Quotient.mk _ x, Subtype.ext (funext hx)⟩
  let e := Equiv.ofBijective canonical ⟨canonical_injective, hsurj⟩
  exact ⟨e.toHomeomorphOfContinuousClosed continuous_canonical
    continuous_canonical.isClosedMap, rfl⟩

/-- An ultrafilter selects a class in each finite discrete quotient. -/
private theorem exists_family_of_ultrafilter {X : Type*} [TopologicalSpace X]
    (F : Ultrafilter X) (hfin : ∀ Q : DiscreteQuotient X, Finite Q) :
    ∃ a : ProDiscrete X, ∀ Q, ∀ᶠ x in F, Q.proj x = a.1 Q := by
  classical
  have h (Q : DiscreteQuotient X) : ∃ q : Q, ∀ᶠ x in F, Q.proj x = q := by
    let := hfin Q
    exact F.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨Q.proj x, rfl⟩)
  choose a ha using h
  refine ⟨⟨a, ?_⟩, ha⟩
  intro A B hAB
  obtain ⟨x, hxA, hxB⟩ := ((ha A).and (ha B)).exists
  rw [← hxA, DiscreteQuotient.ofLE_proj, hxB]

private abbrev CountableOrdinals : Type := (ω₁ : Ordinal.{0}).ToType

private noncomputable def ordinalIso : CountableOrdinals ≃o Iio (ω₁ : Ordinal.{0}) :=
  Ordinal.ToType.mk.symm

private noncomputable def ordinalValue (x : CountableOrdinals) : Ordinal.{0} :=
  (ordinalIso x).val

private noncomputable instance : TopologicalSpace CountableOrdinals :=
  TopologicalSpace.induced ordinalValue inferInstance

/-- Every sequence of countable ordinals has a countable upper bound.

Proof adapted from `omega_one_props` in proofs/mo-358485.lean. -/
private theorem countableOrdinal_bound (s : ℕ → CountableOrdinals) :
    ∃ b : Ordinal.{0}, b < ω₁ ∧ ∀ n, ordinalValue (s n) ≤ b := by
  let f : ℕ → Ordinal.{0} := fun n => ordinalValue (s n)
  exact ⟨⨆ n, f n, Ordinal.iSup_lt_omega_one (fun n => (ordinalIso (s n)).property),
    Ordinal.le_iSup f⟩

/-- Every sequence lies in a compact initial interval, so a discrete quotient is finite. -/
private theorem finite_ordinal_quotient (Q : DiscreteQuotient CountableOrdinals) :
    Finite Q := by
  classical
  by_contra h
  let : Infinite Q := not_finite_iff_infinite.mp h
  let e : ℕ ↪ Q := Infinite.natEmbedding Q
  choose s hs using fun n => Q.proj_surjective (e n)
  obtain ⟨b, hb, hsb⟩ := countableOrdinal_bound s
  let K : Set Ordinal.{0} := Icc 0 b
  let g : K → CountableOrdinals := fun x => ordinalIso.symm ⟨x.val, x.property.2.trans_lt hb⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg : Continuous g := by
    refine continuous_induced_rng.mpr ?_
    have heq : ordinalValue ∘ g = (Subtype.val : K → Ordinal.{0}) := by
      funext x
      simp [g, ordinalValue]
    rw [heq]
    exact continuous_subtype_val
  have hfin := (isCompact_range (Q.proj_continuous.comp hg)).finite_of_discrete
  apply (Set.infinite_range_of_injective e.injective) (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨ordinalValue (s n), bot_le, hsb n⟩, ?_⟩
  have heq : g ⟨ordinalValue (s n), bot_le, hsb n⟩ = s n :=
    ordinalIso.symm_apply_apply (s n)
  exact (congrArg Q.proj heq).trans (hs n)

/-- A tail ultrafilter on the countable ordinals gives a family with empty intersection. -/
private theorem counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X), ¬ Function.Surjective (canonical (X := X)) := by
  refine ⟨CountableOrdinals, inferInstance, ?_⟩
  have : Nonempty CountableOrdinals :=
    ⟨ordinalIso.symm ⟨0, (Cardinal.isSuccLimit_omega 1).pos⟩⟩
  let F : Ultrafilter CountableOrdinals := Ultrafilter.of atTop
  have hF : (F : Filter CountableOrdinals) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨a, ha⟩ := exists_family_of_ultrafilter F finite_ordinal_quotient
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj a
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  have hx : ordinalValue x < ω₁ := (ordinalIso x).property
  have hsucc : Order.succ (ordinalValue x) < ω₁ :=
    (Cardinal.isSuccLimit_omega 1).succ_lt hx
  let b : CountableOrdinals := ordinalIso.symm ⟨Order.succ (ordinalValue x), Set.mem_Iio.mpr hsucc⟩
  have hb : ordinalValue b = Order.succ (ordinalValue x) := by simp [b, ordinalValue]
  let U : Set CountableOrdinals := ordinalValue ⁻¹' Iio (ordinalValue b)
  have hc : Continuous ordinalValue := continuous_induced_dom
  have hU : IsClopen U := by
    refine ⟨?_, isOpen_Iio.preimage hc⟩
    have heq : Iio (ordinalValue b) = Iic (ordinalValue x) := by
      rw [hb]
      ext y
      change y < Order.succ (ordinalValue x) ↔ y ≤ ordinalValue x
      exact Order.lt_succ_iff
    exact (heq.symm ▸ isClosed_Iic).preimage hc
  let Q := DiscreteQuotient.ofIsClopen hU
  have hxQ : Q.proj x = a.1 Q := congrArg (fun z : ProDiscrete CountableOrdinals => z.1 Q) hz
  have hevent : ∀ᶠ y in F, b ≤ y := hF (eventually_ge_atTop b)
  obtain ⟨y, hyQ, hyb⟩ := ((ha Q).and hevent).exists
  have hxy : x ∈ U ↔ y ∈ U := Quotient.exact (hxQ.trans hyQ.symm)
  have hxU : x ∈ U := by
    change ordinalValue x < ordinalValue b
    rw [hb]
    exact Order.lt_succ _
  exact (not_lt_of_ge (ordinalIso.monotone hyb)) (hxy.mp hxU)

end OMA.S_mo_442553

theorem OMA.solution : type_of% @OMA.S_mo_442553.main :=
  ⟨OMA.S_mo_442553.compact_homeomorphism, OMA.S_mo_442553.counterexample⟩
