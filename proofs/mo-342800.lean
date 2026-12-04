import OMAStatements.S_mo_342800
open OMA.S_mo_342800

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  rintro ⟨M, t, ht, ι, h⟩
  let : TopologicalSpace M := t
  let : SecondCountableTopology M := ht
  classical
  have hex (x : ℝ) : ∃ U ∈ TopologicalSpace.countableBasis M,
      ι x ∈ U ∧ ∀ y : ℝ, ι y ∈ U → y = x := by
    obtain ⟨f, hf, he⟩ := h (fun y => if y = x then true else false)
    let : TopologicalSpace Bool := ⊥
    let : DiscreteTopology Bool := ⟨rfl⟩
    have ho : IsOpen (f ⁻¹' ({true} : Set Bool)) :=
      hf.isOpen_preimage _ (isOpen_discrete _)
    have hx : ι x ∈ f ⁻¹' ({true} : Set Bool) := by
      simpa using congrFun he x
    obtain ⟨U, hU, hxU, hsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open hx ho
    refine ⟨U, hU, hxU, ?_⟩
    intro y hy
    have hyf : f (ι y) = true := hsub hy
    by_contra hne
    simpa [Function.comp_def, hyf, hne] using congrFun he y
  choose U hU hmem hunique using hex
  let : Countable (TopologicalSpace.countableBasis M) :=
    (TopologicalSpace.countable_countableBasis M).to_subtype
  have hinj : Function.Injective
      (fun x => (⟨U x, hU x⟩ : TopologicalSpace.countableBasis M)) := by
    intro x y heq
    have hxy : U x = U y := congrArg Subtype.val heq
    exact hunique y x (hxy ▸ hmem x)
  exact not_countable hinj.countable
