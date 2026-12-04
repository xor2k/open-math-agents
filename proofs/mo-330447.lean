import OMAStatements.S_mo_330447
open OMA.S_mo_330447
open scoped DirectSum

lemma mo330447_trace_top {R : Type} [Ring R]
    {P : ModuleCat R → Prop} (hP : ClosedClass P) {M : ModuleCat R} (hM : P M) :
    Trace P M = ⊤ := by
  let e : M ≃ₗ[R] (⊤ : Submodule R M) := Submodule.topEquiv.symm
  have ht : P (ModuleCat.of R (⊤ : Submodule R M)) :=
    hP.1 (M := M) (N := ModuleCat.of R (⊤ : Submodule R M)) e.toLinearMap e.surjective hM
  exact top_unique (le_iSup (fun S : {S : Submodule R M // P (ModuleCat.of R S)} => S.val)
    ⟨⊤, ht⟩)

lemma mo330447_trace_mem {R : Type} [Ring R]
    {P : ModuleCat R → Prop} (hP : ClosedClass P) (M : ModuleCat R) :
    P (ModuleCat.of R (Trace P M)) := by
  classical
  let I := {S : Submodule R M // P (ModuleCat.of R S)}
  let V : I → ModuleCat R := fun i => ModuleCat.of R i.val
  let T := Trace P M
  have hle (i : I) : i.val ≤ T :=
    le_iSup (fun S : I => S.val) i
  let g (i : I) : (V i : Type) →ₗ[R] T := Submodule.inclusion (hle i)
  let f : (⨁ i, (V i : Type)) →ₗ[R] T := DirectSum.toModule R I T g
  have hcover : T ≤ (LinearMap.range f).map T.subtype := by
    refine iSup_le ?_
    intro i x hx
    refine ⟨g i ⟨x, hx⟩, ?_, rfl⟩
    refine ⟨DirectSum.lof R I (fun i => (V i : Type)) i ⟨x, hx⟩, ?_⟩
    simp only [f, DirectSum.toModule_lof]
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := hcover x.property
    exact ⟨z, hz.trans (Subtype.ext hy)⟩
  exact hP.1 (M := ModuleCat.of R (⨁ i, (V i : Type)))
    (N := ModuleCat.of R T) f hsurj (hP.2.1 V (fun i => i.property))

theorem OMA.solution : type_of% @OMA.S_mo_330447.main := by
  classical
  intro R _
  constructor
  · intro τ hτ
    obtain ⟨hmap, hidem, hnonzero⟩ := hτ
    have hle {M : ModuleCat R} (S : Submodule R M)
        (hS : Fixed τ (ModuleCat.of R S)) : S ≤ τ M := by
      change τ (ModuleCat.of R S) = ⊤ at hS
      intro x hx
      apply hmap (M := ModuleCat.of R S) (N := M) S.subtype
      exact ⟨⟨x, hx⟩, by rw [hS]; trivial, rfl⟩
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro M N f hf hM
        change τ N = ⊤
        apply top_unique
        intro y _
        obtain ⟨x, rfl⟩ := hf y
        apply hmap (M := M) (N := N) f
        exact ⟨x, by change τ M = ⊤ at hM; rw [hM]; trivial, rfl⟩
      · intro ι V hV
        let D := ModuleCat.of R (⨁ i, (V i : Type))
        change τ D = ⊤
        suffices hall : ∀ x : (⨁ i, (V i : Type)), x ∈ τ D from
          top_unique (fun x _ => hall x)
        intro x
        induction x using DirectSum.induction_on with
        | zero => exact (τ D).zero_mem
        | of i x =>
          let f : V i →ₗ[R] D := DirectSum.lof R ι (fun i => (V i : Type)) i
          change f x ∈ τ D
          have hi : τ (V i) = ⊤ := hV i
          exact hmap (M := V i) (N := D) f ⟨x, by rw [hi]; trivial, rfl⟩
        | add x y hx hy => exact (τ D).add_mem hx hy
      · intro M hM
        exact ⟨τ M, hnonzero M hM, hidem M⟩
    · funext M
      apply le_antisymm
      · exact iSup_le (fun S => hle S.val S.property)
      · exact le_iSup (fun S : {S : Submodule R M // Fixed τ (ModuleCat.of R S)} => S.val)
          ⟨τ M, hidem M⟩
  · intro P hP
    have hmem := mo330447_trace_mem hP
    have htop := @mo330447_trace_top R _ P hP
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro M N f
        apply Submodule.map_le_iff_le_comap.mpr
        refine iSup_le ?_
        intro S
        let U := S.val.map f
        let g : S.val →ₗ[R] U :=
          (f.comp S.val.subtype).codRestrict U (fun x => ⟨x, x.property, rfl⟩)
        have hsurj : Function.Surjective g := by
          intro y
          obtain ⟨x, hx, hxy⟩ := y.property
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
        have hU : P (ModuleCat.of R U) :=
          hP.1 (M := ModuleCat.of R S.val) (N := ModuleCat.of R U) g hsurj S.property
        have hle : U ≤ Trace P N :=
          le_iSup (fun S : {S : Submodule R N // P (ModuleCat.of R S)} => S.val) ⟨U, hU⟩
        intro x hx
        exact hle ⟨x, hx, rfl⟩
      · intro M
        exact htop (hmem M)
      · intro M hM hbot
        obtain ⟨S, hS, hPS⟩ := hP.2.2 M hM
        have hle : S ≤ Trace P M :=
          le_iSup (fun S : {S : Submodule R M // P (ModuleCat.of R S)} => S.val) ⟨S, hPS⟩
        exact hS (le_bot_iff.mp (hbot ▸ hle))
    · funext M
      apply propext
      constructor
      · intro hM
        change Trace P M = ⊤ at hM
        have hf : Function.Surjective (Trace P M).subtype := by
          intro x
          exact ⟨⟨x, by rw [hM]; trivial⟩, rfl⟩
        exact hP.1 (M := ModuleCat.of R (Trace P M)) (N := M)
          (Trace P M).subtype hf (hmem M)
      · exact htop
