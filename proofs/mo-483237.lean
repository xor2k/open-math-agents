import OMAStatements.S_mo_483237
import Mathlib

open OMA.S_mo_483237

theorem OMA.solution : type_of% @OMA.S_mo_483237.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U Xbar Xtil _ _ _ j f hj hf ⟨g, hgcont, hfg, hgf⟩
    let jtil0 : U → Xtil := fun u => (g ⟨j u, ⟨u, rfl⟩⟩).1
    have hfcomp : f ∘ jtil0 = j := funext fun u => hfg ⟨j u, ⟨u, rfl⟩⟩
    have hrange0 : Set.range jtil0 = f ⁻¹' Set.range j := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact (g ⟨j u, ⟨u, rfl⟩⟩).2
      · intro hx
        have ⟨u, hu⟩ := hx
        refine ⟨u, ?_⟩
        have heq : (⟨j u, ⟨u, rfl⟩⟩ : Set.range j) = ⟨f x, hx⟩ := Subtype.ext hu
        change (g ⟨j u, ⟨u, rfl⟩⟩).1 = x
        rw [heq]
        exact congrArg Subtype.val (hgf ⟨x, hx⟩)
    refine ⟨⟨jtil0, ⟨hfcomp, hrange0⟩, ?_⟩, ?_⟩
    · intro jtil' ⟨hf', _⟩
      funext u
      have hmem : jtil' u ∈ f ⁻¹' Set.range j := by
        change f (jtil' u) ∈ Set.range j
        have : f (jtil' u) = j u := congrFun hf' u
        rw [this]
        exact ⟨u, rfl⟩
      have heq : (⟨f (jtil' u), hmem⟩ : Set.range j) = ⟨j u, ⟨u, rfl⟩⟩ :=
        Subtype.ext (congrFun hf' u)
      have := congrArg Subtype.val (hgf ⟨jtil' u, hmem⟩)
      rw [heq] at this
      exact this.symm
    · intro jtil' hf' hrange'
      have heq_j : jtil' = jtil0 := by
        funext u
        have hmem : jtil' u ∈ f ⁻¹' Set.range j := by
          change f (jtil' u) ∈ Set.range j
          have : f (jtil' u) = j u := congrFun hf' u
          rw [this]
          exact ⟨u, rfl⟩
        have heq : (⟨f (jtil' u), hmem⟩ : Set.range j) = ⟨j u, ⟨u, rfl⟩⟩ :=
          Subtype.ext (congrFun hf' u)
        have := congrArg Subtype.val (hgf ⟨jtil' u, hmem⟩)
        rw [heq] at this
        exact this.symm
      subst heq_j
      have hjcont : Continuous jtil0 :=
        continuous_subtype_val.comp (hgcont.comp (hj.continuous.subtype_mk fun u => ⟨u, rfl⟩))
      have hinj : Function.Injective jtil0 := fun u v huv => by
        apply hj.injective
        have := congrArg f huv
        simpa [jtil0, hfg] using this
      have hopen : IsOpenMap jtil0 := by
        intro s hs
        have hjs : IsOpen (j '' s) := hj.isOpenMap s hs
        have heq_im : jtil0 '' s = f ⁻¹' (j '' s) := by
          ext x
          constructor
          · rintro ⟨u, hu, rfl⟩
            change f (jtil0 u) ∈ j '' s
            rw [hfg]
            exact ⟨u, hu, rfl⟩
          · intro hx
            obtain ⟨u, hu, hju⟩ := hx
            have hxpre : x ∈ f ⁻¹' Set.range j := ⟨u, hju⟩
            refine ⟨u, hu, ?_⟩
            have heq : (⟨j u, ⟨u, rfl⟩⟩ : Set.range j) = ⟨f x, hxpre⟩ := Subtype.ext hju
            change (g ⟨j u, ⟨u, rfl⟩⟩).1 = x
            rw [heq]
            exact congrArg Subtype.val (hgf ⟨x, hxpre⟩)
        rw [heq_im]
        exact hjs.preimage hf
      have hoe : Topology.IsOpenEmbedding jtil0 :=
        Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hjcont hinj hopen
      have hcomp_eq : (Set.range jtil0)ᶜ = f ⁻¹' (Set.range j)ᶜ := by
        rw [hrange0]; rfl
      refine ⟨hoe, hoe.isOpen_range.isClosed_compl, hcomp_eq, fun hdense => ?_⟩
      exact hdense.interior_compl
  · intro Xbar Xtil _ _ f hcomp hf hsurj
    refine ⟨?_⟩
    have : f '' Set.univ = Set.univ := Set.image_univ_of_surjective hsurj
    rw [← this]
    exact hcomp.isCompact_univ.image hf
  · intro X m D
    exact Set.compl_iUnion D
  · intro X chi D1 D2 hinc hemp
    have htot := hinc (D1 ∪ D2) (D1 ∪ D2)ᶜ
    rw [Set.union_compl_self, Set.inter_compl_self, hemp, add_zero] at htot
    have h12 := hinc D1 D2
    linarith
