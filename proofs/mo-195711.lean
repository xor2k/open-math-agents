import OMAStatements.S_mo_195711

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra

namespace OMA.TransferHelper

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

lemma right {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U) (P : MorphismProperty C) :
    (P.strictMap L).rlp = P.rlp.inverseImage U := by
  ext X Y p
  constructor
  · intro hp A B i hi
    exact (adj.hasLiftingProperty_iff i p).mp (hp (L.map i) (P.map_mem_strictMap L i hi))
  · intro hp A B i hi
    rcases hi with ⟨hf⟩
    exact (adj.hasLiftingProperty_iff _ p).mpr (hp _ hf)

lemma two (U : D ⥤ C) (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty] :
    (W.inverseImage U).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    change W (U.map (f ≫ g))
    rw [U.map_comp]
    exact W.comp_mem _ _ hf hg
  of_postcomp f g hg hfg := by
    change W (U.map (f ≫ g)) at hfg
    rw [U.map_comp] at hfg
    exact W.of_postcomp (W' := W) _ _ hg hfg
  of_precomp f g hf hfg := by
    change W (U.map (f ≫ g)) at hfg
    rw [U.map_comp] at hfg
    exact W.of_precomp (W' := W) _ _ hf hfg

end OMA.TransferHelper

theorem OMA.solution : type_of% @OMA.S_mo_195711.main := by
  intro C D _ _ _ _ _ L U adj I J hI hJ _ _
  have eI : (I.strictMap L).rlp = (trivialFibrations C).inverseImage U := by
    rw [OMA.TransferHelper.right adj, hI]
  have eJ : (J.strictMap L).rlp = (fibrations C).inverseImage U := by
    rw [OMA.TransferHelper.right adj, hJ]
  have cells : (J.strictMap L).rlp.llp =
      (transfiniteCompositions (coproducts (J.strictMap L)).pushouts).retracts :=
    llp_rlp_of_hasSmallObjectArgument (J.strictMap L)
  constructor
  · rintro ⟨M, hW, hF⟩
    have eq : (J.strictMap L).rlp.llp = trivialCofibrations D := by
      rw [eJ, ← hF]
      exact llp_eq_of_wfs _ _
    rw [← hW]
    exact le_trans (le_retracts _) (by
      rw [← cells, eq]
      exact inf_le_right)
  · intro h
    letI : CategoryWithWeakEquivalences D := ⟨(weakEquivalences C).inverseImage U⟩
    letI : CategoryWithFibrations D := ⟨(fibrations C).inverseImage U⟩
    letI : CategoryWithCofibrations D := ⟨(I.strictMap L).rlp.llp⟩
    have two : (weakEquivalences D).HasTwoOutOfThreeProperty :=
      OMA.TransferHelper.two U (weakEquivalences C)
    have ret : (weakEquivalences D).IsStableUnderRetracts := by
      change ((weakEquivalences C).inverseImage U).IsStableUnderRetracts
      infer_instance
    have tf : trivialFibrations D = (I.strictMap L).rlp := by rw [eI]; rfl
    have fib : fibrations D = (J.strictMap L).rlp := eJ.symm
    have weak : (J.strictMap L).rlp.llp ≤ weakEquivalences D := by
      rw [cells]
      exact le_trans (retracts_monotone h) (weakEquivalences D).retracts_le
    have tc : trivialCofibrations D = (J.strictMap L).rlp.llp := by
      apply le_antisymm
      · intro A B i hi
        have hiC : (I.strictMap L).rlp.llp i := hi.1
        have hiW : weakEquivalences D i := hi.2
        let d := factorizationData (J.strictMap L).rlp.llp (J.strictMap L).rlp i
        have hpW : weakEquivalences D d.p :=
          (weakEquivalences D).of_precomp d.i d.p (weak _ d.hi) (by rw [d.fac]; exact hiW)
        have hp : (I.strictMap L).rlp d.p := by
          rw [← tf]
          exact ⟨by rw [fib]; exact d.hp, hpW⟩
        have lift : HasLiftingProperty i d.p := hiC _ hp
        exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
      · apply le_inf _ weak
        change (J.strictMap L).rlp.llp ≤ (I.strictMap L).rlp.llp
        apply antitone_llp
        rw [← tf, ← fib]
        exact inf_le_left
    let M : ModelCategory D :=
      { cm3b := by rw [fib]; infer_instance
        cm3c := by
          change (I.strictMap L).rlp.llp.IsStableUnderRetracts
          infer_instance
        cm4a i p _ _ _ := by
          have hi := mem_trivialCofibrations i
          have hp := mem_fibrations p
          rw [tc] at hi
          rw [fib] at hp
          exact hi p hp
        cm4b i p _ _ _ := by
          have hi : (I.strictMap L).rlp.llp i := mem_cofibrations i
          have hp := mem_trivialFibrations p
          rw [tf] at hp
          exact hi p hp
        cm5a := by rw [tc, fib]; infer_instance
        cm5b := by
          rw [tf]
          change HasFactorization (I.strictMap L).rlp.llp (I.strictMap L).rlp
          infer_instance }
    exact ⟨M, rfl, rfl⟩
