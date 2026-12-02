import OMAStatements.S_mo_268602

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.MonoidalClosed OMA.S_mo_268602

theorem OMA.solution : type_of% @OMA.S_mo_268602.main := by
  intro C D _ _ _ _ _ _ F _ _ hsep hlift X Y
  have compare_point (p : 𝟙_ C ⟶ (ihom X).obj Y) :
      uncurry' ((ε F ≫ F.map p) ≫ comparison F X Y) = F.map (uncurry' p) := by
    rw [uncurry', uncurry_natural_left, comparison, uncurry_curry]
    simp only [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      right_unitality_inv_assoc, ← F.map_comp, uncurry', uncurry_eq]
  constructor
  intro Z f g h
  apply hsep.def f g
  intro z
  obtain ⟨p, hp⟩ := hlift ((ihom X).obj Y) (z ≫ f)
  obtain ⟨q, hq⟩ := hlift ((ihom X).obj Y) (z ≫ g)
  change ε F ≫ F.map p = z ≫ f at hp
  change ε F ≫ F.map q = z ≫ g at hq
  have hpq : (ε F ≫ F.map p) ≫ comparison F X Y =
      (ε F ≫ F.map q) ≫ comparison F X Y := by
    rw [hp, hq, Category.assoc, Category.assoc, h]
  have huv := congrArg (fun r => uncurry' r) hpq
  rw [compare_point, compare_point] at huv
  have hpq' : p = q := uncurry'_injective (F.map_injective huv)
  rw [← hp, ← hq, hpq']
