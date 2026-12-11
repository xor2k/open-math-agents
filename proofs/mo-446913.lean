import OMAStatements.S_mo_446913

theorem OMA.solution : type_of% @OMA.S_mo_446913.main := by
  intro X Y _ _ n _hn x y q hq hb hfib f g hf hg hind
  let q₀ : GenLoop (Fin n) X x := ⟨q, hb⟩
  have heq : OMA.S_mo_446913.induced n x y f hf (Quotient.mk'' q₀) =
      OMA.S_mo_446913.induced n x y g hg (Quotient.mk'' q₀) :=
    congr_fun hind (Quotient.mk'' q₀)
  have hrel : (f.comp q).HomotopicRel (g.comp q) (Cube.boundary (Fin n)) :=
    Quotient.exact heq
  obtain ⟨H⟩ := hrel
  let Kfun : ↑unitInterval × X → Y := fun p => H (p.1, Function.surjInv hq.surjective p.2)
  have hK_comp : ∀ t a, Kfun (t, q a) = H (t, a) := by
    intro t a
    dsimp [Kfun]
    rcases hfib (Function.surjInv hq.surjective (q a)) a
        (Function.surjInv_eq hq.surjective (q a)) with h | ⟨hb1, hb2⟩
    · rw [h]
    · rw [H.eq_fst t hb1, H.eq_fst t hb2, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        Function.surjInv_eq hq.surjective (q a)]
  have hK_cont : Continuous Kfun := by
    refine hq.continuous_lift_prod_right ?_
    have hfun : (fun p : ↑unitInterval × (Fin n → ↑unitInterval) => Kfun (p.1, q p.2)) = H := by
      ext p
      exact hK_comp p.1 p.2
    rw [hfun]
    exact H.continuous
  refine ⟨⟨⟨Kfun, hK_cont⟩, ?_, ?_⟩⟩
  · intro x'
    obtain ⟨a, rfl⟩ := hq.surjective x'
    change Kfun (0, q a) = f (q a)
    rw [hK_comp 0 a]
    exact H.map_zero_left a
  · intro x'
    obtain ⟨a, rfl⟩ := hq.surjective x'
    change Kfun (1, q a) = g (q a)
    rw [hK_comp 1 a]
    exact H.map_one_left a
