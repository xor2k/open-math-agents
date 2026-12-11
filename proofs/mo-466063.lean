import OMAStatements.S_mo_466063

open OMA.S_mo_466063

theorem OMA.solution : type_of% @OMA.S_mo_466063.main := by
  intro k A _ _ _ _ n M N _ _ _ _ _ _ E _ _ _ _ _ hE f g hsplit hcomponents hdim i
  rcases hcomponents i with hinj | hsurj
  · exfalso
    let V : Fin n → Type _ := fun j => E (i.succAbove j)
    let : ∀ j, Nontrivial (V j) := fun j => (hE (i.succAbove j)).1
    let inc : (∀ j, V j) →ₗ[A] (∀ j, E j) :=
      { toFun := Fin.insertNth i 0
        map_add' := by
          intro x y
          funext j
          rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩ <;> simp
        map_smul' := by
          intro a x
          funext j
          rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩ <;> simp }
    apply hdim (Fin n) (Fintype.card_fin n) V (g.comp inc)
    intro x y hxy
    have hz : inc (x - y) ∈ LinearMap.ker g := by
      change g (inc (x - y)) = 0
      rw [map_sub, map_sub, sub_eq_zero]
      exact hxy
    rw [← hsplit.2.2.1] at hz
    obtain ⟨m, hm⟩ := hz
    have hmi : ((LinearMap.proj i).comp f) m = ((LinearMap.proj i).comp f) 0 := by
      change f m i = f 0 i
      rw [hm, map_zero]
      exact Fin.insertNth_apply_same i 0 (x - y)
    have hzero : inc (x - y) = 0 := by
      rw [← hm, hinj hmi, map_zero]
    apply sub_eq_zero.mp
    funext j
    have hj := congrFun hzero (i.succAbove j)
    change Fin.insertNth i 0 (x - y) (i.succAbove j) = 0 at hj
    change (x - y) j = 0
    simpa only [Fin.insertNth_apply_succAbove] using hj
  · exact hsurj
