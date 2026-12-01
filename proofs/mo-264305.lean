import OMAStatements.S_mo_264305

theorem OMA.solution : type_of% @OMA.S_mo_264305.main := by
  intro I _ _ _ treeProperty L M _ C stage φ
  dsimp only
  intro hGood hSmall
  let Good := fun (i : I) (a : {j // j ≤ i} → M) =>
    ∀ c : C, ∀ h : stage c ≤ i, (φ c).Realize (fun j => a ⟨j.1, j.2.trans h⟩)
  let Fiber := fun i : I => {a // Good i a}
  let T := Sigma Fiber
  let level : T → I := Sigma.fst
  let leT (s t : T) : Prop :=
    ∃ h : level s ≤ level t,
      ∀ j : {j // j ≤ level s}, s.2.1 j = t.2.1 ⟨j.1, j.2.trans h⟩
  have node_eq {s t : T} (h : level s = level t)
      (agree : ∀ j : {j // j ≤ level s},
        s.2.1 j = t.2.1 ⟨j.1, j.2.trans_eq h⟩) : s = t := by
    rcases s with ⟨i, a⟩
    rcases t with ⟨k, b⟩
    change i = k at h
    subst k
    congr 1
    exact Subtype.ext (funext agree)
  let restrict (t : T) (i : I) (h : i ≤ level t) : Fiber i :=
    ⟨fun j => t.2.1 ⟨j.1, j.2.trans h⟩, fun c hc => t.2.2 c (hc.trans h)⟩
  have fiber_small (i : I) : Cardinal.mk {t : T // level t = i} < Cardinal.mk I := by
    let e : {t : T // level t = i} ≃ Fiber i :=
      { toFun := fun t => t.2 ▸ t.1.2
        invFun := fun a => ⟨⟨i, a⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨k, a⟩, h⟩
          change k = i at h
          subst k
          rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr e]
    exact hSmall i
  obtain ⟨b, hb, hbranch⟩ := treeProperty T level leT
    (fun _ => ⟨le_rfl, fun _ => rfl⟩)
    (by
      rintro s t r ⟨hst, hst'⟩ ⟨htr, htr'⟩
      exact ⟨hst.trans htr, fun j => (hst' j).trans (htr' ⟨j.1, j.2.trans hst⟩)⟩)
    (by
      rintro s t ⟨h, _⟩
      exact h)
    (by
      rintro s t ⟨_, agree⟩ h
      exact node_eq h agree)
    (fun t i h => ⟨⟨i, restrict t i h⟩, rfl, h, fun _ => rfl⟩)
    (by
      rintro s t r ⟨_, hs⟩ ⟨_, ht⟩ h
      exact node_eq h (fun j => (hs j).trans (ht ⟨j.1, j.2.trans_eq h⟩).symm))
    (by
      intro i
      obtain ⟨a, ha⟩ := hGood i
      exact ⟨⟨⟨i, ⟨a, ha⟩⟩, rfl⟩⟩)
    fiber_small
  refine ⟨fun i => (b i).2.1 ⟨i, (hb i).ge⟩, fun c => ?_⟩
  have agree : (fun j : {j // j ≤ stage c} => (b j.1).2.1 ⟨j.1, (hb j.1).ge⟩) =
      (fun j => (b (stage c)).2.1 ⟨j.1, j.2.trans_eq (hb (stage c)).symm⟩) := by
    funext j
    obtain ⟨_, h⟩ := hbranch j.1 (stage c) j.2
    exact h ⟨j.1, (hb j.1).ge⟩
  rw [agree]
  exact (b (stage c)).2.2 c (hb (stage c)).ge
