import OMAStatements.S_mo_448808

open OMA.S_mo_448808

theorem OMA.solution : type_of% @OMA.S_mo_448808.main := by
  constructor
  · intro M F _ _ P h b
    have hdiag (x : M) (v : F x) : P x x v = v :=
      (P x x).injective (h x x x v)
    let ev : parallelEnd M F P →ₐ[ℝ] Module.End ℝ (F b) :=
      { toFun := fun s => s.val b
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hinj : Function.Injective ev := by
      intro s t he
      change s.val b = t.val b at he
      have hs : ∀ x y v, P x y (s.val x v) = s.val y (P x y v) := s.property
      have ht : ∀ x y v, P x y (t.val x v) = t.val y (P x y v) := t.property
      apply Subtype.ext
      funext x
      apply LinearMap.ext
      intro v
      apply (P x b).injective
      rw [hs x b v, ht x b v, he]
    have hsurj : Function.Surjective ev := by
      intro f
      let s (x : M) : Module.End ℝ (F x) :=
        (P b x).toLinearMap.comp (f.comp (P x b).toLinearMap)
      have hs : s ∈ parallelEnd M F P := by
        intro x y v
        change P x y (P b x (f (P x b v))) = P b y (f (P y b (P x y v)))
        rw [h b x y (f (P x b v)), h x y b v]
      refine ⟨⟨s, hs⟩, ?_⟩
      apply LinearMap.ext
      intro v
      change P b b (f (P b b v)) = f v
      simp only [hdiag]
    exact ⟨AlgEquiv.ofBijective ev ⟨hinj, hsurj⟩, fun _ => rfl⟩
  · let a : Module.End ℝ (ℝ × ℝ) := (LinearMap.snd ℝ ℝ ℝ).prod 0
    let b : Module.End ℝ (ℝ × ℝ) := (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
    refine ⟨a, b, ?_⟩
    intro he
    have hv := congrArg (fun f : Module.End ℝ (ℝ × ℝ) => (f (1, 0)).1) he
    change (1 : ℝ) = 0 at hv
    exact one_ne_zero hv
