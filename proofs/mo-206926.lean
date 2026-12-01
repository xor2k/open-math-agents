import OMAStatements.S_mo_206926

open OMA.S_mo_206926

variable {A B : Type} [Setoid A] [Setoid B] {f : B → A}

private theorem relatedSymm {x y : T f} (h : R x y) : R y x := by
  induction h with
  | node ha _ ih =>
    exact .node (Setoid.symm ha) (fun i j hij => ih j i (Setoid.symm hij))

private theorem relatedTrans {x y z : T f} (hxy : R x y) (hyz : R y z) : R x z := by
  induction hxy generalizing z with
  | @node a b k l hab _ ih =>
    cases hyz with
    | node hbc hlm =>
      refine .node (Setoid.trans hab hbc) ?_
      intro i j hij
      let p : Pos f b := ⟨i.val, Setoid.trans i.property hab⟩
      exact ih i p (Setoid.refl _) (hlm p j hij)

private def assemble (u : P f (W f) WR) : W f :=
  ⟨.sup u.1 (fun i => (u.2.val i).val), .node (Setoid.refl _) u.2.property⟩

private theorem branchRelated {a : A} {k : Pos f a → T f}
    (ht : R (.sup a k) (.sup a k)) : ∀ i j, i.val ≈ j.val → R (k i) (k j) := by
  cases ht with
  | node _ hk => exact hk

variable {X : Type} {r : X → X → Prop}

/-- An evaluation assigns values to all branches that respect the fiber setoid. -/
private inductive Evaluates (h : P f X r → X) : T f → X → Prop where
  | node {a : A} {k : Pos f a → T f}
      (v : {l : Pos f a → X // ∀ i j, i.val ≈ j.val → r (l i) (l j)}) :
      (∀ i, Evaluates h (k i) (v.val i)) → Evaluates h (.sup a k) (h ⟨a, v⟩)

private theorem evaluatedRelated {h : P f X r → X}
    (hh : ∀ u v, PR u v → r (h u) (h v)) {t t' : T f} (ht : R t t')
    {x y : X} (hx : Evaluates h t x) (hy : Evaluates h t' y) : r x y := by
  induction ht generalizing x y with
  | node ha _ ih =>
    cases hx with
    | node v hv =>
      cases hy with
      | node v' hv' =>
        exact hh _ _ ⟨ha, fun i j hij => ih i j hij (hv i) (hv' j)⟩

private noncomputable def evaluate (h : P f X r → X) (hh : ∀ u v, PR u v → r (h u) (h v)) :
    (t : T f) → R t t → {x : X // Evaluates h t x} := by
  intro t
  induction t with
  | sup a k ih =>
    intro ht
    let child (i : Pos f a) := ih i (branchRelated ht i i (Setoid.refl _))
    let v : {l : Pos f a → X // ∀ i j, i.val ≈ j.val → r (l i) (l j)} :=
      ⟨fun i => (child i).val, fun i j hij =>
        evaluatedRelated hh (branchRelated ht i j hij) (child i).property (child j).property⟩
    exact ⟨h ⟨a, v⟩, .node v (fun i => (child i).property)⟩

theorem OMA.solution : type_of% @OMA.S_mo_206926.main := by
  intro A B _ _ f _
  refine ⟨⟨fun w => w.property, fun h => relatedSymm h, fun h₁ h₂ => relatedTrans h₁ h₂⟩,
    assemble, fun _ => rfl, ?_, ?_⟩
  · intro u v huv
    exact .node huv.1 huv.2
  · intro X r hr h hh
    let fold (w : W f) := (evaluate h hh w.val w.property).val
    have evalFold (w : W f) : Evaluates h w.val (fold w) :=
      (evaluate h hh w.val w.property).property
    have extFold (x y : W f) (hxy : WR x y) : r (fold x) (fold y) :=
      evaluatedRelated hh hxy (evalFold x) (evalFold y)
    have foldNode (u : P f (W f) WR) :
        r (fold (assemble u))
          (h ⟨u.1, ⟨fun i => fold (u.2.val i), fun i j q => extFold _ _ (u.2.property i j q)⟩⟩) :=
      evaluatedRelated hh (assemble u).property (evalFold (assemble u))
        (.node _ (fun i => evalFold (u.2.val i)))
    refine ⟨fold, extFold, foldNode, ?_⟩
    intro g eg gNode
    have unique (t : T f) : ∀ ht : R t t, r (g ⟨t, ht⟩) (fold ⟨t, ht⟩) := by
      induction t with
      | sup a k ih =>
        intro ht
        let child (i : Pos f a) : W f := ⟨k i, branchRelated ht i i (Setoid.refl _)⟩
        let u : P f (W f) WR := ⟨a, ⟨child, branchRelated ht⟩⟩
        change r (g (assemble u)) (fold (assemble u))
        refine hr.trans (gNode u) (hr.trans ?_ (hr.symm (foldNode u)))
        apply hh
        refine ⟨Setoid.refl _, ?_⟩
        intro i j hij
        exact hr.trans (ih i (child i).property) (extFold _ _ (branchRelated ht i j hij))
    exact fun w => unique w.val w.property
