import OMAStatements.S_mo_489966

open CategoryTheory OMA.S_mo_489966

theorem OMA.solution : type_of% @OMA.S_mo_489966.main := by
  intro G inst F
  have surj : Function.Surjective (OMA.S_mo_489966.compare G F) := by
    intro c
    let a : ∀ n, G n := fun n => (c.val n).out
    have ha (n : ℕ) : Quotient.mk (isoSetoid (G n)) (a n) = c.val n :=
      Quotient.out_eq _
    have ht (n : ℕ) : Nonempty ((F n).obj (a (n + 1)) ≅ a n) := by
      apply Quotient.exact (s := isoSetoid (G n))
      change pi0Map (F n) (Quotient.mk (isoSetoid _) (a (n + 1))) =
        Quotient.mk (isoSetoid _) (a n)
      rw [ha, ha, c.property n]
    let x : TwoLimObj G F := ⟨a, fun n => Classical.choice (ht n)⟩
    exact ⟨Quotient.mk (twoLimSetoid G F) x, Subtype.ext (funext ha)⟩
  refine ⟨surj, fun full => ⟨?_, surj⟩⟩
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro x y h
  have h0 : Quotient.mk (isoSetoid (G 0)) (x.obj 0) =
      Quotient.mk (isoSetoid (G 0)) (y.obj 0) :=
    congrArg (fun c : LimPi0 G F => c.val 0) h
  have e0 : Nonempty (x.obj 0 ≅ y.obj 0) := Quotient.exact h0
  let step (n : ℕ) (e : x.obj n ≅ y.obj n) : x.obj (n + 1) ≅ y.obj (n + 1) :=
    asIso ((F n).preimage ((x.trans n).hom ≫ e.hom ≫ (y.trans n).inv))
  let e : ∀ n, x.obj n ≅ y.obj n :=
    Nat.rec (motive := fun n => x.obj n ≅ y.obj n) (Classical.choice e0) step
  apply Quotient.sound
  refine ⟨⟨e, ?_⟩⟩
  intro n
  change (F n).map (step n (e n)).hom ≫ (y.trans n).hom =
    (x.trans n).hom ≫ (e n).hom
  simp [step, Category.assoc]
