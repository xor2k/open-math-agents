import OMAStatements.S_mo_154342

open OMA.S_mo_154342

namespace OMA.Mo154342

-- The two sides of a copying equation sample every entry of the operation being copied.
private def copyEq (i : ℕ) : Constraint :=
  .eqn (.app i (.var 0) (.app 4 (.var 0) (.var 1)))
    (.app 6 (.app 5 (.var 0) (.var 1)) (.var 0))

-- Applying a common Latin operation pads the two sides with a missing variable.
private def padded (l r : Term) (i : ℕ) : Constraint :=
  .eqn (.app 2 l (.var i)) (.app 3 r (.var i))

private def divisionEq : Constraint :=
  padded (.app 0 (.var 0) (.app 1 (.var 0) (.var 1))) (.var 1) 0

private def rightUnitEq : Constraint :=
  padded (.app 0 (.var 0) (.app 1 (.var 1) (.var 1))) (.var 0) 1

private def leftUnitEq : Constraint :=
  padded (.app 0 (.app 1 (.var 1) (.var 1)) (.var 0)) (.var 0) 1

private def system : List Constraint :=
  [copyEq 0, copyEq 2, copyEq 3, copyEq 7,
    divisionEq, rightUnitEq, leftUnitEq, .noCompletion 0 1 7]

private lemma systemValid (c : Constraint) (hc : c ∈ system) : c.Valid := by
  simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Constraint.Valid, Constraint.ops, copyEq, divisionEq, rightUnitEq, leftUnitEq,
      padded, Term.ops, Term.vars] <;> decide

private def loopMul : Op (Fin 5) :=
  fun x y => (![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 0, 1],
    ![3, 4, 1, 2, 0], ![4, 2, 0, 1, 3]] : Fin 5 → Fin 5 → Fin 5) x y

private def loopDiv : Op (Fin 5) :=
  fun x y => (![![0, 1, 2, 3, 4], ![1, 0, 4, 2, 3], ![3, 4, 0, 1, 2],
    ![4, 2, 3, 0, 1], ![2, 3, 1, 4, 0]] : Fin 5 → Fin 5 → Fin 5) x y

private lemma finiteLatin (m : Op (Fin 5))
    (hl : ∀ x y z, m x y = m x z → y = z)
    (hr : ∀ x y z, m y x = m z x → y = z) : Latin m := by
  constructor
  · intro x
    have hinj : Function.Injective (m x) := fun _ _ h => hl x _ _ h
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  · intro x
    have hinj : Function.Injective (fun y => m y x) := fun _ _ h => hr x _ _ h
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private lemma loopMulLatin : Latin loopMul := finiteLatin loopMul (by decide) (by decide)

private lemma loopDivLatin : Latin loopDiv := finiteLatin loopDiv (by decide) (by decide)

private lemma loopLeftUnit : ∀ x, loopMul 0 x = x := by decide

private lemma loopRightUnit : ∀ x, loopMul x 0 = x := by decide

private lemma loopDivision : ∀ x y, loopMul x (loopDiv x y) = y := by decide

private lemma loopDivDiag : ∀ x, loopDiv x x = 0 := by decide

private lemma loopDivZero : ∀ x, loopDiv 0 x = x := by decide

private def modelOps (i : ℕ) : Op (Fin 5) :=
  if i = 1 then loopDiv else if i = 6 then fun x y => loopMul y x else loopMul

private lemma loopNoCompletion : (Constraint.noCompletion 0 1 7).Holds modelOps := by
  intro ⟨h, _, eq⟩
  change ∀ x y z, h (loopMul x y) (loopDiv y z) = loopMul x z at eq
  have hh (x z : Fin 5) : h x z = loopMul x z := by
    simpa only [loopRightUnit, loopDivZero] using eq x 0 z
  have bad := eq 1 1 3
  rw [hh] at bad
  exact (by decide : loopMul (loopMul 1 1) (loopDiv 1 3) ≠ loopMul 1 3) bad

private lemma modelCopy (i : ℕ) (hi : modelOps i = loopMul) :
    (copyEq i).Holds modelOps := by
  intro v
  change modelOps i (v 0) (loopMul (v 0) (v 1)) = loopMul (v 0) (loopMul (v 0) (v 1))
  rw [hi]

private lemma modelPadded (l r : Term) (i : ℕ)
    (h : ∀ v : ℕ → Fin 5, l.eval modelOps v = r.eval modelOps v) :
    (padded l r i).Holds modelOps := by
  intro v
  exact congrArg (fun w => loopMul w (v i)) (h v)

private lemma systemModel : Models system modelOps := by
  refine ⟨⟨0⟩, ?_, ?_⟩
  · intro i
    by_cases h₁ : i = 1
    · simpa only [modelOps, if_pos h₁] using loopDivLatin
    by_cases h₆ : i = 6
    · rw [modelOps, if_neg h₁, if_pos h₆]
      exact ⟨loopMulLatin.2, loopMulLatin.1⟩
    · simpa only [modelOps, if_neg h₁, if_neg h₆] using loopMulLatin
  · intro c hc
    simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact modelCopy 0 rfl
    · exact modelCopy 2 rfl
    · exact modelCopy 3 rfl
    · exact modelCopy 7 rfl
    · apply modelPadded
      intro v
      exact loopDivision (v 0) (v 1)
    · apply modelPadded
      intro v
      change loopMul (v 0) (loopDiv (v 1) (v 1)) = v 0
      rw [loopDivDiag, loopRightUnit]
    · apply modelPadded
      intro v
      change loopMul (loopDiv (v 1) (v 1)) (v 0) = v 0
      rw [loopDivDiag, loopLeftUnit]
    · exact loopNoCompletion

private def assignment {S : Type} (x y : S) (i : ℕ) : S := if i = 0 then x else y

private lemma copied {S : Type} {q : ℕ → Op S} {i : ℕ}
    (h₄ : Latin (q 4)) (hi : (copyEq i).Holds q) (h₀ : (copyEq 0).Holds q) :
    q i = q 0 := by
  funext x z
  obtain ⟨y, rfl⟩ := (h₄.1 x).2 z
  exact (hi (assignment x y)).trans (h₀ (assignment x y)).symm

private lemma unpad {S : Type} {q : ℕ → Op S} {l r : Term} {i : ℕ}
    (h₂ : Latin (q 2)) (h₃ : q 3 = q 2) (h : (padded l r i).Holds q) (v : ℕ → S) :
    l.eval q v = r.eval q v := by
  apply (h₂.2 (v i)).1
  have he : q 2 (l.eval q v) (v i) = q 3 (r.eval q v) (v i) := h v
  rwa [h₃] at he

-- The two unit identities turn a group isotopy into a multiplicative injection.
private lemma associativeOfGroupIsotope {S : Type} {m : Op S} {e : S}
    (le : ∀ x, m e x = x) (re : ∀ x, m x e = x) (hi : GroupIsotope m) :
    ∀ x y z, m (m x y) z = m x (m y z) := by
  obtain ⟨g, a, b, c, h⟩ := hi
  let _ : Group S := g
  change ∀ x y, c (m x y) = a x * b y at h
  let f (x : S) := (a e)⁻¹ * a x
  have hl (x : S) : c x = a e * b x := by simpa only [le] using h e x
  have hr (x : S) : c x = a x * b e := by simpa only [re] using h x e
  have hb (x : S) : b x = f x * b e := calc
    b x = (a e)⁻¹ * c x := by rw [hl, inv_mul_cancel_left]
    _ = f x * b e := by simp only [hr, f, mul_assoc]
  have ha (x y : S) : a (m x y) = a x * f y := by
    apply mul_right_cancel (b := b e)
    calc
      a (m x y) * b e = c (m x y) := (hr _).symm
      _ = a x * b y := h x y
      _ = (a x * f y) * b e := by rw [mul_assoc, ← hb y]
  have hm (x y : S) : f (m x y) = f x * f y := by
    simp only [f, ha, mul_assoc]
  have hinj : Function.Injective f := fun _ _ he => a.injective (mul_left_cancel he)
  intro x y z
  apply hinj
  simp only [hm, mul_assoc]

end OMA.Mo154342

open OMA.Mo154342

theorem OMA.solution : type_of% @OMA.S_mo_154342.main := by
  refine ⟨system, systemValid, ⟨Fin 5, modelOps, systemModel⟩, ?_⟩
  intro S q ⟨⟨s⟩, latin, holds⟩
  have copies {i : ℕ} (hi : copyEq i ∈ system) : q i = q 0 :=
    copied (latin 4) (holds _ hi) (holds _ (by simp [system]))
  have h₂ : q 2 = q 0 := copies (by simp [system])
  have h₃ : q 3 = q 0 := copies (by simp [system])
  have h₇ : q 7 = q 0 := copies (by simp [system])
  have cancel {l r : Term} {i : ℕ} (h : (padded l r i).Holds q) (v : ℕ → S) :
      l.eval q v = r.eval q v :=
    unpad (latin 2) (h₃.trans h₂.symm) h v
  have div (x y : S) : q 0 x (q 1 x y) = y :=
    cancel (holds divisionEq (by simp [system])) (assignment x y)
  have left (x : S) : q 0 (q 1 s s) x = x :=
    cancel (holds leftUnitEq (by simp [system])) (assignment x s)
  have right (x : S) : q 0 x (q 1 s s) = x :=
    cancel (holds rightUnitEq (by simp [system])) (assignment x s)
  refine ⟨.noCompletion 0 1 7, by simp [system], 0, by simp [Constraint.ops], ?_⟩
  intro hi
  have assoc := associativeOfGroupIsotope left right hi
  apply holds (.noCompletion 0 1 7) (by simp [system])
  refine ⟨q 0, latin 0, ?_⟩
  intro x y z
  rw [h₇, assoc, div]
