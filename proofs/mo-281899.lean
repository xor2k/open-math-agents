import OMAStatements.S_mo_281899

open OMA.S_mo_281899

namespace ApartmentProof

private theorem depth_trans {r : Int} {a b : Option Int}
    (h : leVal (some r) a) (k : leVal a b) : leVal (some r) b := by
  cases b with
  | none => exact True.intro
  | some t =>
    cases a with
    | none => exact False.elim k
    | some s => exact Int.le_trans (a := r) (b := s) (c := t) h k

private def weyl : BuildingAction (Int × Bool) Int where
  one := (0, false)
  mul := affMul
  inv := affInv
  act := affAct
  mul_assoc := by
    rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩
    cases i <;> cases j <;> cases k <;> simp [affMul] <;> omega
  one_mul := by
    rintro ⟨a, i⟩
    cases i <;> simp [affMul]
  mul_left_inv := by
    rintro ⟨a, i⟩
    cases i <;> simp [affInv, affMul] <;> omega
  act_one := by
    intro x
    simp [affAct]
  act_mul := by
    rintro ⟨a, i⟩ ⟨b, j⟩ x
    cases i <;> cases j <;> simp [affAct, affMul] <;> omega

end ApartmentProof

open ApartmentProof

theorem OMA.solution : type_of% @OMA.S_mo_281899.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro G B H C A D f F e
    refine ⟨fun x g h => (e g x).symm.trans (congrArg F h), ?_, ?_⟩
    · rintro S g h y ⟨x, hx, rfl⟩
      exact (e g x).symm.trans (congrArg F (h x hx))
    · exact fun S T g sub h x hx => h x (sub x hx)
  · intro G B H C K D A A' A'' f g F L e d a x
    exact (congrArg L (e a x)).trans (d (f a) (F x))
  · intro G B H C K L A D f F k l u v φ e hφ comm x g h
    exact ⟨(e g x).symm.trans (congrArg F h.1),
      (comm g).trans ((congrArg φ h.2).trans hφ)⟩
  · intro U V r
    refine ⟨?_, V.val_add_ge r, ?_⟩
    · unfold mpSub
      rw [V.val_zero]
      exact True.intro
    · intro u h
      unfold mpSub
      rw [V.val_neg]
      exact h
  · intro U V r s u hrs h
    exact depth_trans (a := some s) (r := r) (b := V.val u) hrs h
  · intro U W V D f r u h hu
    exact depth_trans hu (h u)
  · refine ⟨weyl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, i⟩
      change affAct (a, i) 0 = 0 ↔ _
      cases i <;> simp [affAct] <;> omega
    · intro p
      constructor
      · intro h
        have h0 : affAct p 0 = 0 := h 0 (Or.inl rfl)
        have h1 : affAct p 1 = 1 := h 1 (Or.inr rfl)
        rcases p with ⟨a, i⟩
        cases i <;> simp [affAct] at h0 h1 ⊢ <;> omega
      · rintro rfl x _
        exact weyl.act_one x
    · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
    · exact fun _ _ => rfl
  · intro G B H C T A D f F c e
    refine ⟨fun g x => congrArg (fun y => (y, c)) (e g x), ?_⟩
    intro y h
    change (D.act h y, c) = (y, c) ↔ D.act h y = y
    exact ⟨fun p => congrArg Prod.fst p, fun p => congrArg (fun z => (z, c)) p⟩
