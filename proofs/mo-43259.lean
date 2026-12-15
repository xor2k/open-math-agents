import OMAStatements.S_mo_43259

open OMA.S_mo_43259

namespace Resolution

variable {C : Cat} (T : Comonad C) (X : C.Obj)

private theorem face_zero (m : Nat) :
    faceMap T m ⟨0, Nat.zero_lt_succ m⟩ X = T.eps (iterObj T.G m X) := by
  cases m <;> rfl

private theorem degen_zero (m : Nat) :
    degenMap T m ⟨0, Nat.zero_lt_succ m⟩ X = T.delta (iterObj T.G m X) := by
  cases m <;> rfl

private theorem lift_square {W U V Z : C.Obj} {a : C.Hom U Z} {b : C.Hom W U}
    {c : C.Hom V Z} {d : C.Hom W V} (h : C.comp a b = C.comp c d) :
    C.comp (T.G.map a) (T.G.map b) = C.comp (T.G.map c) (T.G.map d) := by
  rw [← T.G.map_comp, ← T.G.map_comp, h]

private theorem lift_id {U V : C.Obj} {a : C.Hom V U} {b : C.Hom U V}
    (h : C.comp a b = C.id U) :
    C.comp (T.G.map a) (T.G.map b) = C.id (T.G.obj U) := by
  rw [← T.G.map_comp, h, T.G.map_id]

private theorem ordered {P : ∀ m : Nat, Fin (m + 1) → Fin (m + 1) → Prop}
    (base : ∀ m j, P m ⟨0, Nat.zero_lt_succ m⟩ j)
    (step : ∀ m i j, P m i j → P (m + 1) i.succ j.succ) :
    ∀ m i j, i.val ≤ j.val → P m i j
  | m, ⟨0, _⟩, j, _ => base m j
  | 0, ⟨_ + 1, hi⟩, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  | _ + 1, ⟨_ + 1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero _ h)
  | m + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, h =>
    step m ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      (ordered base step m _ _ (Nat.le_of_succ_le_succ h))

private theorem face_face :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (faceMap T m i X) (faceMap T (m + 1) j.succ X) =
        C.comp (faceMap T m j X) (faceMap T (m + 1) i.castSucc X) := by
  refine ordered ?_ ?_
  · intro m j
    rw [face_zero]
    exact (T.eps_nat (faceMap T m j X)).symm
  · intro m i j h
    exact lift_square T h

private theorem degen_degen :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (degenMap T (m + 1) j.succ X) (degenMap T m i X) =
        C.comp (degenMap T (m + 1) i.castSucc X) (degenMap T m j X) := by
  refine ordered ?_ ?_
  · intro m j
    rw [degen_zero]
    match m, j with
    | m, ⟨0, _⟩ =>
      rw [degen_zero]
      cases m <;> exact (T.coassoc _).symm
    | 0, ⟨_ + 1, hj⟩ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj))
    | m + 1, ⟨j + 1, hj⟩ =>
      exact T.delta_nat (degenMap T m ⟨j, Nat.lt_of_succ_lt_succ hj⟩ X)
  · intro m i j h
    exact lift_square T h

private theorem face_degen :
    ∀ (m : Nat) (j : Fin (m + 1)),
      C.comp (faceMap T (m + 1) j.castSucc X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X) ∧
      C.comp (faceMap T (m + 1) j.succ X) (degenMap T m j X) = C.id (iterObj T.G (m + 1) X)
  | m, ⟨0, _⟩ => by
    rw [degen_zero]
    constructor
    · exact T.left_counit (iterObj T.G m X)
    · have h := T.right_counit (iterObj T.G m X)
      rw [← face_zero] at h
      exact h
  | 0, ⟨_ + 1, hj⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj))
  | m + 1, ⟨j + 1, hj⟩ => by
    have h := face_degen m ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    exact ⟨lift_id T h.1, lift_id T h.2⟩

private theorem face_left :
    ∀ (m : Nat) (i j : Fin (m + 1)), i.val ≤ j.val →
      C.comp (faceMap T (m + 2) i.castSucc.castSucc X) (degenMap T (m + 1) j.succ X) =
        C.comp (degenMap T m j X) (faceMap T (m + 1) i.castSucc X) := by
  refine ordered ?_ ?_
  · intro m j
    exact (T.eps_nat (degenMap T m j X)).symm
  · intro m i j h
    exact lift_square T h

private theorem face_right :
    ∀ (m : Nat) (j i : Fin (m + 1)), j.val ≤ i.val →
      C.comp (faceMap T (m + 2) i.succ.succ X) (degenMap T (m + 1) j.castSucc X) =
        C.comp (degenMap T m j X) (faceMap T (m + 1) i.succ X) := by
  refine ordered ?_ ?_
  · intro m i
    rw [degen_zero]
    exact T.delta_nat (faceMap T m i X)
  · intro m j i h
    exact lift_square T h

private theorem face_nat {U V : C.Obj} (f : C.Hom U V) :
    ∀ (m : Nat) (i : Fin (m + 1)),
      C.comp (faceMap T m i V) (iterMap T.G (m + 1) f) =
        C.comp (iterMap T.G m f) (faceMap T m i U)
  | m, ⟨0, _⟩ => by
    rw [face_zero, face_zero]
    exact (T.eps_nat (iterMap T.G m f)).symm
  | 0, ⟨_ + 1, hi⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  | m + 1, ⟨i + 1, hi⟩ =>
    lift_square T (face_nat f m ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private theorem extra_last :
    ∀ m : Nat, C.comp (faceMap T m ⟨m, Nat.lt_succ_self m⟩ (T.G.obj X)) (extraDegen T m X) =
      C.id (iterObj T.G m (T.G.obj X))
  | 0 => T.left_counit X
  | m + 1 => lift_id T (extra_last m)

private theorem extra_face :
    ∀ (m : Nat) (i : Fin (m + 1)),
      C.comp (faceMap T (m + 1) i.castSucc (T.G.obj X)) (extraDegen T (m + 1) X) =
        C.comp (extraDegen T m X) (faceMap T m i (T.G.obj X))
  | m, ⟨0, _⟩ => by
    rw [face_zero]
    exact (T.eps_nat (extraDegen T m X)).symm
  | 0, ⟨_ + 1, hi⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  | m + 1, ⟨i + 1, hi⟩ =>
    lift_square T (extra_face m ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

variable {A B : AbGrp}

private theorem exchange (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c, A.add_assoc]

private theorem inverse (x y : A.Carrier) (h : A.add x y = A.zero) : A.neg x = y := by
  calc
    A.neg x = A.add (A.neg x) (A.add x y) := by rw [h, A.add_zero]
    _ = y := by rw [← A.add_assoc, A.add_left_neg, A.zero_add]

private theorem twice (x : A.Carrier) : A.neg (A.neg x) = x :=
  inverse _ _ (A.add_left_neg x)

private theorem sign_next (i : Nat) (x : A.Carrier) :
    altSign (i + 1) x = A.neg (altSign i x) := by
  unfold altSign
  rw [Nat.add_mod]
  cases Nat.mod_two_eq_zero_or_one i with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; exact (twice x).symm

private theorem sign_comm (i j : Nat) (x : A.Carrier) :
    altSign i (altSign j x) = altSign j (altSign i x) := by
  unfold altSign
  split <;> split <;> rfl

private theorem sign_self (i : Nat) (x : A.Carrier) :
    altSign i (altSign i x) = x := by
  unfold altSign
  split
  · rfl
  · exact twice x

private theorem map_sign (f : AbHom A B) (i : Nat) (x : A.Carrier) :
    f.toFun (altSign i x) = altSign i (f.toFun x) := by
  unfold altSign
  split
  · rfl
  · exact f.map_neg x

private theorem sum_step {k : Nat} (f : Fin (k + 1) → A.Carrier) :
    abSum f = A.add (abSum (fun i : Fin k => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩) := rfl

private theorem sum_congr {k : Nat} {f g : Fin k → A.Carrier}
    (h : ∀ i, f i = g i) : abSum f = abSum g :=
  congrArg (abSum (A := A)) (funext h)

private theorem sum_add {k : Nat} (f g : Fin k → A.Carrier) :
    abSum (fun i => A.add (f i) (g i)) = A.add (abSum f) (abSum g) := by
  induction k with
  | zero => exact (A.add_zero _).symm
  | succ k ih =>
    simp only [sum_step, ih]
    exact exchange _ _ _ _

private theorem sum_zero (k : Nat) : abSum (fun _ : Fin k => A.zero) = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_step, ih, A.add_zero]

private theorem map_sum (f : AbHom A B) {k : Nat} (g : Fin k → A.Carrier) :
    f.toFun (abSum g) = abSum (fun i => f.toFun (g i)) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih => simp only [sum_step, f.map_add, ih]

private theorem neg_sum {k : Nat} (f : Fin k → A.Carrier) :
    A.neg (abSum f) = abSum (fun i => A.neg (f i)) := by
  apply inverse
  rw [← sum_add]
  exact (sum_congr (fun i => (A.add_comm _ _).trans (A.add_left_neg (f i)))).trans (sum_zero k)

private theorem sign_sum (i : Nat) {k : Nat} (f : Fin k → A.Carrier) :
    altSign i (abSum f) = abSum (fun j => altSign i (f j)) := by
  unfold altSign
  split
  · rfl
  · exact neg_sum f

private theorem cancel :
    ∀ (k : Nat) (F : Fin (k + 1) → Fin k → A.Carrier),
      (∀ i j : Fin k, i.val ≤ j.val → F j.succ i = A.neg (F i.castSucc j)) →
      abSum (fun j => abSum (F j)) = A.zero
  | 0, F, _ => sum_zero 1
  | k + 1, F, h => by
    let l : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have ih := cancel k (fun j i => F j.castSucc i.castSucc)
      (fun i j hij => h i.castSucc j.castSucc hij)
    rw [sum_step]
    have splitSum :
        abSum (fun j : Fin (k + 1) => abSum (F j.castSucc)) =
          abSum (fun j : Fin (k + 1) => F j.castSucc l) := by
      exact (sum_add (fun j : Fin (k + 1) =>
        abSum (fun i : Fin k => F j.castSucc i.castSucc))
        (fun j => F j.castSucc l)).trans (by rw [ih, A.zero_add])
    rw [splitSum]
    change A.add _ (abSum (F l.succ)) = _
    have hl : F l.succ = fun i => A.neg (F i.castSucc l) :=
      funext (fun i => h i l (Nat.le_of_lt_succ i.isLt))
    rw [hl, ← neg_sum, A.add_comm, A.add_left_neg]

variable (E : ContraAbFunctor C)

private theorem square (n : Nat) (x : (E.obj (iterObj T.G (n + 1) X)).Carrier) :
    cochainDiff T E X (n + 1) (cochainDiff T E X n x) =
      (E.obj (iterObj T.G (n + 3) X)).zero := by
  unfold cochainDiff
  simp only [map_sum, sign_sum, map_sign, ← E.map_comp]
  apply cancel (n + 2)
  intro i j hij
  rw [face_face T X (n + 1) i j hij]
  change altSign (j.val + 1) (altSign i.val _) = _
  rw [sign_next, sign_comm]
  rfl

private theorem natural {U V : C.Obj} (f : C.Hom U V) (n : Nat)
    (y : (E.obj (iterObj T.G (n + 1) V)).Carrier) :
    (E.map (iterMap T.G (n + 2) f)).toFun (cochainDiff T E V n y) =
      cochainDiff T E U n ((E.map (iterMap T.G (n + 1) f)).toFun y) := by
  unfold cochainDiff
  rw [map_sum]
  apply sum_congr
  intro i
  rw [map_sign, ← E.map_comp, face_nat T f (n + 1) i, E.map_comp]

private def diff (m : Nat) (x : (E.obj (iterObj T.G m X)).Carrier) :
    (E.obj (iterObj T.G (m + 1) X)).Carrier :=
  abSum (fun i : Fin (m + 1) => altSign i.val ((E.map (faceMap T m i X)).toFun x))

private def hom (m : Nat) (x : (E.obj (iterObj T.G (m + 1) (T.G.obj X))).Carrier) :
    (E.obj (iterObj T.G m (T.G.obj X))).Carrier :=
  altSign m ((E.map (extraDegen T m X)).toFun x)

private theorem contraction (m : Nat) (x : (E.obj (iterObj T.G (m + 1) (T.G.obj X))).Carrier) :
    (E.obj (iterObj T.G (m + 1) (T.G.obj X))).add
      (hom T X E (m + 1) (diff T (T.G.obj X) E (m + 1) x))
      (diff T (T.G.obj X) E m (hom T X E m x)) = x := by
  let D := E.obj (iterObj T.G (m + 1) (T.G.obj X))
  let y := diff T (T.G.obj X) E m (hom T X E m x)
  have h : hom T X E (m + 1) (diff T (T.G.obj X) E (m + 1) x) = D.add (D.neg y) x := by
    unfold y hom diff
    rw [map_sum, sign_sum, sum_step, neg_sum]
    congr 1
    · apply sum_congr
      intro i
      rw [map_sign, ← E.map_comp, extra_face T X m i, E.map_comp,
        sign_next, sign_comm, map_sign]
      rfl
    · rw [map_sign, ← E.map_comp, extra_last, E.map_id]
      exact sign_self (m + 1) x
  rw [h, D.add_comm (D.neg y), D.add_assoc]
  change D.add x (D.add (D.neg y) y) = x
  rw [D.add_left_neg, D.add_zero]

private theorem factor (x : (E.obj (iterObj T.G 1 (T.G.obj X))).Carrier)
    (hx : cochainDiff T E (T.G.obj X) 0 x = (E.obj (iterObj T.G 2 (T.G.obj X))).zero) :
    x = (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x) := by
  change diff T (T.G.obj X) E 1 x = _ at hx
  have h := contraction T X E 0 x
  rw [hx] at h
  let D := E.obj (iterObj T.G 1 (T.G.obj X))
  have hz : hom T X E 1 (E.obj (iterObj T.G 2 (T.G.obj X))).zero = D.zero :=
    (congrArg D.neg (E.map (extraDegen T 1 X)).map_zero).trans
      (inverse D.zero D.zero (D.zero_add _))
  rw [hz, D.zero_add] at h
  exact h.symm.trans (D.zero_add _)

private theorem uncast {U V : Type} (e : U = V) (x : U) : cast e.symm (cast e x) = x := by
  cases e
  rfl

private def beck {Z : C.Obj} (M : BeckMod C Z) : ContraAbFunctor (SliceCat C Z) where
  obj := M.homGrp
  map {U V} f :=
    { toFun := fun u => cast (M.homCarrier_eq U).symm
        ((SliceCat C Z).comp (cast (M.homCarrier_eq V) u) f)
      map_zero := M.precomp_zero f
      map_add := M.precomp_add f
      map_neg := M.precomp_neg f }
  map_id U x := by
    exact (congrArg (cast (M.homCarrier_eq U).symm)
      ((SliceCat C Z).comp_id (cast (M.homCarrier_eq U) x))).trans (uncast _ _)
  map_comp {U V W} g f z := by
    have hc := uncast (M.homCarrier_eq V).symm
      ((SliceCat C Z).comp (cast (M.homCarrier_eq W) z) g)
    exact congrArg (cast (M.homCarrier_eq U).symm)
      (((SliceCat C Z).assoc (cast (M.homCarrier_eq W) z) g f).symm.trans
        (congrArg (fun t => (SliceCat C Z).comp t f) hc.symm))

private theorem no_group (I : InternalAbGrp VeeCat) : False := by
  obtain ⟨u, _⟩ := I.term_uniq (1 : Fin 3)
  obtain ⟨v, _⟩ := I.term_uniq (2 : Fin 3)
  have h : (1 : Fin 3) = I.term := u.down.resolve_right (by decide)
  have k : (2 : Fin 3) = I.term := v.down.resolve_right (by decide)
  exact (by decide : (1 : Fin 3) ≠ 2) (h.trans k.symm)

end Resolution

open Resolution

theorem OMA.solution : type_of% @OMA.S_mo_43259.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C T X
    exact ⟨face_face T X, degen_degen T X, face_degen T X, face_left T X,
      fun m i j => face_right T X m j i⟩
  · intro C T E
    exact ⟨fun X => square T X E, fun f => natural T E f⟩
  · intro C T E X
    exact ⟨fun n x => contraction T X E (n + 1) x, factor T X E⟩
  · intro C A M
    exact ⟨beck M, fun _ => rfl⟩
  · refine ⟨no_group, ?_, ?_, ?_⟩
    · change (0 : Fin 3) ≠ 1
      decide
    · decide
    · rfl
