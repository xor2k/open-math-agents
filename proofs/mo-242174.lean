import OMAStatements.S_mo_242174

namespace OMA.Sol_mo_242174

open CategoryTheory OMA.S_mo_242174

private def msk {X Y : Obj} (f : X ⟶ Y) (i : ℕ) : Bool :=
  SignHom.mask (f : SignHom X Y) i

private lemma hom_ext {X Y : Obj} {f g : X ⟶ Y} (h : ∀ i, msk f i = msk g i) : f = g :=
  SignHom.ext_mask (funext h)

private lemma id_mask (X : Obj) (i : ℕ) : msk (𝟙 X) i = false := rfl

private lemma comp_mask {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    msk (f ≫ g) i = Bool.xor (msk f i) (msk g i) := rfl

private lemma tensorHom_mask {X Y X' Y' : Obj} (f : X ⟶ X') (g : Y ⟶ Y') (i : ℕ) :
    msk (MonoidalCategoryStruct.tensorHom f g) i =
      if i < X.length then msk f i else msk g (i - X.length) := rfl

private lemma assoc_hom_mask (X Y Z : Obj) (i : ℕ) :
    msk (MonoidalCategoryStruct.associator X Y Z).hom i =
      decide (i < X.length ∨ X.length + Y.length ≤ i ∧ i < X.length + Y.length + Z.length) :=
  rfl

private lemma leftUnitor_hom_mask (X : Obj) (i : ℕ) :
    msk (MonoidalCategoryStruct.leftUnitor X).hom i = decide (i < X.length) := rfl

private lemma rightUnitor_hom_mask (X : Obj) (i : ℕ) :
    msk (MonoidalCategoryStruct.rightUnitor X).hom i = decide (i < X.length) := rfl

private lemma tensor_assoc_obj (X Y Z : Obj) :
    tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z) := by
  simp only [tensorObj, Nat.add_assoc]

private lemma tensor_assoc_mask {X Y Z X' Y' Z' : Obj}
    (f : SignHom X X') (g : SignHom Y Y') (h : SignHom Z Z') :
    (tensorHom (tensorHom f g) h).mask = (tensorHom f (tensorHom g h)).mask := by
  funext i
  change (if i < X.length + Y.length then
      (if i < X.length then f.mask i else g.mask (i - X.length))
      else h.mask (i - (X.length + Y.length))) =
    (if i < X.length then f.mask i else
      (if i - X.length < Y.length then g.mask (i - X.length) else h.mask (i - X.length - Y.length)))
  split_ifs <;> simp_all [Nat.sub_add_eq] <;> omega

private def edgeSigns : Fin 5 → Signs :=
  ![(true, false, true, false),
    (true, false, false, true),
    (false, true, false, true),
    (true, true, false, true),
    (true, false, true, true)]

private lemma blockMask_xor (A B C D : Obj) (s t : Signs) (i : ℕ) :
    blockMask A B C D (xorSigns s t) i =
      Bool.xor (blockMask A B C D s i) (blockMask A B C D t i) := by
  unfold blockMask xorSigns
  split_ifs <;> rfl

private lemma blockMask_false (A B C D : Obj) (i : ℕ) :
    blockMask A B C D (false, false, false, false) i = false := by
  unfold blockMask
  split_ifs <;> rfl

private lemma edgeMask_eq_blockMask (A B C D : Obj) (e : Fin 5) (i : ℕ) :
    edgeMask A B C D e i = blockMask A B C D (edgeSigns e) i := by
  fin_cases e
  · change (tensorHom (assocIso A B C).hom (identity D)).mask i =
      blockMask A B C D (true, false, true, false) i
    change (if i < A.length + B.length + C.length then
      assocMask A.length B.length C.length i else false) = _
    unfold assocMask blockMask
    (split_ifs <;> simp_all); omega
  · change (assocIso A (tensorObj B C) D).hom.mask i =
      blockMask A B C D (true, false, false, true) i
    change assocMask A.length (B.length + C.length) D.length i = _
    unfold assocMask blockMask
    split_ifs <;> simp_all <;> omega
  · change (tensorHom (identity A) (assocIso B C D).hom).mask i =
      blockMask A B C D (false, true, false, true) i
    change (if i < A.length then false else assocMask B.length C.length D.length (i - A.length)) = _
    unfold assocMask blockMask
    split_ifs <;> simp_all <;> omega
  · change (assocIso (tensorObj A B) C D).hom.mask i =
      blockMask A B C D (true, true, false, true) i
    change assocMask (A.length + B.length) C.length D.length i = _
    unfold assocMask blockMask
    (split_ifs <;> simp_all); omega
  · change (assocIso A B (tensorObj C D)).hom.mask i =
      blockMask A B C D (true, false, true, true) i
    change assocMask A.length B.length (C.length + D.length) i = _
    unfold assocMask blockMask
    split_ifs <;> simp_all <;> omega

private lemma pentagon_holds (A B C D : Obj) : MonoidalCategory.Pentagon A B C D := by
  unfold MonoidalCategory.Pentagon
  apply hom_ext
  intro i
  change Bool.xor (edgeMask A B C D 0 i)
      (Bool.xor (edgeMask A B C D 1 i) (edgeMask A B C D 2 i)) =
    Bool.xor (edgeMask A B C D 3 i) (edgeMask A B C D 4 i)
  simp only [edgeMask_eq_blockMask, ← blockMask_xor]
  rfl

private lemma exists_signMonoidal :
    ∃ M : MonoidalCategory Obj, M.toMonoidalCategoryStruct = signTensor := by
  refine ⟨MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ => hom_ext fun i => by
      rw [tensorHom_mask, id_mask, id_mask, id_mask]
      split_ifs <;> rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext fun i => by
      rw [comp_mask, tensorHom_mask, tensorHom_mask, tensorHom_mask, comp_mask, comp_mask]
      have hl : _ = _ := f₁.sameLength
      rw [← hl]
      split_ifs <;> rfl)
    (associator_naturality := fun f₁ f₂ f₃ => hom_ext fun i => by
      rw [comp_mask, comp_mask]
      have hassoc : msk (MonoidalCategoryStruct.tensorHom (MonoidalCategoryStruct.tensorHom f₁ f₂) f₃) i =
          msk (MonoidalCategoryStruct.tensorHom f₁ (MonoidalCategoryStruct.tensorHom f₂ f₃)) i :=
        congrFun (tensor_assoc_mask f₁ f₂ f₃) i
      rw [hassoc, assoc_hom_mask, assoc_hom_mask,
        f₁.sameLength, f₂.sameLength, f₃.sameLength, Bool.xor_comm])
    (leftUnitor_naturality := fun f => hom_ext fun i => by
      rw [comp_mask, comp_mask, tensorHom_mask, id_mask, leftUnitor_hom_mask, leftUnitor_hom_mask,
        f.sameLength]
      change Bool.xor (if i < 0 then false else msk f (i - 0)) (decide _) =
        Bool.xor (decide _) (msk f i)
      simp [Bool.xor_comm])
    (rightUnitor_naturality := fun {X Y} f => hom_ext fun i => by
      rw [comp_mask, comp_mask, tensorHom_mask, id_mask, rightUnitor_hom_mask, rightUnitor_hom_mask]
      rw [← f.sameLength]
      by_cases h : i < X.length
      · rw [if_pos h, Bool.xor_comm]
      · rw [if_neg h, show msk f i = false from f.outside i (Nat.not_lt.mp h), Bool.xor_comm])
    (pentagon := pentagon_holds)
    (triangle := fun X Y => hom_ext fun i => by
      rw [comp_mask, assoc_hom_mask, tensorHom_mask, id_mask, leftUnitor_hom_mask,
        tensorHom_mask, id_mask, rightUnitor_hom_mask]
      change Bool.xor (decide (i < X.length ∨ X.length + 0 ≤ i ∧ i < X.length + 0 + Y.length))
          (if i < X.length then false else decide (i - X.length < Y.length)) =
        if i < X.length then decide (i < X.length) else false
      by_cases h1 : i < X.length
      · rw [if_pos h1, if_pos h1, decide_eq_true (Or.inl h1), decide_eq_true h1]; rfl
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i < X.length + Y.length
        · rw [decide_eq_true (Or.inr ⟨by omega, by omega⟩), decide_eq_true (by omega)]; rfl
        · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl), rfl⟩

private lemma act_tensorHom (X Y : Obj) (f : SignHom X X) (g : SignHom Y Y)
    (x : Tuple X) (y : Tuple Y) :
    act (X := tensorObj X Y) (tensorHom f g).mask (Fin.append x y) =
      Fin.append (act f.mask x) (act g.mask y) := by
  funext i
  unfold act
  change (if (if (i : ℕ) < X.length then f.mask i else g.mask (i - X.length)) then
      -(Fin.append x y i) else Fin.append x y i) =
    Fin.append (act f.mask x) (act g.mask y) i
  by_cases h : (i : ℕ) < X.length
  · rw [if_pos h]
    have hi : i = Fin.castAdd Y.length (Fin.castLT i h) := by ext; rfl
    rw [hi, Fin.append_left, Fin.append_left]
    rfl
  · rw [if_neg h]
    have hlt : (i : ℕ) < X.length + Y.length := i.isLt
    have hi : i = Fin.natAdd X.length ⟨(i : ℕ) - X.length, by omega⟩ := by
      ext; simp; omega
    rw [hi, Fin.append_right, Fin.append_right]
    simp [act]

private lemma permOfMask_xor (X : Obj) (m₁ m₂ : ℕ → Bool) :
    permOfMask X (fun i => Bool.xor (m₁ i) (m₂ i)) = permOfMask X m₁ * permOfMask X m₂ := by
  ext x i
  change act (fun j => Bool.xor (m₁ j) (m₂ j)) x i = act m₁ (act m₂ x) i
  unfold act
  cases hm1 : m₁ i <;> cases hm2 : m₂ i <;> simp [hm1, hm2]

private lemma signFamily_xor (A B C D : Obj) (s t : Signs) :
    signFamily (xorSigns s t) A B C D = signFamily s A B C D * signFamily t A B C D := by
  unfold signFamily
  rw [← permOfMask_xor]
  congr 1
  funext i
  exact blockMask_xor A B C D s t i

private def wordSigns : List (Fin 5) → Signs
  | [] => (false, false, false, false)
  | e :: es => xorSigns (edgeSigns e) (wordSigns es)

private lemma wordMask_eq_blockMask (A B C D : Obj) (w : List (Fin 5)) (i : ℕ) :
    wordMask A B C D w i = blockMask A B C D (wordSigns w) i := by
  induction w with
  | nil => exact (blockMask_false A B C D i).symm
  | cons e es ih =>
    simp only [wordMask, wordSigns, edgeMask_eq_blockMask, ih, ← blockMask_xor]

private def wordOfSigns (s : Signs) : List (Fin 5) :=
  (if s.1 then [1, 0, 4] else []) ++
  (if s.2.1 then [2, 0, 4] else []) ++
  (if s.2.2.1 then [0, 1, 0, 4] else []) ++
  (if s.2.2.2 then [0, 4] else [])

private lemma wordSigns_wordOfSigns (s : Signs) : wordSigns (wordOfSigns s) = s := by
  rcases s with ⟨b1, b2, b3, b4⟩
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private lemma generated_eq_range : generated = Set.range signFamily := by
  ext f
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨wordSigns w, ?_⟩
    funext A B C D
    unfold signFamily
    congr 1
    funext i
    exact (wordMask_eq_blockMask A B C D w i).symm
  · rintro ⟨s, rfl⟩
    refine ⟨wordOfSigns s, ?_⟩
    dsimp only
    funext A B C D
    unfold signFamily
    congr 1
    funext i
    rw [wordMask_eq_blockMask, wordSigns_wordOfSigns]

private lemma signFamily_injective_of_pos (A B C D : Obj)
    (ha : 0 < A.length) (hb : 0 < B.length) (hc : 0 < C.length) (hd : 0 < D.length) :
    Function.Injective (fun s => signFamily s A B C D) := by
  intro s t hst
  have hmask : ∀ i : Fin (Flat A B C D).length,
      blockMask A B C D s i = blockMask A B C D t i := by
    intro i
    have hi := congrFun (congrArg (fun p => p (fun _ => (1 : ℤ))) hst) i
    change act (blockMask A B C D s) (fun _ => 1) i =
      act (blockMask A B C D t) (fun _ => 1) i at hi
    unfold act at hi
    cases h1 : blockMask A B C D s i <;> cases h2 : blockMask A B C D t i <;>
      simp_all [Int.reduceNeg]
  have h1 := hmask ⟨0, by change 0 < A.length + B.length + C.length + D.length; omega⟩
  have h2 := hmask ⟨A.length, by change A.length < A.length + B.length + C.length + D.length; omega⟩
  have h3 := hmask ⟨A.length + B.length, by
    change A.length + B.length < A.length + B.length + C.length + D.length; omega⟩
  have h4 := hmask ⟨A.length + B.length + C.length, by
    change A.length + B.length + C.length < A.length + B.length + C.length + D.length; omega⟩
  simp only [blockMask] at h1 h2 h3 h4
  have hs1 : s.1 = t.1 := by simpa [ha] using h1
  have hs2 : s.2.1 = t.2.1 := by simpa [Nat.lt_irrefl A.length, hb] using h2
  have hs3 : s.2.2.1 = t.2.2.1 := by
    simpa [show ¬ (A.length + B.length < A.length) by omega, Nat.lt_irrefl _, hc] using h3
  have hs4 : s.2.2.2 = t.2.2.2 := by
    simpa [show ¬ (A.length + B.length + C.length < A.length) by omega,
      show ¬ (A.length + B.length + C.length < A.length + B.length) by omega,
      Nat.lt_irrefl _, hd] using h4
  rcases s with ⟨s1, s2, s3, s4⟩
  rcases t with ⟨t1, t2, t3, t4⟩
  dsimp at hs1 hs2 hs3 hs4
  subst hs1 hs2 hs3 hs4
  rfl

private lemma generated_ncard : generated.ncard = 16 := by
  rw [generated_eq_range]
  have hinj : Function.Injective signFamily := by
    intro s t hst
    exact signFamily_injective_of_pos ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩ Nat.one_pos Nat.one_pos Nat.one_pos Nat.one_pos
      (congrFun (congrFun (congrFun (congrFun hst ⟨1⟩) ⟨1⟩) ⟨1⟩) ⟨1⟩)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  decide

end OMA.Sol_mo_242174

theorem OMA.solution : type_of% @OMA.S_mo_242174.main :=
  ⟨OMA.Sol_mo_242174.exists_signMonoidal,
   OMA.Sol_mo_242174.tensor_assoc_obj,
   fun f g h => OMA.Sol_mo_242174.tensor_assoc_mask f g h,
   OMA.Sol_mo_242174.act_tensorHom,
   OMA.Sol_mo_242174.pentagon_holds,
   OMA.Sol_mo_242174.generated_eq_range,
   OMA.Sol_mo_242174.signFamily_xor,
   OMA.Sol_mo_242174.signFamily_injective_of_pos,
   OMA.Sol_mo_242174.generated_ncard⟩
