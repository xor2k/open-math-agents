import OMAStatements.S_mo_431330

open FreeGroup OMA.S_mo_431330

namespace BoundedFreeBases

private def positiveLetters {n : ℕ} (l : List (Fin n)) : List (Fin (n + 1) × Bool) :=
  l.map fun i => (i.castSucc, true)

private def transvectionHom {n : ℕ} (g : FreeGroup (Fin (n + 1))) :
    FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) :=
  lift (Fin.lastCases (of (Fin.last n) * g) fun i => of i.castSucc)

@[simp] private theorem transvectionHom_last {n : ℕ} (g : FreeGroup (Fin (n + 1))) :
    transvectionHom g (of (Fin.last n)) = of (Fin.last n) * g := by
  simp [transvectionHom]

@[simp] private theorem transvectionHom_castSucc {n : ℕ} (g : FreeGroup (Fin (n + 1)))
    (i : Fin n) : transvectionHom g (of i.castSucc) = of i.castSucc := by
  simp [transvectionHom]

@[simp] private theorem transvectionHom_word {n : ℕ} (g : FreeGroup (Fin (n + 1)))
    (l : List (Fin n)) : transvectionHom g (mk (positiveLetters l)) = mk (positiveLetters l) := by
  induction l with
  | nil => exact _root_.map_one _
  | cons i l ih =>
    change transvectionHom g (of i.castSucc * mk (positiveLetters l)) =
      of i.castSucc * mk (positiveLetters l)
    rw [_root_.map_mul, transvectionHom_castSucc, ih]

private def transvection {n : ℕ} (l : List (Fin n)) :
    FreeGroup (Fin (n + 1)) ≃* FreeGroup (Fin (n + 1)) := by
  refine (transvectionHom (mk (positiveLetters l))).toMulEquiv
    (transvectionHom (mk (positiveLetters l))⁻¹) ?_ ?_ <;>
    apply FreeGroup.ext_hom <;>
    intro i <;>
    cases i using Fin.lastCases <;>
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, transvectionHom_last,
      transvectionHom_castSucc, _root_.map_mul, _root_.map_inv, transvectionHom_word,
      mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one]

@[simp] private theorem transvection_last {n : ℕ} (l : List (Fin n)) :
    transvection l (of (Fin.last n)) = of (Fin.last n) * mk (positiveLetters l) :=
  transvectionHom_last _

@[simp] private theorem transvection_castSucc {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    transvection l (of i.castSucc) = of i.castSucc :=
  transvectionHom_castSucc _ _

private theorem toWord_transvection_last {n : ℕ} (l : List (Fin n)) :
    (transvection l (of (Fin.last n))).toWord = (Fin.last n, true) :: positiveLetters l := by
  rw [transvection_last, of, mul_mk, toWord_mk, List.singleton_append,
    ← isReduced_iff_reduce_eq]
  have h : (Fin.last n, true) :: positiveLetters l =
      (Fin.last n :: l.map Fin.castSucc).map (fun i => (i, true)) := by
    simp [positiveLetters, List.map_map, Function.comp_def]
  rw [h, FreeGroup.IsReduced, List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons]
  intros
  rfl

private def basisOfWord {n r : ℕ} (w : Fin r → Fin n) : BasisSets n (r + 1) :=
  ⟨Set.range (fun i => transvection (List.ofFn w) (of i)),
    ⟨⟨transvection (List.ofFn w), rfl⟩, by
      rintro _ ⟨i, rfl⟩
      cases i using Fin.lastCases
      · simp only [FreeGroup.norm, toWord_transvection_last, positiveLetters, List.length_cons,
          List.length_map, List.length_ofFn, le_refl]
      · simp⟩⟩

private theorem basisOfWord_injective (n r : ℕ) :
    Function.Injective (basisOfWord (n := n) (r := r)) := by
  intro w v h
  have hm : transvection (List.ofFn w) (of (Fin.last n)) ∈ (basisOfWord v).1 :=
    h ▸ (show _ ∈ (basisOfWord w).1 from ⟨Fin.last n, rfl⟩)
  rcases hm with ⟨i, hi⟩
  have he := congrArg FreeGroup.toWord hi
  cases i using Fin.lastCases with
  | last =>
    rw [toWord_transvection_last, toWord_transvection_last, List.cons.injEq] at he
    apply List.ofFn_injective
    apply ((List.map_injective_iff (f := fun i : Fin n => (i.castSucc, true))).mpr ?_) he.2.symm
    intro a b hab
    exact Fin.castSucc_inj.mp (congrArg Prod.fst hab)
  | cast i =>
    have hhead := congrArg List.head? he
    simp only [transvection_castSucc, toWord_of, toWord_transvection_last, List.head?_cons,
      Option.some.injEq, Prod.mk.injEq, and_true] at hhead
    exact (Fin.castSucc_ne_last i hhead).elim

/-- Record the reduced length and pad the remaining positions with a fixed letter. -/
private def wordCode (n k : ℕ) (g : {g : FreeGroup (Fin (n + 1)) // norm g ≤ k}) :
    Fin (k + 1) × (Fin k → Fin (n + 1) × Bool) :=
  (⟨g.1.toWord.length, Nat.lt_succ_of_le g.2⟩,
    fun j => (g.1.toWord[j.val]?).getD (0, false))

private theorem wordCode_injective (n k : ℕ) : Function.Injective (wordCode n k) := by
  intro g h eq
  apply Subtype.ext
  apply toWord_injective
  have hlen : g.1.toWord.length = h.1.toWord.length := congrArg (fun c => c.1.val) eq
  apply List.ext_getElem hlen
  intro i hi hj
  let j : Fin k := ⟨i, lt_of_lt_of_le hi g.2⟩
  have he := congrArg (fun c => c.2 j) eq
  simpa only [wordCode, j, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] using he

private noncomputable def basisCode (n k : ℕ) :
    BasisSets n k ↪ (Fin (n + 1) → Fin (k + 1) × (Fin k → Fin (n + 1) × Bool)) := by
  choose e he using fun B : BasisSets n k => B.2.1
  let word (B : BasisSets n k) (i : Fin (n + 1)) :
      {g : FreeGroup (Fin (n + 1)) // norm g ≤ k} :=
    ⟨e B (of i), B.2.2 _ (by rw [he B]; exact ⟨i, rfl⟩)⟩
  refine ⟨fun B i => wordCode n k (word B i), ?_⟩
  intro B C h
  have hw (i : Fin (n + 1)) : word B i = word C i :=
    wordCode_injective n k (congrFun h i)
  apply Subtype.ext
  rw [he B, he C]
  exact congrArg Set.range (funext fun i => congrArg Subtype.val (hw i))

end BoundedFreeBases

open BoundedFreeBases in
theorem OMA.solution : type_of% @OMA.S_mo_431330.main := by
  intro n r
  let code := basisCode n (r + 1)
  have : Finite (BasisSets n (r + 1)) := Finite.of_injective code code.injective
  constructor
  · simpa only [Nat.card_fun, Nat.card_fin] using
      Nat.card_le_card_of_injective basisOfWord (basisOfWord_injective n r)
  · have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    simpa only [Nat.card_fun, Nat.card_prod, Nat.card_fin, hBool] using
      Nat.card_le_card_of_injective code code.injective
