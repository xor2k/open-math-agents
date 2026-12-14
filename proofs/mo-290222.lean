import OMAStatements.S_mo_290222
import Mathlib

open OMA.S_mo_290222
namespace CosetProof
variable {L M N : ℕ}

abbrev Mat (M N : ℕ) := Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ

lemma homogeneous {p q : Bool} {X Y : Mat M N} (h : isHomog p X) (k : isHomog q Y) :
    isHomog (xor p q) (X * Y) := by
  cases p <;> cases q <;> simp [isHomog] at h k ⊢ <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, h.1, h.2, k.1, k.2]

lemma swapSum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) (g : β → α → ℚ) :
    (∑ i, ∑ j, f i j * g j i) = ∑ j, ∑ i, g j i * f i j := by
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

lemma cyclic {p q : Bool} {X Y : Mat M N} (h : isHomog p X) (k : isHomog q Y) :
    superTrace (X * Y) = (if p && q then (-1 : ℚ) else 1) * superTrace (Y * X) := by
  have a := swapSum (fun i j => X (.inl i) (.inl j)) (fun j i => Y (.inl j) (.inl i))
  have b := swapSum (fun i j => X (.inr i) (.inr j)) (fun j i => Y (.inr j) (.inr i))
  have c := swapSum (fun i j => X (.inl i) (.inr j)) (fun j i => Y (.inr j) (.inl i))
  have d := swapSum (fun i j => X (.inr i) (.inl j)) (fun j i => Y (.inl j) (.inr i))
  cases p <;> cases q <;> simp [isHomog] at h k <;>
    simp [superTrace, Matrix.mul_apply, Fintype.sum_sum_type, h.1, h.2, k.1, k.2, a,b,c,d]

lemma trSub (X Y : Mat M N) (r : ℚ) :
    superTrace (X - r • Y) = superTrace X - r * superTrace Y := by
  simp [superTrace, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
  ring

abbrev pos (h : L ≤ M) (i : Fin L) : Fin M ⊕ Fin N := .inl (Fin.castLE h i)

lemma inj (h : L ≤ M) : Function.Injective (pos (N := N) h) := by
  intro i j e
  exact Fin.ext (congrArg (@Fin.val M) (Sum.inl.inj e))

variable (h : L ≤ M)
include h

lemma inside (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin L) :
    embedGL (N := N) A (pos h i) (pos h j) = A i j := by
  simp [embedGL, i.isLt, j.isLt]

lemma outside (A : Matrix (Fin L) (Fin L) ℚ) (x y : Fin M ⊕ Fin N)
    (hx : x ∉ Set.range (pos h)) :
    embedGL A x y = 0 ∧ embedGL A y x = 0 := by
  cases x with
  | inr => cases y <;> exact ⟨rfl,rfl⟩
  | inl i =>
    have hi : ¬ i.val < L := fun e => hx ⟨⟨_,e⟩,rfl⟩
    cases y <;> simp [embedGL, hi]

lemma restrictSum (f : (Fin M ⊕ Fin N) → ℚ)
    (hf : ∀ x, x ∉ Set.range (pos h) → f x = 0) :
    ∑ x, f x = ∑ i, f (pos h i) := by
  symm
  exact Fintype.sum_of_injective _ (inj h) _ _ hf (fun _ => rfl)

lemma product (A B : Matrix (Fin L) (Fin L) ℚ) :
    embedGL (M := M) (N := N) (A * B) = embedGL A * embedGL B := by
  ext x y
  rw [Matrix.mul_apply, restrictSum h _ (fun t ht => by rw [(outside h A t x ht).2, zero_mul])]
  by_cases hx : x ∈ Set.range (pos h)
  · obtain ⟨i,rfl⟩ := hx
    by_cases hy : y ∈ Set.range (pos h)
    · obtain ⟨j,rfl⟩ := hy
      simp only [inside h, Matrix.mul_apply]
    · simp only [(outside h (A * B) y _ hy).2, (outside h B y _ hy).2, mul_zero, Finset.sum_const_zero]
  · simp only [(outside h (A * B) x _ hx).1, (outside h A x _ hx).1, zero_mul, Finset.sum_const_zero]

lemma unitEntry (i j : Fin L) :
    embedGL (M := M) (N := N) (Matrix.single i j (1 : ℚ)) =
      Matrix.single (pos h i) (pos h j) 1 := by
  ext x y
  by_cases hx : x ∈ Set.range (pos h)
  · obtain ⟨a,rfl⟩ := hx
    by_cases hy : y ∈ Set.range (pos h)
    · obtain ⟨b,rfl⟩ := hy
      simp only [inside h, Matrix.single_apply, (inj h).eq_iff]
    · rw [(outside h _ y _ hy).2, Matrix.single_apply_of_col_ne _ _ (fun e => hy ⟨j,e⟩)]
  · rw [(outside h _ x _ hx).1, Matrix.single_apply_of_row_ne (fun e => hx ⟨i,e⟩)]

lemma comm (X : Mat M N) :
    (∀ A : Matrix (Fin L) (Fin L) ℚ, embedGL A * X = X * embedGL A) ↔
    ∃ c : ℚ, ∀ i x, X (pos h i) x = (c • (1 : Mat M N)) (pos h i) x ∧
      X x (pos h i) = (c • (1 : Mat M N)) x (pos h i) := by
  constructor
  · intro H
    by_cases hl : L = 0
    · subst L
      exact ⟨0,fun i => Fin.elim0 i⟩
    let a : Fin L := ⟨0, Nat.pos_of_ne_zero hl⟩
    have E (i j : Fin L) (x y : Fin M ⊕ Fin N) :=
      congrArg (fun T : Mat M N => T x y) (H (Matrix.single i j 1))
    simp only [unitEntry h, Matrix.mul_apply, Matrix.single_apply, ite_and,
      ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at E
    refine ⟨X (pos h a) (pos h a), fun i x => ⟨?_,?_⟩⟩
    · simpa [Matrix.one_apply, eq_comm] using E a i (pos h a) x
    · simpa [Matrix.one_apply, eq_comm] using (E i a x (pos h a)).symm
  · rintro ⟨c,H⟩ A
    have e : embedGL A * (c • (1 : Mat M N)) = (c • (1 : Mat M N)) * embedGL A := by
      simp
    ext x y
    have t := congrArg (fun T : Mat M N => T x y) e
    simp only [Matrix.mul_apply] at t ⊢
    refine Eq.trans (Finset.sum_congr rfl ?_) (t.trans (Finset.sum_congr rfl ?_))
    · intro z _
      by_cases hz : z ∈ Set.range (pos h)
      · obtain ⟨i,rfl⟩ := hz
        rw [(H i y).1]
      · simp [(outside h A z x hz).2]
    · intro z _
      by_cases hz : z ∈ Set.range (pos h)
      · obtain ⟨i,rfl⟩ := hz
        rw [(H i x).2]
      · simp [(outside h A z y hz).1]

end CosetProof

open CosetProof
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_290222.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ ι G H g k J gg hh gh gj C
    have ch (m n : ℤ) : (C m).comp (H n) = (H n).comp (C m) := by
      simp only [C, LinearMap.sub_comp, LinearMap.comp_sub]
      rw [sub_eq_iff_eq_add.mp (gh m n)]
      abel
    have cj (a : ι) (m n : ℤ) : (C m).comp (J a n) = (J a n).comp (C m) := by
      simp only [C, LinearMap.sub_comp, LinearMap.comp_sub]
      rw [sub_eq_iff_eq_add.mp (gj a m n)]
      abel
    refine ⟨ch,cj,?_,?_,?_⟩
    · intro m n
      have e : (C m).comp (C n) - (C n).comp (C m) =
          ((G m).comp (G n) - (G n).comp (G m)) -
          ((H m).comp (H n) - (H n).comp (H m)) := by
        conv_lhs =>
          lhs
          arg 2
          change G n - H n
        rw [LinearMap.comp_sub, ch, show C n = G n - H n from rfl, LinearMap.sub_comp]
        simp only [C, LinearMap.sub_comp, LinearMap.comp_sub]
        have t := gh n m
        rw [sub_eq_iff_eq_add.mp t]
        abel
      rw [e, gg, hh]
      simp only [C, smul_sub, sub_div, sub_mul]
      split <;> simp only [sub_smul, zero_smul] <;> abel
    · intro b v j l z m
      refine ⟨fun a n hn => ?_, fun n hn => ?_, ?_⟩
      · rw [← LinearMap.comp_apply, ← cj, LinearMap.comp_apply, j a n hn, map_zero]
      · rw [← LinearMap.comp_apply, ← ch, LinearMap.comp_apply, l n hn, map_zero]
      · rw [← LinearMap.comp_apply, ← ch, LinearMap.comp_apply, z, map_smul]
    · intro a b d v l z w
      constructor
      · simp only [C, LinearMap.sub_apply, z, w, add_smul, sub_smul]
        abel
      · exact forall_congr' fun n => forall_congr' fun hn => by
          simp [C, l n hn]
  · intro M N p q r X Y Z
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases p <;> cases q <;> simp [superBracket] <;> abel
    · cases p <;> cases q <;> cases r <;> simp [superBracket] <;> noncomm_ring
    · intro h k
      rw [superBracket, trSub, cyclic h k, sub_self]
    · intro h k l
      rw [superBracket, superBracket, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        trSub, trSub, mul_assoc, mul_assoc, cyclic k (homogeneous h l), mul_assoc]
      cases p <;> cases q <;> cases r <;> simp
  · intro L M N h
    refine ⟨?_,?_,?_⟩
    · intro A B e
      ext i j
      simpa only [inside h] using congrArg (fun T : Mat M N => T (pos h i) (pos h j)) e
    · intro A B
      refine ⟨product h A B, by simp [isHomog, embedGL], ?_⟩
      rw [← product h]
      have t := restrictSum h (fun x : Fin M ⊕ Fin N => embedGL (A * B) x x)
        (fun x hx => (outside h _ x x hx).1)
      simp only [inside h, Fintype.sum_sum_type] at t
      simpa [superTrace, embedGL, Matrix.trace] using t
    · intro X
      rw [comm h]
      constructor
      · rintro ⟨c,H⟩
        refine ⟨⟨c,fun i j => ?_⟩,fun i j hj => ?_,fun i j => ?_⟩
        · simpa [Matrix.one_apply, (inj h).eq_iff, mul_ite] using (H i (pos h j)).1
        · have e : Fin.castLE h i ≠ j := by
            intro eq
            subst j
            exact Nat.not_le_of_lt i.isLt hj
          simpa [pos, Matrix.one_apply, e, Ne.symm e] using H i (.inl j)
        · simpa [pos, Matrix.one_apply] using H i (.inr j)
      · rintro ⟨⟨c,H⟩,K,T⟩
        refine ⟨c,fun i x => ?_⟩
        cases x with
        | inr j => simpa [pos, Matrix.one_apply] using T i j
        | inl j =>
          by_cases hj : j.val < L
          · let a : Fin L := ⟨_,hj⟩
            change X (pos h i) (pos h a) = _ ∧ X (pos h a) (pos h i) = _
            have eq : j = Fin.castLE h a := rfl
            rw [eq]
            simp [pos, H, Matrix.one_apply, mul_ite, (Fin.castLE_injective h).eq_iff]
          · have e : Fin.castLE h i ≠ j := fun eq => hj (eq ▸ i.isLt)
            simpa [pos, Matrix.one_apply, e, Ne.symm e] using K i j (le_of_not_gt hj)
  · intro M N X
    rw [comm (le_refl M)]
    constructor
    · rintro ⟨c,H⟩
      refine ⟨c, Matrix.of fun i j => X (.inr i) (.inr j), ?_⟩
      ext (i | i) (j | j)
      · simpa [pos, Matrix.one_apply] using (H i (.inl j)).1
      · simpa [pos, Matrix.one_apply] using (H i (.inr j)).1
      · simpa [pos, Matrix.one_apply] using (H j (.inr i)).2
      · rfl
    · rintro ⟨c,D,rfl⟩
      refine ⟨c,fun i x => ?_⟩
      cases x <;> simp [pos, Matrix.one_apply]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro M N h
      have e (i : Fin M) : i.val = 0 ↔ i = ⟨0,h⟩ := by rw [Fin.ext_iff]
      simp [casimirGLMN, e, ite_mul]
      ring
    · intro M N h
      have e (i : Fin N) : i.val = N - 1 ↔ i = ⟨N-1,by omega⟩ := by rw [Fin.ext_iff]
      simp [casimirGLMN, e, ite_mul, Nat.cast_sub h]
      ring
    · intro M N h k
      have e (i : Fin M) : i.val = 0 ↔ i = ⟨0,h⟩ := by rw [Fin.ext_iff]
      have f (i : Fin N) : i.val = N - 1 ↔ i = ⟨N-1,by omega⟩ := by rw [Fin.ext_iff]
      simp [casimirGLMN, u1Charge, e, f, ite_mul, Nat.cast_sub k]
      ring
    · intro M N k l v h h' h''
      unfold confDimUMN
      field_simp
      ring
    · intro k q h t
      simp [confDimUMN, casimirGLMN, u1Charge, centralChargeUMN]
      field_simp
    · intro M N k l v n
      simp [centralChargeUMN, cosetConfDim, confDimUMN, casimirGLMN, u1Charge]
