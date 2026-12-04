import OMAStatements.S_mo_86861
open OMA.S_mo_86861

theorem mo86861_val_rename {V U : Type} (f : V → U) (p : RPoly V) (x : U → ℚ) :
    val (MvPolynomial.rename f p) x = val p (x ∘ f) := by
  simp [val, MvPolynomial.eval₂Hom_rename]

theorem mo86861_square_sum (a b : ℚ) :
    a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · by_contra ha
      have hp : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg b]
    · by_contra hb
      have hp : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg a]
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem mo86861_combine {V A B : Type} (p : RPoly (V ⊕ A))
    (q : RPoly (V ⊕ B)) (x : V → ℚ) (w : A ⊕ B → ℚ) :
    val (MvPolynomial.rename (Sum.map id (Sum.inl : A → A ⊕ B)) p)
      (Sum.elim x w) = val p (Sum.elim x (w ∘ Sum.inl)) ∧
    val (MvPolynomial.rename (Sum.map id (Sum.inr : B → A ⊕ B)) q)
      (Sum.elim x w) = val q (Sum.elim x (w ∘ Sum.inr)) := by
  constructor
  · rw [mo86861_val_rename]
    congr 1
    funext y
    cases y <;> rfl
  · rw [mo86861_val_rename]
    congr 1
    funext y
    cases y <;> rfl

theorem mo86861_encode {V : Type} (c : Cond V) :
    ∃ (W : Type) (_ : Fintype W) (p : RPoly (V ⊕ W)),
      ∀ x, holds c x ↔ ∃ w, val p (Sum.elim x w) = 0 := by
  classical
  induction c with
  | zero p =>
    refine ⟨Unit, inferInstance, MvPolynomial.rename Sum.inl p, ?_⟩
    intro x
    change val p x = 0 ↔ _
    have he (w : Unit → ℚ) :
        val (MvPolynomial.rename Sum.inl p) (Sum.elim x w) = val p x := by
      exact mo86861_val_rename Sum.inl p (Sum.elim x w)
    constructor
    · intro h
      exact ⟨fun _ => 0, (he _).trans h⟩
    · rintro ⟨w, hw⟩
      exact (he w).symm.trans hw
  | nonzero p =>
    let P : RPoly (V ⊕ Unit) :=
      MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr ()) - 1
    refine ⟨Unit, inferInstance, P, ?_⟩
    intro x
    change val p x ≠ 0 ↔ _
    have he (w : Unit → ℚ) :
        val P (Sum.elim x w) = val p x * w () - 1 := by
      have h := mo86861_val_rename (Sum.inl : V → V ⊕ Unit) p (Sum.elim x w)
      change val (MvPolynomial.rename Sum.inl p) (Sum.elim x w) = val p x at h
      simp [P, val] <;> exact Or.inl (by simpa [val] using h)
    constructor
    · intro h
      refine ⟨fun _ => (val p x)⁻¹, ?_⟩
      rw [he, mul_inv_cancel₀ h, sub_self]
    · rintro ⟨w, hw⟩ hz
      rw [he, hz, zero_mul] at hw
      norm_num at hw
  | conj a b iha ihb =>
    obtain ⟨A, hA, p, hp⟩ := iha
    obtain ⟨B, hB, q, hq⟩ := ihb
    let P : RPoly (V ⊕ (A ⊕ B)) := MvPolynomial.rename (Sum.map id Sum.inl) p
    let Q : RPoly (V ⊕ (A ⊕ B)) := MvPolynomial.rename (Sum.map id Sum.inr) q
    refine ⟨A ⊕ B, inferInstance, P ^ 2 + Q ^ 2, ?_⟩
    intro x
    change holds a x ∧ holds b x ↔ _
    rw [hp x, hq x]
    have he (w : A ⊕ B → ℚ) :
        val (P ^ 2 + Q ^ 2) (Sum.elim x w) = 0 ↔
          val p (Sum.elim x (w ∘ Sum.inl)) = 0 ∧
          val q (Sum.elim x (w ∘ Sum.inr)) = 0 := by
      obtain ⟨hl, hr⟩ := mo86861_combine p q x w
      change val P (Sum.elim x w) = _ at hl
      change val Q (Sum.elim x w) = _ at hr
      have hm : val (P ^ 2 + Q ^ 2) (Sum.elim x w) =
          val P (Sum.elim x w) ^ 2 + val Q (Sum.elim x w) ^ 2 := by
        simp only [val, map_add, map_pow]
      rw [hm, hl, hr, mo86861_square_sum]
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      exact ⟨Sum.elim u v, (he _).mpr ⟨hu, hv⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨hl, hr⟩ := (he w).mp hw
      exact ⟨⟨w ∘ Sum.inl, hl⟩, ⟨w ∘ Sum.inr, hr⟩⟩
  | disj a b iha ihb =>
    obtain ⟨A, hA, p, hp⟩ := iha
    obtain ⟨B, hB, q, hq⟩ := ihb
    let P : RPoly (V ⊕ (A ⊕ B)) := MvPolynomial.rename (Sum.map id Sum.inl) p
    let Q : RPoly (V ⊕ (A ⊕ B)) := MvPolynomial.rename (Sum.map id Sum.inr) q
    refine ⟨A ⊕ B, inferInstance, P * Q, ?_⟩
    intro x
    change holds a x ∨ holds b x ↔ _
    rw [hp x, hq x]
    have he (w : A ⊕ B → ℚ) :
        val (P * Q) (Sum.elim x w) = 0 ↔
          val p (Sum.elim x (w ∘ Sum.inl)) = 0 ∨
          val q (Sum.elim x (w ∘ Sum.inr)) = 0 := by
      obtain ⟨hl, hr⟩ := mo86861_combine p q x w
      change val P (Sum.elim x w) = _ at hl
      change val Q (Sum.elim x w) = _ at hr
      have hm : val (P * Q) (Sum.elim x w) =
          val P (Sum.elim x w) * val Q (Sum.elim x w) := by
        simp only [val, map_mul]
      rw [hm, hl, hr, mul_eq_zero]
    constructor
    · rintro (⟨u, hu⟩ | ⟨v, hv⟩)
      · exact ⟨Sum.elim u (fun _ => 0), (he _).mpr (Or.inl hu)⟩
      · exact ⟨Sum.elim (fun _ => 0) v, (he _).mpr (Or.inr hv)⟩
    · rintro ⟨w, hw⟩
      rcases (he w).mp hw with hl | hr
      · exact Or.inl ⟨w ∘ Sum.inl, hl⟩
      · exact Or.inr ⟨w ∘ Sum.inr, hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_86861.main := by
  classical
  constructor
  · intro n c hc
    obtain ⟨W, hW, p, hp⟩ := mo86861_encode c
    refine ⟨W, hW, p, ?_⟩
    intro t
    rw [hc t, not_not]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (hp _).mp hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (hp _).mpr hu⟩
  · intro n m c hc
    obtain ⟨W, hW, p, hp⟩ := mo86861_encode c
    refine ⟨W, hW, p, ?_⟩
    intro t
    rw [hc t]
    constructor
    · intro h u
      obtain ⟨v, hv⟩ := h u
      exact ⟨v, (hp _).mp hv⟩
    · intro h u
      obtain ⟨v, hv⟩ := h u
      exact ⟨v, (hp _).mpr hv⟩
