import OMAStatements.S_mo_428995
open OMA.S_mo_428995

lemma oma_428995_count {P G : Type} [Fintype P] [Fintype G] [AddCommGroup G]
    (i : P → G) : misses i = 1 - classFraction i := by
  classical
  let H := doubles G
  let π := QuotientAddGroup.mk' H
  have hker (g : G) : π g = 0 ↔ g ∈ H := by
    change g ∈ π.ker ↔ g ∈ H
    rw [QuotientAddGroup.ker_mk']
  have hdiff (a b : G) : π a = π b ↔ a - b ∈ H := by
    rw [← hker, map_sub, sub_eq_zero]
  have hdbl (g : G) : g ∈ H ↔ ∃ d : G, g = 2 • d := by
    change (∃ d : G, (2 • AddMonoidHom.id G) d = g) ↔ _
    simp [eq_comm]
  have hsurj : Function.Surjective π := by
    intro q
    exact Quotient.inductionOn' q (fun g => ⟨g, rfl⟩)
  choose r hr using hsurj
  let e : G ≃ (G ⧸ H) × H :=
    { toFun := fun g => (π g, ⟨g - r (π g), (hdiff _ _).mp (hr _).symm⟩)
      invFun := fun x => x.2.val + r x.1
      left_inv := by
        intro g
        exact sub_add_cancel _ _
      right_inv := by
        rintro ⟨q, s⟩
        have h : π (s.val + r q) = q := by
          rw [map_add, (hker _).mpr s.property, zero_add, hr]
        apply Prod.ext h
        apply Subtype.ext
        change s.val + r q - r (π (s.val + r q)) = s.val
        rw [h, add_sub_cancel_right] }
  let S : Finset (G ⧸ H) := Finset.univ.image (fun p => π (i p))
  let T : Finset (G ⧸ H) := Finset.univ \ S
  let M : Finset G := Finset.univ.filter (fun t : G => ¬ ∃ (p : P) (d : G), i p = 2 • d + t)
  have hclass (t : G) : π t ∈ S ↔ ∃ (p : P) (d : G), i p = 2 • d + t := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, hdiff, hdbl, sub_eq_iff_eq_add]
  have hm (g : G) : g ∈ M ↔ (e g).1 ∈ T := by
    change g ∈ M ↔ π g ∈ T
    simp [M, T, hclass]
  let em : (↥M) ≃ (↥T) × H :=
    { toFun := fun g => (⟨(e g.val).1, (hm _).mp g.property⟩, (e g.val).2)
      invFun := fun x => ⟨e.symm (x.1.val, x.2), (hm _).mpr (by
        rw [e.apply_symm_apply]
        exact x.1.property)⟩
      left_inv := by
        intro g
        apply Subtype.ext
        exact e.symm_apply_apply _
      right_inv := by
        intro x
        apply Prod.ext
        · apply Subtype.ext
          change (e (e.symm (x.1.val, x.2))).1 = x.1.val
          rw [e.apply_symm_apply]
        · change (e (e.symm (x.1.val, x.2))).2 = x.2
          rw [e.apply_symm_apply] }
  have hG : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have hM : M.card = T.card * Fintype.card H := by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr em
  have hT : T.card + S.card = Fintype.card (G ⧸ H) := by
    simpa only [T, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hq : (Fintype.card (G ⧸ H) : ℚ) ≠ 0 := by positivity
  have hd : (Fintype.card H : ℚ) ≠ 0 := by positivity
  have hTq : (T.card : ℚ) + S.card = Fintype.card (G ⧸ H) := by exact_mod_cast hT
  suffices heq : (M.card : ℚ) / Fintype.card G =
      1 - (S.card : ℚ) / Fintype.card (G ⧸ H) by
    unfold misses classFraction
    convert heq using 4 <;> first | rfl | apply Subsingleton.elim | ext x <;> simp [M, S, H, π]
  rw [hG, hM]
  push_cast
  calc
    (T.card : ℚ) * Fintype.card H / (Fintype.card (G ⧸ H) * Fintype.card H) =
        (T.card : ℚ) / Fintype.card (G ⧸ H) := by
      field_simp
    _ = 1 - (S.card : ℚ) / Fintype.card (G ⧸ H) := by
      apply (div_eq_iff hq).2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hq]
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_428995.main := by
  classical
  intro F _ _ n _ _ _ J _ _ i _
  have h : (Fintype.card (Family F n) : ℚ) ≠ 0 := by positivity
  simp_rw [oma_428995_count]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
  rw [sub_div, div_self h]
