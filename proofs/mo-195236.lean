import OMAStatements.S_mo_195236

/-!
# Twisted equivariant modular forms and SL_2(Z)-action on commuting pairs

Source: https://mathoverflow.net/questions/195236
Credit: @Kay0k1

Proof that SL_2(Z) acts on commuting pairs of any group G, that twisted automorphy factors
form 1-cocycles, that twisted equivariant forms form a bigraded C-algebra, and that changing
the cocycle by a coboundary gives an isomorphic space of forms.
-/

private lemma commute_zpow_mul {G : Type} [Group G] {g h : G} (hc : Commute g h)
    (a b : ℤ) : (g * h) ^ a = g ^ a * h ^ a := by
  exact hc.mul_zpow a

private lemma rightAct_mul_coord {G : Type} [Group G] {g h : G} (hc : Commute g h)
    (a b c d p q : ℤ) :
    (g ^ a * h ^ c) ^ p * (g ^ b * h ^ d) ^ q =
      g ^ (a * p + b * q) * h ^ (c * p + d * q) := by
  have h1 : Commute (g ^ a) (h ^ c) := hc.zpow_zpow a c
  have h2 : Commute (g ^ b) (h ^ d) := hc.zpow_zpow b d
  rw [h1.mul_zpow p, h2.mul_zpow q, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  have h3 : Commute (h ^ (c * p)) (g ^ (b * q)) := hc.symm.zpow_zpow (c * p) (b * q)
  calc
    (g ^ (a * p) * h ^ (c * p)) * (g ^ (b * q) * h ^ (d * q))
      = g ^ (a * p) * (h ^ (c * p) * g ^ (b * q)) * h ^ (d * q) := by group
    _ = g ^ (a * p) * (g ^ (b * q) * h ^ (c * p)) * h ^ (d * q) := by rw [h3.eq]
    _ = (g ^ (a * p) * g ^ (b * q)) * (h ^ (c * p) * h ^ (d * q)) := by group
    _ = g ^ (a * p + b * q) * h ^ (c * p + d * q) := by rw [zpow_add, zpow_add]

theorem OMA.solution : type_of% @OMA.S_mo_195236.main := by
  intro G _
  dsimp only
  have hright_one : ∀ p : {p : G × G // Commute p.1 p.2},
      (⟨(p.1.1 ^ (((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 0 0)) *
            p.1.2 ^ (((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 1 0)),
          p.1.1 ^ (((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 0 1)) *
            p.1.2 ^ (((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 1 1))),
         ((Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.1) _) _).mul_right
           (Commute.zpow_left (Commute.zpow_right p.2 _) _)).mul_left
           ((Commute.zpow_left (Commute.zpow_right p.2.symm _) _).mul_right
             (Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.2) _) _))⟩ :
        {p : G × G // Commute p.1 p.2}) = p := by
    intro p
    apply Subtype.ext
    simp
  have hright_mul : ∀ (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (p : {p : G × G // Commute p.1 p.2}),
      (⟨(p.1.1 ^ ((M * N).1 0 0) * p.1.2 ^ ((M * N).1 1 0),
          p.1.1 ^ ((M * N).1 0 1) * p.1.2 ^ ((M * N).1 1 1)),
         ((Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.1) _) _).mul_right
           (Commute.zpow_left (Commute.zpow_right p.2 _) _)).mul_left
           ((Commute.zpow_left (Commute.zpow_right p.2.symm _) _).mul_right
             (Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.2) _) _))⟩ :
        {p : G × G // Commute p.1 p.2}) =
      ⟨((p.1.1 ^ (M.1 0 0) * p.1.2 ^ (M.1 1 0)) ^ (N.1 0 0) *
          (p.1.1 ^ (M.1 0 1) * p.1.2 ^ (M.1 1 1)) ^ (N.1 1 0),
        (p.1.1 ^ (M.1 0 0) * p.1.2 ^ (M.1 1 0)) ^ (N.1 0 1) *
          (p.1.1 ^ (M.1 0 1) * p.1.2 ^ (M.1 1 1)) ^ (N.1 1 1)),
       ((Commute.zpow_left (Commute.zpow_right (Commute.refl _) _) _).mul_right
         (Commute.zpow_left (Commute.zpow_right
           (((Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.1) _) _).mul_right
             (Commute.zpow_left (Commute.zpow_right p.2 _) _)).mul_left
             ((Commute.zpow_left (Commute.zpow_right p.2.symm _) _).mul_right
               (Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.2) _) _))) _) _)).mul_left
         ((Commute.zpow_left (Commute.zpow_right
           (((Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.1) _) _).mul_right
             (Commute.zpow_left (Commute.zpow_right p.2 _) _)).mul_left
             ((Commute.zpow_left (Commute.zpow_right p.2.symm _) _).mul_right
               (Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.2) _) _))).symm _) _).mul_right
           (Commute.zpow_left (Commute.zpow_right (Commute.refl _) _) _))⟩ := by
    intro M N p
    apply Subtype.ext
    apply Prod.ext
    · change p.1.1 ^ ((M * N).1 0 0) * p.1.2 ^ ((M * N).1 1 0) =
        (p.1.1 ^ (M.1 0 0) * p.1.2 ^ (M.1 1 0)) ^ (N.1 0 0) *
          (p.1.1 ^ (M.1 0 1) * p.1.2 ^ (M.1 1 1)) ^ (N.1 1 0)
      rw [rightAct_mul_coord p.2]
      have h00 : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : (M * N).1 1 0 = M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00, h10]
    · change p.1.1 ^ ((M * N).1 0 1) * p.1.2 ^ ((M * N).1 1 1) =
        (p.1.1 ^ (M.1 0 0) * p.1.2 ^ (M.1 1 0)) ^ (N.1 0 1) *
          (p.1.1 ^ (M.1 0 1) * p.1.2 ^ (M.1 1 1)) ^ (N.1 1 1)
      rw [rightAct_mul_coord p.2]
      have h01 : (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (M * N).1 1 1 = M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01, h11]
  refine ⟨hright_one, hright_mul, ?_, ?_, ?_⟩
  · intro p
    simpa only [inv_one] using hright_one p
  · intro M N p
    simpa only [mul_inv_rev] using hright_mul N⁻¹ M⁻¹ p
  · intro X actX j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k ε hε M N p x
      rw [hε M N p, hj M N x, mul_zpow]
      ac_rfl
    · intro k ε
      refine ⟨?_, ?_, ?_⟩
      · intro M p x; simp
      · intro f hf g hg M p x
        simp only [Pi.add_apply, hf M p x, hg M p x, mul_add]
      · intro c f hf M p x
        simp only [Pi.smul_apply, smul_eq_mul, hf M p x]
        ring
    · intro k1 k2 ε1 ε2 f1 f2 hf1 hf2 M p x
      simp only [hf1 M p x, hf2 M p x, zpow_add, Units.val_mul]
      ring
    · intro k ε u
      let leftAct : Matrix.SpecialLinearGroup (Fin 2) ℤ →
          {p : G × G // Commute p.1 p.2} → {p : G × G // Commute p.1 p.2} :=
        fun M p =>
          ⟨(p.1.1 ^ (M⁻¹.1 0 0) * p.1.2 ^ (M⁻¹.1 1 0),
            p.1.1 ^ (M⁻¹.1 0 1) * p.1.2 ^ (M⁻¹.1 1 1)),
           ((Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.1) _) _).mul_right
             (Commute.zpow_left (Commute.zpow_right p.2 _) _)).mul_left
             ((Commute.zpow_left (Commute.zpow_right p.2.symm _) _).mul_right
               (Commute.zpow_left (Commute.zpow_right (Commute.refl p.1.2) _) _))⟩
      refine ⟨fun f q => (u q.1 : ℂ) * f q, fun g q => ((u q.1)⁻¹ : ℂ) * g q, ?_, ?_, ?_, ?_⟩
      · intro f
        funext q
        simp
      · intro g
        funext q
        simp
      · intro f hf M p x
        simp only [Set.mem_ofPred_eq] at hf ⊢
        rw [hf M p x]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        have hup : (u p : ℂ) ≠ 0 := (u p).ne_zero
        field_simp [hup]
      · intro g hg M p x
        simp only [Set.mem_ofPred_eq] at hg ⊢
        rw [hg M p x]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        have hup : (u (leftAct M p) : ℂ) ≠ 0 := (u (leftAct M p)).ne_zero
        field_simp [hup]
