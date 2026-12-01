import OMAStatements.S_arxiv_2109_07887

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi kähler₁ kähler₂
  have bisectional (x y : V) :
      R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    have h₁ : R (J x) y x (J y) = -R x (J y) x (J y) := by
      calc
        R (J x) y x (J y) = R (J (J x)) (J y) x (J y) :=
          (kähler₁ (J x) y x (J y)).symm
        _ = -R x (J y) x (J y) := by
          rw [complex x, ← neg_one_smul ℝ x, map_smul]
          simp only [LinearMap.smul_apply, smul_eq_mul, neg_one_mul]
    have h₂ : R y x (J x) (J y) = -R x y x y := by
      rw [kähler₂, skew₁ y x x y]
    have h := bianchi x (J x) y (J y)
    rw [h₁, h₂] at h
    linarith only [h]
  have sectional_zero (x y : V) (hdep : ∃ a : ℝ, y = a • x) :
      R x y x y = 0 := by
    have hxx : R x x x x = 0 := by linarith only [skew₁ x x x x]
    obtain ⟨a, rfl⟩ := hdep
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hxx, mul_zero]
  have sectional_nonpos
      (h : ∀ x y : V, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0)
      (x y : V) (hx : x ≠ 0) : R x y x y ≤ 0 := by
    by_cases hdep : ∃ a : ℝ, y = a • x
    · exact (sectional_zero x y hdep).le
    · exact h x y hx hdep
  constructor
  · intro h x y hx _
    rw [bisectional]
    exact add_nonpos (sectional_nonpos h x y hx) (sectional_nonpos h x (J y) hx)
  · intro h x y hx hy
    have hn (u v : V) (hu : u ≠ 0) : R u v u v ≤ 0 :=
      sectional_nonpos (fun a b ha hab => (h a b ha hab).le) u v hu
    rw [bisectional]
    by_cases hdep : ∃ a : ℝ, y = a • x
    · have hJindep : ¬ ∃ b : ℝ, J y = b • x := by
        obtain ⟨a, rfl⟩ := hdep
        rintro ⟨b, hb⟩
        have ha : a ≠ 0 := by
          rintro rfl
          simp at hy
        have heigen : J x = (a⁻¹ * b) • x := by
          calc
            J x = a⁻¹ • J (a • x) := by
              rw [map_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
            _ = (a⁻¹ * b) • x := by rw [hb, smul_smul]
        have heigen_sq := congrArg J heigen
        rw [complex, map_smul, heigen, smul_smul, ← neg_one_smul ℝ x] at heigen_sq
        have hs : (-1 : ℝ) = (a⁻¹ * b) * (a⁻¹ * b) :=
          smul_left_injective ℝ hx heigen_sq
        nlinarith only [hs, mul_self_nonneg (a⁻¹ * b)]
      rw [sectional_zero x y hdep, zero_add]
      exact h x (J y) hx hJindep
    · simpa only [add_zero] using add_lt_add_of_lt_of_le (h x y hx hdep) (hn x (J y) hx)
