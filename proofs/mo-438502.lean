import OMAStatements.S_mo_438502

namespace OMA.S_mo_438502

open scoped MatrixGroups

private def word : B3 := s1 * s2⁻¹ * s1 * s2⁻¹ * s1

private def braidHom {G : Type*} [Group G] (f : Fin 2 → G)
    (h : f 0 * f 1 * f 0 = f 1 * f 0 * f 1) : B3 →* G :=
  PresentedGroup.toGroup (f := f) fun r hr => by
    have hr' := Set.mem_singleton_iff.mp hr
    rw [hr']
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h, mul_inv_cancel]

private def exponentHom : B3 →* Multiplicative ℤ :=
  braidHom (fun _ => Multiplicative.ofAdd 1) rfl

private def exponent (x : B3) : ℤ := Multiplicative.toAdd (exponentHom x)

@[simp] private lemma exponent_one : exponent 1 = 0 := by
  simp [exponent]

@[simp] private lemma exponent_mul (x y : B3) : exponent (x * y) = exponent x + exponent y := by
  simp [exponent]

@[simp] private lemma exponent_inv (x : B3) : exponent x⁻¹ = -exponent x := by
  simp [exponent]

@[simp] private lemma exponent_s1 : exponent s1 = 1 := by
  simp [exponent, exponentHom, braidHom, s1]

@[simp] private lemma exponent_s2 : exponent s2 = 1 := by
  simp [exponent, exponentHom, braidHom, s2]

private lemma exponent_conj (g a : B3) : exponent (g * a * g⁻¹) = exponent a := by
  simp

@[simp] private lemma exponent_word : exponent word = 1 := by
  norm_num [word]

section Matrices

variable (R : Type) [CommRing R]

private def upper (t : R) : SL(2, R) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

private def lower (t : R) : SL(2, R) :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two_of]⟩

private def representation : B3 →* SL(2, R) :=
  braidHom ![upper R 1, lower R (-1)] (by
    apply Subtype.ext
    change (!![(1 : R), 1; 0, 1] * !![1, 0; -1, 1] * !![1, 1; 0, 1]) =
      (!![1, 0; -1, 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1])
    simp)

@[simp] private lemma representation_s1 : representation R s1 = upper R 1 := by
  simp [representation, braidHom, s1]

@[simp] private lemma representation_s2 : representation R s2 = lower R (-1) := by
  simp [representation, braidHom, s2]

private def braidTrace (x : B3) : R := Matrix.trace (representation R x : Matrix (Fin 2) (Fin 2) R)

private lemma braidTrace_cycle (x y : B3) : braidTrace R (x * y) = braidTrace R (y * x) := by
  simp only [braidTrace, map_mul, Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.trace_mul_comm _ _

private lemma braidTrace_conj (g a : B3) : braidTrace R (g * a * g⁻¹) = braidTrace R a := by
  rw [braidTrace_cycle R (g * a) g⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma braidTrace_inv (x : B3) : braidTrace R x⁻¹ = braidTrace R x := by
  simp [braidTrace, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, add_comm]

private lemma braidTrace_reverse (x y : B3) :
    braidTrace R ((x * y)⁻¹ * y) = braidTrace R x := by
  rw [mul_inv_rev, show y⁻¹ * x⁻¹ * y = y⁻¹ * x⁻¹ * (y⁻¹)⁻¹ by rw [inv_inv],
    braidTrace_conj, braidTrace_inv]

@[simp] private lemma braidTrace_one : braidTrace R 1 = 2 := by
  simp [braidTrace, Matrix.one_fin_two, Matrix.trace_fin_two_of, one_add_one_eq_two]

@[simp] private lemma braidTrace_s1 : braidTrace R s1 = 2 := by
  simp [braidTrace, upper, Matrix.trace_fin_two_of, one_add_one_eq_two]

@[simp] private lemma braidTrace_s1s2 : braidTrace R (s1 * s2) = 1 := by
  simp only [braidTrace, map_mul, representation_s1, representation_s2,
    Matrix.SpecialLinearGroup.coe_mul]
  change Matrix.trace (!![(1 : R), 1; 0, 1] * !![1, 0; -1, 1]) = 1
  simp [Matrix.trace_fin_two_of]

@[simp] private lemma braidTrace_s1inv_s2inv : braidTrace R (s1⁻¹ * s2⁻¹) = 1 := by
  rw [braidTrace_cycle, ← mul_inv_rev, braidTrace_inv, braidTrace_s1s2]

@[simp] private lemma braidTrace_s1s2inv : braidTrace R (s1 * s2⁻¹) = 3 := by
  simp only [braidTrace, map_mul, map_inv, representation_s1, representation_s2,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  change Matrix.trace (!![(1 : R), 1; 0, 1] * Matrix.adjugate !![1, 0; -1, 1]) = 3
  simp [Matrix.adjugate_fin_two_of, Matrix.trace_fin_two_of]
  ring

private lemma representation_word :
    (representation R word : Matrix (Fin 2) (Fin 2) R) = !![5, 8; 3, 5] := by
  simp only [word, map_mul, map_inv, representation_s1, representation_s2,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  change !![(1 : R), 1; 0, 1] * Matrix.adjugate !![1, 0; -1, 1] * !![1, 1; 0, 1] *
    Matrix.adjugate !![1, 0; -1, 1] * !![1, 1; 0, 1] = !![5, 8; 3, 5]
  simp [Matrix.adjugate_fin_two_of]
  norm_num

/-- The diagonal entries of the conjugate shear contribute ten to the trace of the
product with the image of the braid word. -/
private lemma shearTrace (M : Matrix (Fin 2) (Fin 2) R) (hdet : M.det = 1) (t : R) :
    Matrix.trace (M * !![1, t; 0, 1] * M.adjugate * !![5, 8; 3, 5]) =
      10 + t * (3 * M 0 0 ^ 2 - 8 * M 1 0 ^ 2) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : R, M = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  simp only [Matrix.det_fin_two_of] at hdet
  simp [Matrix.adjugate_fin_two_of, Matrix.trace_fin_two_of]
  linear_combination 10 * hdet

private lemma trace_shear_word (g a : B3) (t : R) (ha : representation R a = upper R t) :
    braidTrace R (g * a * g⁻¹ * word) =
      10 + t * (3 * (representation R g) 0 0 ^ 2 - 8 * (representation R g) 1 0 ^ 2) := by
  simp only [braidTrace, map_mul, map_inv, ha, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, representation_word]
  exact shearTrace R (representation R g) (Matrix.SpecialLinearGroup.det_coe _) t

private lemma representation_s1inv : representation R s1⁻¹ = upper R (-1) := by
  rw [map_inv, representation_s1]
  apply Subtype.ext
  change Matrix.adjugate !![(1 : R), 1; 0, 1] = !![1, -1; 0, 1]
  simp [Matrix.adjugate_fin_two_of]

end Matrices

private lemma positive_shear_mod_eight :
    ∀ a c : ZMod 8, 10 + 1 * (3 * a ^ 2 - 8 * c ^ 2) ≠ 1 := by decide

private lemma negative_shear_mod_eight :
    ∀ a c : ZMod 8, 10 + (-1) * (3 * a ^ 2 - 8 * c ^ 2) ≠ 3 := by decide

private lemma negative_shear_mod_three :
    ∀ a c : ZMod 3, 10 + (-1) * (3 * a ^ 2 - 8 * c ^ 2) ≠ 2 := by decide

private lemma positive_shear (g : B3) : braidTrace (ZMod 8) (g * s1 * g⁻¹ * word) ≠ 1 := by
  rw [trace_shear_word _ g s1 1 (representation_s1 _)]
  exact positive_shear_mod_eight _ _

private lemma negative_shear_eight (g : B3) :
    braidTrace (ZMod 8) (g * s1⁻¹ * g⁻¹ * word) ≠ 3 := by
  rw [trace_shear_word _ g s1⁻¹ (-1) (representation_s1inv _)]
  exact negative_shear_mod_eight _ _

private lemma negative_shear_three (g : B3) :
    braidTrace (ZMod 3) (g * s1⁻¹ * g⁻¹ * word) ≠ 2 := by
  rw [trace_shear_word _ g s1⁻¹ (-1) (representation_s1inv _)]
  exact negative_shear_mod_three _ _

private theorem obstruction : ¬ ∃ c : B3, TrivialClosure c ∧ TrivialClosure (c * word) := by
  rintro ⟨c, ⟨g, a, ha, hc⟩, ⟨h, b, hb, hcb⟩⟩
  have hexp : exponent b = exponent a + 1 := by
    calc
      exponent b = exponent (c * word) := by rw [hcb, exponent_conj]
      _ = exponent a + 1 := by rw [exponent_mul, exponent_word, hc, exponent_conj]
  have trace_product (R : Type) [CommRing R] : braidTrace R (c * word) = braidTrace R b := by
    rw [hcb, braidTrace_conj]
  -- Right multiplication of the inverse product by the word gives a conjugate of c⁻¹.
  have trace_reversed (R : Type) [CommRing R] :
      braidTrace R ((c * word)⁻¹ * word) = braidTrace R a := by
    rw [braidTrace_reverse, hc, braidTrace_conj]
  have hinv : (c * word)⁻¹ = h * b⁻¹ * h⁻¹ := by
    rw [hcb]
    simp [mul_inv_rev, mul_assoc]
  -- The exponent sum leaves six ordered pairs of representatives.
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hexp
  · apply negative_shear_three h
    simpa [hinv] using trace_reversed (ZMod 3)
  · apply positive_shear g
    simpa [hc] using trace_product (ZMod 8)
  · apply negative_shear_three g
    simpa [hc] using trace_product (ZMod 3)
  · apply negative_shear_eight g
    simpa [hc] using trace_product (ZMod 8)
  · apply positive_shear h
    simpa [hinv] using trace_reversed (ZMod 8)
  · apply negative_shear_eight h
    simpa [hinv] using trace_reversed (ZMod 8)

end OMA.S_mo_438502

theorem OMA.solution : type_of% @OMA.S_mo_438502.main :=
  OMA.S_mo_438502.obstruction
