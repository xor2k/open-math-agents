import OMAStatements.S_mo_372916

open OMA.S_mo_372916

namespace O259W372916

theorem alt_eq_det {R : Type} [CommRing R]
    (f : (Fin 3 → R) [⋀^Fin 3]→ₗ[R] ⋀[R]^3 (Fin 3 → R)) (v : Fin 3 → Fin 3 → R) :
    f v = (Pi.basisFun R (Fin 3)).det v • f (Pi.basisFun R (Fin 3)) := by
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff R _).mp
  intro φ
  have h := congrArg (fun F => F v)
    (AlternatingMap.eq_smul_basis_det (Pi.basisFun R (Fin 3)) (φ.compAlternatingMap f))
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  rw [map_sub, map_smul, h, smul_eq_mul, mul_comm, sub_self]

theorem top_det (R : Type) [CommRing R] (g : Module.End R (Fin 3 → R))
    (x : ⋀[R]^3 (Fin 3 → R)) : exteriorPower.map 3 g x = LinearMap.det g • x := by
  have key : exteriorPower.map 3 g = LinearMap.det g • LinearMap.id := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span (R := R) (n := 3) (M := Fin 3 → R))
    intro v
    rw [exteriorPower.map_apply_ιMulti, LinearMap.smul_apply, LinearMap.id_apply,
      alt_eq_det (exteriorPower.ιMulti R 3) (g ∘ v), alt_eq_det (exteriorPower.ιMulti R 3) v,
      Module.Basis.det_comp, mul_smul]
  rw [key, LinearMap.smul_apply, LinearMap.id_apply]

theorem top_rank (R : Type) [CommRing R] [Nontrivial R] :
    Module.finrank R (⋀[R]^3 (Fin 3 → R)) = 1 := by
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  rfl

theorem detJ : J.det = -1 := by
  simp [J, Matrix.det_diagonal, Fin.prod_univ_three]

theorem simil_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) (nu mu : ℝ) (hA : IsSimil A nu)
    (hB : IsSimil B mu) :
    IsSimil (A * B) (nu * mu) ∧ theta (A * B) (nu * mu) = theta A nu * theta B mu := by
  obtain ⟨hA, hnu⟩ := hA
  obtain ⟨hB, hmu⟩ := hB
  refine ⟨⟨?_, mul_ne_zero hnu hmu⟩, ?_⟩
  · calc (A * B).conjTranspose * J * (A * B)
          = B.conjTranspose * (A.conjTranspose * J * A) * B := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = B.conjTranspose * ((nu : ℂ) • J) * B := by rw [hA]
      _ = (nu : ℂ) • (B.conjTranspose * J * B) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (nu : ℂ) • ((mu : ℂ) • J) := by rw [hB]
      _ = ((nu * mu : ℝ) : ℂ) • J := by rw [smul_smul, Complex.ofReal_mul]
  · rw [theta, theta, theta, Matrix.det_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem simil_norm (A : Matrix (Fin 3) (Fin 3) ℂ) (nu : ℝ) (hA : IsSimil A nu) :
    star A.det * A.det = (nu : ℂ) ^ 3 := by
  obtain ⟨hA, -⟩ := hA
  have hd := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul,
    Fintype.card_fin, detJ] at hd
  linear_combination (-1 : ℂ) * hd

theorem theta_norm (A : Matrix (Fin 3) (Fin 3) ℂ) (nu : ℝ) (hA : IsSimil A nu) :
    star (theta A nu) * theta A nu = (nu : ℂ) := by
  have e := simil_norm A nu hA
  have hn : (nu : ℂ) ≠ 0 := by exact_mod_cast hA.2
  have hs : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  rw [theta, star_div₀, hs, div_mul_div_comm, e]
  field_simp

theorem hodge_simil (z : ℂ) (hz : z ≠ 0) :
    IsSimil (hodge z) (Complex.normSq z) ∧ theta (hodge z) (Complex.normSq z) = z := by
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_eq_zero.not).mpr hz
  have hc : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  refine ⟨⟨?_, hn⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hodge, J, Complex.normSq_eq_conj_mul_self] <;> ring
  · rw [theta, hodge, Matrix.det_diagonal, Fin.prod_univ_three, ← Complex.mul_conj]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.star_def]
    field_simp

theorem conj_simil (g : Matrix (Fin 3) (Fin 3) ℂ) (mu : ℝ) (hg : IsSimil g mu) (z : ℂ)
    (hz : z ≠ 0) :
    IsSimil (g * hodge z * g⁻¹) (Complex.normSq z) ∧
      theta (g * hodge z * g⁻¹) (Complex.normSq z) = z := by
  have hmu : (mu : ℂ) ≠ 0 := by exact_mod_cast hg.2
  have hdet : g.det ≠ 0 := by
    intro h0
    have e := simil_norm g mu hg
    rw [h0, mul_zero] at e
    exact hmu (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp e.symm)
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hdet
  have h2 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h1 : (g⁻¹).conjTranspose * g.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
  have hX : (mu : ℂ) • ((g⁻¹).conjTranspose * J * g⁻¹) = J := by
    calc (mu : ℂ) • ((g⁻¹).conjTranspose * J * g⁻¹)
          = (g⁻¹).conjTranspose * ((mu : ℂ) • J) * g⁻¹ := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (g⁻¹).conjTranspose * (g.conjTranspose * J * g) * g⁻¹ := by rw [hg.1]
      _ = ((g⁻¹).conjTranspose * g.conjTranspose) * J * (g * g⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = J := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hinv : IsSimil g⁻¹ mu⁻¹ := by
    refine ⟨?_, inv_ne_zero hg.2⟩
    calc (g⁻¹).conjTranspose * J * g⁻¹
          = ((mu : ℂ)⁻¹ * (mu : ℂ)) • ((g⁻¹).conjTranspose * J * g⁻¹) := by
            rw [inv_mul_cancel₀ hmu, one_smul]
      _ = (mu : ℂ)⁻¹ • ((mu : ℂ) • ((g⁻¹).conjTranspose * J * g⁻¹)) := by rw [smul_smul]
      _ = ((mu⁻¹ : ℝ) : ℂ) • J := by rw [hX, Complex.ofReal_inv]
  obtain ⟨hh, ht⟩ := hodge_simil z hz
  have s1 := (simil_mul g (hodge z) mu (Complex.normSq z) hg hh).1
  have s2 := (simil_mul (g * hodge z) g⁻¹ _ _ s1 hinv).1
  have e : mu * Complex.normSq z * mu⁻¹ = Complex.normSq z := by
    have hmu' := hg.2
    field_simp
  rw [e] at s2
  refine ⟨s2, ?_⟩
  have hdd : g.det * (g⁻¹).det = 1 := by rw [← Matrix.det_mul, h2, Matrix.det_one]
  rw [theta, Matrix.det_mul, Matrix.det_mul]
  calc g.det * (hodge z).det * (g⁻¹).det / (Complex.normSq z : ℂ)
        = (g.det * (g⁻¹).det) * (hodge z).det / (Complex.normSq z : ℂ) := by ring
    _ = theta (hodge z) (Complex.normSq z) := by rw [hdd, one_mul, theta]
    _ = z := ht

theorem star_one_add_I : star (1 + Complex.I) = 1 - Complex.I := by
  rw [Complex.star_def, map_add, map_one, Complex.conj_I]
  ring

theorem sig (k : ℕ) (hk : k ≤ 3) :
    (∀ z : ℂ, z ≠ 0 → z ^ k * star z ^ (3 - k) / (z * star z) = z) ↔ k = 2 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hz0 : (1 + Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hprod : (1 + Complex.I) * (1 - Complex.I) = 2 := by
    linear_combination (-1 : ℂ) * hI
  constructor
  · intro h
    have h' := h (1 + Complex.I) hz0
    rw [star_one_add_I, hprod, div_eq_iff (by norm_num)] at h'
    interval_cases k <;> simp only [Nat.reduceSub] at h'
    · have c : (4 : ℂ) + 4 * Complex.I = 0 := by
        linear_combination (-1 : ℂ) * h' + (3 - Complex.I) * hI
      have := congrArg Complex.re c
      norm_num at this
    · have c : (4 : ℂ) * Complex.I = 0 := by
        linear_combination (-1 : ℂ) * h' + (-1 + Complex.I) * hI
      have := congrArg Complex.im c
      norm_num at this
    · rfl
    · have c : (4 : ℂ) = 0 := by
        linear_combination (-1 : ℂ) * h' + (3 + Complex.I) * hI
      norm_num at c
  · rintro rfl z hz
    have hs : star z ≠ 0 := star_ne_zero.mpr hz
    field_simp
    ring

end O259W372916

open O259W372916 in
theorem OMA.solution : type_of% @OMA.S_mo_372916.main :=
  ⟨top_det, top_rank, simil_mul, theta_norm, hodge_simil, conj_simil, sig⟩
