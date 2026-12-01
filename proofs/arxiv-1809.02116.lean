import OMAStatements.S_arxiv_1809_02116

open OMA.S_arxiv_1809_02116
open QuadraticMap
open scoped BigOperators

private theorem unique_root_exponent {k : ℕ} (hk : 0 < k) {z : Values}
    (hz : k • z = 0) : ∃! r : ℕ, r < k ∧ asComplex z = root k ^ r := by
  let : NeZero k := ⟨hk.ne'⟩
  have hroot : IsPrimitiveRoot (root k) k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hpow : asComplex z ^ k = 1 := by
    change asComplex (k • z) = asComplex 0
    rw [hz]
  obtain ⟨r, hr, h⟩ := hroot.eq_pow_of_pow_eq_one hpow
  exact ⟨r, ⟨hr, h.symm⟩, fun s hs ↦ hroot.pow_inj hs.1 hr (hs.2.symm.trans h.symm)⟩

private theorem generator_nsmul {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    m i • generator m i = 0 := by
  rw [generator, ← Pi.single_smul, nsmul_one, ZMod.natCast_self, Pi.single_zero]

private theorem polar_generator_nsmul {n : ℕ} {m : Fin n → ℕ}
    (Q : QuadraticMap ℤ (CyclicProduct m) Values) (i : Fin n) (y : CyclicProduct m) :
    m i • polar Q (generator m i) y = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, ← Q.polar_smul_left, Nat.cast_smul_eq_nsmul,
    generator_nsmul, Q.polar_zero_left]

private theorem quadratic_generator_nsmul {n : ℕ} {m : Fin n → ℕ}
    (Q : QuadraticMap ℤ (CyclicProduct m) Values) (i : Fin n) :
    (Nat.gcd 2 (m i) * m i) • Q (generator m i) = 0 := by
  have hsquare : (m i * m i) • Q (generator m i) = 0 := by
    simpa only [← Nat.cast_mul, Nat.cast_smul_eq_nsmul, generator_nsmul, QuadraticMap.map_zero]
      using (Q.map_smul (m i : ℤ) (generator m i)).symm
  have hdouble : (2 * m i) • Q (generator m i) = 0 := by
    rw [mul_nsmul]
    simpa only [polar_self] using polar_generator_nsmul Q i (generator m i)
  rw [← Nat.gcd_mul_right]
  exact gcd_nsmul_eq_zero.mpr ⟨hdouble, hsquare⟩

private theorem coordinates_determine {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {Q Q' : QuadraticMap ℤ (CyclicProduct m) Values}
    (hgen : ∀ i, Q (generator m i) = Q' (generator m i))
    (hoff : ∀ i j, i < j → polar Q (generator m i) (generator m j) =
      polar Q' (generator m i) (generator m j)) : Q = Q' := by
  have hpair (i j : Fin n) : polar Q (generator m i) (generator m j) =
      polar Q' (generator m i) (generator m j) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hoff i j hij
    · rw [polar_self, polar_self, hgen]
    · rw [polar_comm Q, polar_comm Q']
      exact hoff j i hji
  apply QuadraticMap.ext
  intro x
  let f (i : Fin n) : CyclicProduct m := ((x i).val : ℤ) • generator m i
  have hsum : ∑ i, f i = x := by
    calc
      ∑ i, f i = ∑ i, Pi.single i (x i) := by
        apply Finset.sum_congr rfl
        intro i _
        let : NeZero (m i) := ⟨(hm i).ne'⟩
        change ((x i).val : ℤ) • generator m i = Pi.single i (x i)
        rw [generator, ← Pi.single_smul, Nat.cast_smul_eq_nsmul, nsmul_one,
          ZMod.natCast_zmod_val]
      _ = x := Finset.univ_sum_single x
  have hvalues (i : Fin n) : Q (f i) = Q' (f i) := by
    simp only [f, Q.map_smul, Q'.map_smul, hgen]
  have hpolar (p : Sym2 (Fin n)) :
      polarSym2 Q (p.map f) = polarSym2 Q' (p.map f) := by
    induction p using Sym2.inductionOn with
    | _ i j =>
      simp only [Sym2.map_mk, polarSym2_sym2Mk, f, polar_smul_left, polar_smul_right, hpair]
  rw [← hsum, Q.map_sum', Q'.map_sum']
  simp only [hvalues, hpolar]

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_02116.main := by
  intro n m hm Q
  refine ⟨?_, ?_, fun Q' hgen hoff ↦ coordinates_determine hm hgen hoff⟩
  · intro i
    exact unique_root_exponent
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by decide)) (hm i))
      (quadratic_generator_nsmul Q i)
  · intro i j _
    apply unique_root_exponent (Nat.gcd_pos_of_pos_left _ (hm i))
    apply gcd_nsmul_eq_zero.mpr
    refine ⟨polar_generator_nsmul Q i (generator m j), ?_⟩
    rw [polar_comm Q]
    exact polar_generator_nsmul Q j (generator m i)
