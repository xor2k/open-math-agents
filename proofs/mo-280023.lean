import OMAStatements.S_mo_280023

/-!
The characteristic-two family `y² + y = x⁵ + u x³` is smooth and supersingular.
The fifth power of the parameter is constant on each isomorphism class in this family.
-/

open OMA.S_mo_280023 Polynomial

namespace OMA.Mo280023

variable {k : Type} [Field k]

private def hFamily : Fin 4 → k := ![1, 0, 0, 0]

private def fFamily (u : k) : Fin 7 → k := ![0, 0, 0, u, 0, 1, 0]

private lemma twoZero (k : Type) [Ring k] [CharP k 2] : (2 : k) = 0 := by
  exact CharP.cast_eq_zero k 2

private lemma hFamilyPoly : Hpoly (hFamily : Fin 4 → k) = 1 := by
  simp [Hpoly, hFamily, Fin.sum_univ_succ]

private lemma smoothFamily [CharP k 2] (u : k) : IsSmooth hFamily (fFamily u) := by
  have hr : Hpoly (fun i => (hFamily : Fin 4 → k) i.rev) = X ^ 3 := by
    simp [Hpoly, hFamily, Fin.sum_univ_succ, Fin.rev]
  have fr : Fpoly (fun i => fFamily u i.rev) = X + C u * X ^ 3 := by
    simp [Fpoly, fFamily, Fin.sum_univ_succ, Fin.rev]
  constructor
  · intro x y h
    simpa [hFamilyPoly, twoZero k] using h.2.1
  · intro x y h
    have hx : x = 0 := by simpa [hr, twoZero k] using h.2.1
    simpa [hr, fr, hx, derivative_pow] using h.2.2

private lemma supersingularFamily (u : k) : IsSupersingular 2 hFamily (fFamily u) := by
  simp only [IsSupersingular, hFamilyPoly]
  simp [hFamily]

private noncomputable def form {n : ℕ} (g : Fin (n + 1) → k) {A : Type*}
    [CommSemiring A] [Algebra k A] (U V : A) : A :=
  ∑ i : Fin (n + 1), algebraMap k A (g i) * U ^ (i : ℕ) * V ^ (n - (i : ℕ))

private lemma mapForm {n : ℕ} (g : Fin (n + 1) → k) {A B : Type*}
    [CommSemiring A] [Algebra k A] [CommSemiring B] [Algebra k B]
    (ϕ : A →ₐ[k] B) (U V : A) :
    ϕ (form g U V) = form g (ϕ U) (ϕ V) := by
  simp [form]

private abbrev Binary (k : Type) [Field k] := MvPolynomial (Fin 2) k

private lemma homogeneousForm {n : ℕ} (g : Fin (n + 1) → k) {U V : Binary k}
    (hU : U.IsHomogeneous 1) (hV : V.IsHomogeneous 1) :
    (form g U V).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  have hc : (algebraMap k (Binary k) (g i)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h := (hc.mul (hU.pow (i : ℕ))).mul (hV.pow (n - (i : ℕ)))
  simpa [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] using h

private lemma formF {A : Type*} [CommSemiring A] [Algebra k A] (u : k) (U V : A) :
    form (fFamily u) U V = U ^ 5 * V + algebraMap k A u * U ^ 3 * V ^ 3 := by
  simp [form, fFamily, Fin.sum_univ_succ, add_comm]

private lemma liftIdentity {n : ℕ} {P Q : Binary k}
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (h : MvPolynomial.aeval ![(X : k[X]), 1] P = MvPolynomial.aeval ![(X : k[X]), 1] Q) : P = Q := by
  rw [← homogenize_eq_of_isHomogeneous hP rfl, ← homogenize_eq_of_isHomogeneous hQ rfl, h]

private lemma linearHomogeneous (a b : k) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
  exact ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X k _)).add
    ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X k _))

/-- Homogenizing the isomorphism identities allows arbitrary substitutions for both coordinates. -/
private lemma isoIdentities [CharP k 2] {h : Fin 4 → k} {f : Fin 7 → k} {u : k}
    (iso : IsIso h f hFamily (fFamily u)) :
    ∃ a b c d e : k, ∃ t : Fin 4 → k, a * d - b * c ≠ 0 ∧ e ≠ 0 ∧
      ∀ U V : k[X],
        form h (C a * U + C b * V) (C c * U + C d * V) = C e * V ^ 3 ∧
        C e ^ 2 * form (fFamily u) U V =
          form f (C a * U + C b * V) (C c * U + C d * V) -
          form t U V ^ 2 - (C e * V ^ 3) * form t U V := by
  obtain ⟨a, b, c, d, e, t, hdet, he, hh, hf⟩ := iso
  let x : Binary k := MvPolynomial.X 0
  let z : Binary k := MvPolynomial.X 1
  let L : Binary k := MvPolynomial.C a * x + MvPolynomial.C b * z
  let N : Binary k := MvPolynomial.C c * x + MvPolynomial.C d * z
  have hx : x.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k _
  have hz : z.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k _
  have hL : L.IsHomogeneous 1 := linearHomogeneous a b
  have hN : N.IsHomogeneous 1 := linearHomogeneous c d
  have he3 : (MvPolynomial.C e * z ^ 3).IsHomogeneous 3 :=
    (MvPolynomial.isHomogeneous_C _ _).mul (hz.pow 3)
  have he0 : (MvPolynomial.C e : Binary k).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have he6 : (MvPolynomial.C e ^ 2 * form (fFamily u) x z).IsHomogeneous 6 :=
    (he0.pow 2).mul (homogeneousForm _ hx hz)
  have hT := homogeneousForm t hx hz
  have hH : form h L N = MvPolynomial.C e * z ^ 3 := by
    apply liftIdentity (homogeneousForm h hL hN) he3
    simpa [mapForm, L, N, x, z, form, Hpoly, hFamily, Fin.sum_univ_succ, twoZero (k[X])]
      using hh.symm
  have hF : MvPolynomial.C e ^ 2 * form (fFamily u) x z =
      form f L N - form t x z ^ 2 - form h L N * form t x z := by
    apply liftIdentity he6
      (((homogeneousForm f hL hN).sub (hT.pow 2)).sub ((homogeneousForm h hL hN).mul hT))
    simpa [mapForm, L, N, x, z, form, Hpoly, Fpoly] using hf
  refine ⟨a, b, c, d, e, t, hdet, he, fun U V => ⟨?_, ?_⟩⟩
  · simpa [mapForm, L, N, x, z] using
      congrArg (MvPolynomial.aeval (![U, V] : Fin 2 → k[X])) hH
  · rw [hH] at hF
    simpa [mapForm, L, N, x, z] using
      congrArg (MvPolynomial.aeval (![U, V] : Fin 2 → k[X])) hF

private lemma affineInvariant [CharP k 2] {u v a b d e₁ e₂ : k}
    (he₂ : e₂ ≠ 0) (hd : d ≠ 0) (he : e₁ = e₂ * d ^ 3) (T : k[X])
    (hf : C (e₁ ^ 2) * (X ^ 5 + C u * X ^ 3) =
      C (e₂ ^ 2) * ((C a * X + C b) ^ 5 * C d +
        C v * (C a * X + C b) ^ 3 * C (d ^ 3)) + T ^ 2 + C e₁ * T) :
    u ^ 5 = v ^ 5 := by
  let L : k[X] := C a * X + C b
  let P : k[X] := X ^ 5 + C u * X ^ 3
  let Q : k[X] := L ^ 5 * C d + C v * L ^ 3 * C (d ^ 3)
  change C (e₁ ^ 2) * P = C (e₂ ^ 2) * Q + T ^ 2 + C e₁ * T at hf
  have hL : L.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le a 1
    · simp
  have hP : P.natDegree ≤ 5 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_X_pow_le u 3).trans (by decide)
  have hQ : Q.natDegree ≤ 5 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_mul_C_le _ _).trans (natDegree_pow_le_of_le 5 hL)
    · exact (natDegree_mul_C_le _ _).trans
        ((natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le 3 hL).trans (by decide)))
  have sqCoeff (i : ℕ) :
      (T ^ 2).coeff i = if 2 ∣ i then T.coeff (i / 2) ^ 2 else 0 := by
    rw [← map_frobenius_expand, coeff_map, coeff_expand (by decide : 0 < 2)]
    split_ifs <;> simp [frobenius_def]
  -- A term of degree at least three in T would give an uncancelled leading term in T².
  have hT : T.natDegree ≤ 2 := by
    by_contra! h
    let i := 2 * T.natDegree
    have hi : 5 < i := by dsimp [i]; omega
    have hiT : T.natDegree < i := by dsimp [i]; omega
    have hcoeff := congrArg (fun p : k[X] => p.coeff i) hf
    simp only [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hP.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hi), coeff_eq_zero_of_natDegree_lt hiT,
      mul_zero, zero_add, add_zero, sqCoeff] at hcoeff
    have hzero : T.leadingCoeff ^ 2 = 0 := by
      change 0 = (if 2 ∣ 2 * T.natDegree then T.coeff (2 * T.natDegree / 2) ^ 2 else 0)
        at hcoeff
      rw [if_pos (show 2 ∣ 2 * T.natDegree from ⟨_, rfl⟩),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hcoeff
      exact hcoeff.symm
    have hne : T ≠ 0 := by
      intro hzero
      simp [hzero] at h
    exact (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hne)) hzero
  have hL2 : L ^ 2 = (C a * X) ^ 2 + (C b) ^ 2 :=
    add_pow_char _ _ 2
  have hL4 : L ^ 4 = (C a * X) ^ 4 + (C b) ^ 4 :=
    add_pow_char_pow _ _ 2 2
  have hL3 : L ^ 3 = C (a ^ 3) * X ^ 3 + C (a ^ 2 * b) * X ^ 2 +
      C (b ^ 2 * a) * X + C (b ^ 3) := by
    rw [show L ^ 3 = L ^ 2 * L by ring, hL2]
    simp only [L, map_mul, map_pow, mul_pow]
    ring
  have hL5 : L ^ 5 = C (a ^ 5) * X ^ 5 + C (a ^ 4 * b) * X ^ 4 +
      C (b ^ 4 * a) * X + C (b ^ 5) := by
    rw [show L ^ 5 = L ^ 4 * L by ring, hL4]
    simp only [L, map_mul, map_pow, mul_pow]
    ring
  have c5 := congrArg (fun p : k[X] => p.coeff 5) hf
  have c3 := congrArg (fun p : k[X] => p.coeff 3) hf
  have t5 : T.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (hT.trans_lt (by decide))
  have t3 : T.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hT.trans_lt (by decide))
  have h5 : e₁ ^ 2 = e₂ ^ 2 * (a ^ 5 * d) := by
    simp only [P, Q, hL3, hL5, coeff_add, coeff_C_mul, coeff_mul_C, coeff_X_pow,
      coeff_X, coeff_C, sqCoeff, t5] at c5
    norm_num at c5
    exact c5
  have h3 : e₁ ^ 2 * u = e₂ ^ 2 * (v * a ^ 3 * d ^ 3) := by
    simp only [P, Q, hL3, hL5, coeff_add, coeff_C_mul, coeff_mul_C, coeff_X_pow,
      coeff_X, coeff_C, sqCoeff, t3] at c3
    norm_num at c3
    exact c3
  have ha : a ^ 5 = d ^ 5 := by
    apply mul_right_cancel₀ hd
    apply mul_left_cancel₀ (pow_ne_zero 2 he₂)
    rw [he] at h5
    linear_combination -h5
  have h3' : d ^ 3 * u = v * a ^ 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 he₂) (pow_ne_zero 3 hd))
    rw [he] at h3
    linear_combination h3
  have hu : u = v * (a / d) ^ 3 := by
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 3 hd), mul_comm u, h3']
  calc
    u ^ 5 = v ^ 5 * ((a / d) ^ 5) ^ 3 := by rw [hu]; ring
    _ = v ^ 5 := by simp [div_pow, ha, hd]

private lemma solveLinear {a b c d : k} (hdet : a * d - b * c ≠ 0) (x y : k) :
    ∃ U V : k, a * U + b * V = x ∧ c * U + d * V = y := by
  refine ⟨(d * x - b * y) / (a * d - b * c),
    (a * y - c * x) / (a * d - b * c), ?_, ?_⟩
  all_goals
    simp only [← mul_div_assoc, ← add_div]
    apply (div_eq_iff hdet).2
    ring

private lemma compareRightSides [CharP k 2] {P Q R E S T : k[X]}
    (hP : P = R - S ^ 2 - E * S) (hQ : Q = R - T ^ 2 - E * T) :
    P = Q + (T - S) ^ 2 + E * (T - S) := by
  have hs : (T - S) ^ 2 = T ^ 2 - S ^ 2 := sub_pow_char T S
  linear_combination hP - hQ - hs

private lemma commonRepresentative [CharP k 2] {h : Fin 4 → k} {f : Fin 7 → k} {u v : k}
    (iso₁ : IsIso h f hFamily (fFamily u)) (iso₂ : IsIso h f hFamily (fFamily v)) :
    u ^ 5 = v ^ 5 := by
  obtain ⟨a, b, c, d, e, t, _, he, eq₁⟩ := isoIdentities iso₁
  obtain ⟨a', b', c', d', e', s, hdet, he', eq₂⟩ := isoIdentities iso₂
  -- Apply the inverse of the second coordinate change to the columns of the first.
  obtain ⟨A, G, hA, hG⟩ := solveLinear hdet a c
  obtain ⟨B, J, hB, hJ⟩ := solveLinear hdet b d
  let U : k[X] := C A * X + C B
  let V : k[X] := C G * X + C J
  have hL : C a' * U + C b' * V = C a * X + C b := by
    calc
      _ = C (a' * A + b' * G) * X + C (a' * B + b' * J) := by
        simp only [U, V, map_add, map_mul]
        ring
      _ = _ := by rw [hA, hB]
  have hN : C c' * U + C d' * V = C c * X + C d := by
    calc
      _ = C (c' * A + d' * G) * X + C (c' * B + d' * J) := by
        simp only [U, V, map_add, map_mul]
        ring
      _ = _ := by rw [hG, hJ]
  obtain ⟨hh₁, hf₁⟩ := eq₁ X 1
  obtain ⟨hh₂, hf₂⟩ := eq₂ U V
  simp only [mul_one, one_pow] at hh₁ hf₁
  rw [hL, hN] at hh₂ hf₂
  have hrel : C e' * V ^ 3 = C e := hh₂.symm.trans hh₁
  rw [hrel] at hf₂
  -- The binary cubic of the family is the cube of the second coordinate.
  let D := V.coeff 0
  have hV : V = C D := by
    apply eq_C_of_natDegree_eq_zero
    have hdeg := congrArg (fun P : k[X] => P.natDegree) hrel
    simp only [natDegree_C_mul he', natDegree_pow, natDegree_C] at hdeg
    omega
  have heq : e = e' * D ^ 3 := C_injective (by simpa only [hV, map_pow, map_mul] using hrel.symm)
  have hD : D ≠ 0 := by
    intro hz
    exact he (by simp [heq, hz])
  have fU : form (fFamily u) (X : k[X]) 1 = X ^ 5 + C u * X ^ 3 := by
    simp only [formF, mul_one, one_pow, ← C_eq_algebraMap]
  have fV : form (fFamily v) U V = (C A * X + C B) ^ 5 * C D +
      C v * (C A * X + C B) ^ 3 * C (D ^ 3) := by
    simp only [formF, hV, U, ← C_pow, ← C_eq_algebraMap]
  have hf := compareRightSides hf₁ hf₂
  rw [fU, fV] at hf
  exact affineInvariant he' hD heq _ (by simpa only [← C_pow] using hf)

end OMA.Mo280023

open OMA.Mo280023 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280023.main) := by
  classical
  intro hmain
  let k := AlgebraicClosure (ZMod 2)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : CharP k 2 := charP_of_injective_algebraMap
    (algebraMap (ZMod 2) k).injective 2
  obtain ⟨R, hR⟩ := hmain 2 k
  let fiber (r : (Fin 4 → k) × (Fin 7 → k)) : Set k :=
    {u | IsIso r.1 r.2 hFamily (fFamily u)}
  have hfinite (r : (Fin 4 → k) × (Fin 7 → k)) : (fiber r).Finite := by
    by_cases h : (fiber r).Nonempty
    · obtain ⟨u, hu⟩ := h
      have hp : (X ^ 5 - C (u ^ 5) : k[X]) ≠ 0 := by
        intro hz
        have hc := congrArg (fun P : k[X] => P.coeff 5) hz
        simp only [coeff_sub, coeff_X_pow, coeff_C,
          if_neg (by decide : (5 : ℕ) ≠ 0), sub_zero, coeff_zero] at hc
        exact one_ne_zero hc
      apply (finite_setOfPred_isRoot hp).subset
      intro v hv
      have huv := commonRepresentative hv hu
      simp [IsRoot, sub_eq_zero, huv]
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  have hall : (Set.univ : Set k).Finite := by
    apply (R.finite_toSet.biUnion (t := fiber) (fun r _ => hfinite r)).subset
    intro u _
    obtain ⟨r, hr, h⟩ := hR (hFamily, fFamily u) (smoothFamily u) (supersingularFamily u)
    exact Set.mem_iUnion₂.mpr ⟨r, hr, h⟩
  exact Set.infinite_univ hall
