import OMAStatements.S_mo_175804

open MvPolynomial hiding R
open OMA.S_mo_175804

namespace OMA.Mo175804Proof

private noncomputable def restrict (A : Finset (Fin 4)) : Poly →ₐ[ℝ] Poly :=
  aeval fun
    | .inl i => if i ∈ A then D i else 0
    | .inr j => X (.inr j)

@[simp] private lemma restrict_D (A : Finset (Fin 4)) (i : Fin 4) :
    restrict A (D i) = if i ∈ A then D i else 0 := by
  simp [restrict, D]

@[simp] private lemma restrict_S (A : Finset (Fin 4)) (i : Fin 4) :
    restrict A (S i) = S i := by
  simp [restrict, S]

@[simp] private lemma restrict_R (A : Finset (Fin 4)) : restrict A R = R := by
  simp [restrict, R]

@[simp] private lemma restrict_c (A : Finset (Fin 4)) : restrict A cTerm = cTerm := by
  simp [cTerm]

@[simp] private lemma restrict_b (A : Finset (Fin 4)) (i : Fin 4) :
    restrict A (bTerm i) = bTerm i := by
  simp [bTerm, map_ofNat]

@[simp] private lemma restrict_a (A : Finset (Fin 4)) (i j : Fin 4) :
    restrict A (aTerm i j) = aTerm i j := by
  simp [aTerm, map_ofNat]

private lemma project_eq : project = restrict {0, 1} := by
  apply algHom_ext
  rintro (i | j)
  · fin_cases i <;> simp [project, restrict, D]
  · simp [project, restrict]

private lemma restrict_of_subset {A B : Finset (Fin 4)} (h : A ⊆ B) (p : Poly) :
    restrict A (restrict B p) = restrict A p := by
  change ((restrict A).comp (restrict B)) p = restrict A p
  congr 1
  apply algHom_ext
  rintro (i | j)
  · change restrict A (restrict B (D i)) = restrict A (D i)
    simp only [restrict_D]
    by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp_all
    exact (hj (h hi)).elim
  · simp [restrict]

private lemma restrict_homogeneous {p : Poly} {n : ℕ} (h : p.IsHomogeneous n)
    (A : Finset (Fin 4)) : (restrict A p).IsHomogeneous n := by
  have H := h.aeval (n := 1) (fun v : Var =>
    match v with | .inl i => if i ∈ A then D i else 0 | .inr j => X (.inr j)) (by
      rintro (i | j)
      · by_cases hi : i ∈ A
        · simpa [hi, D] using (isHomogeneous_X ℝ (Sum.inl i : Var))
        · simpa [hi] using (isHomogeneous_zero (R := ℝ) (σ := Var) 1)
      · exact isHomogeneous_X ℝ _)
  simpa [restrict] using H

private def varEquiv (σ : Equiv.Perm (Fin 4)) : Equiv.Perm Var :=
  Equiv.sumCongr σ σ.optionCongr

private lemma varEquiv_apply (σ : Equiv.Perm (Fin 4)) (v : Var) :
    varEquiv σ v = permVar σ v := by
  cases v with
  | inl i => rfl
  | inr j => cases j <;> rfl

private lemma permVar_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (permVar σ) := by
  intro a b hab
  apply (varEquiv σ).injective
  simpa only [varEquiv_apply] using hab

@[simp] private lemma rename_D (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (D i) = D (σ i) := by
  simp [D, permVar]

@[simp] private lemma rename_S (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (S i) = S (σ i) := by
  simp [S, permVar]

@[simp] private lemma rename_R (σ : Equiv.Perm (Fin 4)) :
    rename (permVar σ) R = R := by
  simp [R, permVar]

private lemma sum_S_perm (σ : Equiv.Perm (Fin 4)) :
    (∑ i, S (σ i)) = ∑ i, S i :=
  Equiv.sum_comp σ S

@[simp] private lemma rename_c (σ : Equiv.Perm (Fin 4)) :
    rename (permVar σ) cTerm = cTerm := by
  simp [cTerm, sum_S_perm]

@[simp] private lemma rename_b (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    rename (permVar σ) (bTerm i) = bTerm (σ i) := by
  simp [bTerm, sum_S_perm, map_ofNat]

@[simp] private lemma rename_a (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    rename (permVar σ) (aTerm i j) = aTerm (σ i) (σ j) := by
  simp [aTerm, map_ofNat]

@[simp] private lemma rename_quartic (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    rename (permVar σ) (pairQuartic i j) = pairQuartic (σ i) (σ j) := by
  simp [pairQuartic, map_ofNat]

private lemma quartic_comm (i j : Fin 4) : pairQuartic i j = pairQuartic j i := by
  unfold pairQuartic aTerm
  ring

private lemma restrict_rename (σ : Equiv.Perm (Fin 4)) {A B : Finset (Fin 4)}
    (h : ∀ i, σ i ∈ A ↔ i ∈ B) (p : Poly) :
    restrict A (rename (permVar σ) p) = rename (permVar σ) (restrict B p) := by
  change ((restrict A).comp (rename (permVar σ))) p =
    ((rename (permVar σ)).comp (restrict B)) p
  congr 1
  apply algHom_ext
  rintro (i | j)
  · change restrict A (rename (permVar σ) (D i)) =
      rename (permVar σ) (restrict B (D i))
    simp only [rename_D, restrict_D, h]
    split_ifs <;> simp
  · cases j with
    | none => change restrict A (rename (permVar σ) R) = _
              simp [R, restrict, permVar]
    | some j => change restrict A (rename (permVar σ) (S j)) = _
                simp [S, restrict, permVar]

private lemma restrict_quartic {A : Finset (Fin 4)} {i j : Fin 4}
    (hi : i ∈ A) (hj : j ∈ A) : restrict A (pairQuartic i j) = pairQuartic i j := by
  simp [pairQuartic, hi, hj, map_ofNat]

private lemma restrict_quartic_single {i j : Fin 4} (h : i ≠ j) :
    restrict {i} (pairQuartic i j) =
      (D i ^ 2 - cTerm * bTerm i) * (D i ^ 2 - aTerm i j * bTerm j) := by
  simp [pairQuartic, Ne.symm h]
  ring

private lemma quartic_homogeneous (i j : Fin 4) : (pairQuartic i j).IsHomogeneous 4 := by
  have hD (k : Fin 4) : (D k ^ 2).IsHomogeneous 2 := isHomogeneous_X_pow _ _
  have hS (k : Fin 4) : (S k).IsHomogeneous 1 := isHomogeneous_X ℝ _
  have hR : R.IsHomogeneous 1 := isHomogeneous_X ℝ _
  have hsum : (∑ k, S k).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun k _ => hS k)
  have hc : cTerm.IsHomogeneous 1 := hR.sub hsum
  have htwo (k : Fin 4) : (2 * S k).IsHomogeneous 1 := by
    simpa [map_ofNat] using (hS k).C_mul 2
  have hb (k : Fin 4) : (bTerm k).IsHomogeneous 1 := (hR.add hsum).sub (htwo k)
  have ha : (aTerm i j).IsHomogeneous 1 := (hc.add (htwo i)).add (htwo j)
  have hcross : (2 * D i ^ 2 * D j ^ 2).IsHomogeneous 4 := by
    have H : (2 * D i ^ 2).IsHomogeneous 2 := by simpa [map_ofNat] using (hD i).C_mul 2
    exact H.mul (hD j)
  have hleft := ((hD i).sub (ha.mul (hb j))).mul ((hD i).sub (hc.mul (hb i)))
  have hright := ((hD j).sub (hc.mul (hb j))).mul ((hD j).sub (ha.mul (hb i)))
  exact ((hleft.add hright).add hcross).sub (((ha.mul (hb j)).mul hc).mul (hb i))

private abbrev OtherVars := {v : Var // v ≠ Sum.inl (0 : Fin 4)}
private abbrev Base := MvPolynomial OtherVars ℝ

private noncomputable def univariate : Poly ≃ₐ[ℝ] Polynomial Base :=
  (renameEquiv ℝ (Equiv.optionSubtypeNe (Sum.inl (0 : Fin 4) : Var)).symm).trans
    (optionEquivLeft ℝ OtherVars)

@[simp] private lemma univariate_D :
    univariate (D 0) = Polynomial.X := by
  simp [univariate, D]

private lemma univariate_other {v : Var} (h : v ≠ Sum.inl (0 : Fin 4)) :
    univariate (X v) = Polynomial.C (X (⟨v, h⟩ : OtherVars)) := by
  simp [univariate, Equiv.optionSubtypeNe_symm_of_ne h]

private lemma univariate_degree_le (p : Poly) :
    (univariate p).natDegree ≤ p.totalDegree := by
  rw [univariate, AlgEquiv.trans_apply, natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree _ _).trans (totalDegree_rename_le _ _)

private noncomputable def constPart : Poly →ₐ[ℝ] Base :=
  aeval fun v => if h : v ≠ Sum.inl (0 : Fin 4) then X (⟨v, h⟩ : OtherVars) else 0

private noncomputable def extra (j : Fin 4) : Base := constPart (aTerm 0 j * bTerm j)
private noncomputable def common : Base := constPart (cTerm * bTerm 0)

private lemma univariate_right (j : Option (Fin 4)) :
    univariate (X (Sum.inr j)) = Polynomial.C (constPart (X (Sum.inr j))) := by
  rw [univariate_other (by simp)]
  simp [constPart]

private lemma univariate_S (j : Fin 4) :
    univariate (S j) = Polynomial.C (constPart (S j)) :=
  univariate_right (some j)

private lemma univariate_R :
    univariate R = Polynomial.C (constPart R) :=
  univariate_right none

private lemma univariate_c :
    univariate cTerm = Polynomial.C (constPart cTerm) := by
  simp [cTerm, univariate_S, univariate_R]

private lemma univariate_a (j : Fin 4) :
    univariate (aTerm 0 j) = Polynomial.C (constPart (aTerm 0 j)) := by
  simp [aTerm, univariate_c, univariate_S, map_ofNat]

private lemma univariate_b (j : Fin 4) :
    univariate (bTerm j) = Polynomial.C (constPart (bTerm j)) := by
  simp [bTerm, univariate_S, univariate_R, map_ofNat]

private noncomputable def quad {A : Type*} [Ring A] (u : A) : Polynomial A :=
  Polynomial.X ^ 2 - Polynomial.C u

private lemma quad_degree {A : Type*} [Ring A] [Nontrivial A] (u : A) :
    (quad u).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C

private lemma quad_ne_zero {A : Type*} [Ring A] [Nontrivial A] (u : A) :
    quad u ≠ 0 := by
  intro h
  have H := quad_degree u
  rw [h, Polynomial.natDegree_zero] at H
  omega

private lemma univariate_quartic {j : Fin 4} (hj : 0 ≠ j) :
    univariate (restrict {0} (pairQuartic 0 j)) = quad common * quad (extra j) := by
  rw [restrict_quartic_single hj]
  simp [quad, common, extra, univariate_c, univariate_a, univariate_b]

private lemma quartic_ne_zero : pairQuartic 0 1 ≠ 0 := by
  intro h
  have H := univariate_quartic (j := 1) (by decide)
  rw [h, map_zero, map_zero] at H
  exact mul_ne_zero (quad_ne_zero _) (quad_ne_zero _) H.symm

private lemma extra_ne {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    extra j ≠ extra k := by
  intro heq
  have H (i : Fin 4) :
      univariate (aTerm 0 i * bTerm i) = Polynomial.C (extra i) := by
    simp [extra, univariate_a, univariate_b]
  have he := univariate.injective ((H j).trans ((congrArg Polynomial.C heq).trans (H k).symm))
  let f (k : Fin 4) : Var → ℝ
    | .inl _ => 0
    | .inr none => 0
    | .inr (some i) => if i = 0 ∨ i = k then 0 else 1
  have J := congrArg (eval (f k)) he
  fin_cases j <;> fin_cases k <;> try contradiction
  all_goals
    first
    | exact (hj rfl).elim
    | exact (hk rfl).elim
    | exact (hjk rfl).elim
    | simp (disch := decide) only [aTerm, bTerm, cTerm, S, R, map_mul, map_sub,
        map_add, map_ofNat, eval_X, Fin.sum_univ_four, f, if_pos, if_neg] at J
      norm_num at J

private lemma quad_coeff_two {A : Type*} [Ring A] (u : A) :
    (quad u).coeff 2 = 1 := by
  simp [quad, Polynomial.coeff_X_pow]

private lemma quad_coeff_zero {A : Type*} [Ring A] (u : A) :
    (quad u).coeff 0 = -u := by
  simp [quad, Polynomial.coeff_X_pow]

-- A second quadratic factor forces the cofactor to be a scalar multiple of it.
private lemma quad_cofactor {A : Type*} [CommRing A] [IsDomain A]
    {u v : A} (huv : u ≠ v) {f : Polynomial A} (hf : f.natDegree ≤ 2)
    (hd : quad v ∣ quad u * f) :
    f = Polynomial.C (f.coeff 2) * quad v := by
  by_cases hf0 : f = 0
  · simp [hf0]
  have hC : Polynomial.C (v - u) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr huv.symm)
  have he : quad u * f - quad v * f = Polynomial.C (v - u) * f := by
    rw [← sub_mul, quad, quad, map_sub]
    ring
  obtain ⟨z, hz⟩ : quad v ∣ Polynomial.C (v - u) * f :=
    he ▸ dvd_sub hd (dvd_mul_right _ _)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hz
    exact mul_ne_zero hC hf0 hz
  have hdeg := congrArg Polynomial.natDegree hz
  rw [Polynomial.natDegree_mul hC hf0, Polynomial.natDegree_C, zero_add,
    Polynomial.natDegree_mul (quad_ne_zero _) hz0, quad_degree] at hdeg
  have hzC := Polynomial.eq_C_of_natDegree_le_zero (p := z) (by omega)
  rw [hzC, mul_comm (quad v)] at hz
  have hc := congrArg (fun p : Polynomial A => p.coeff 2) hz
  simp only [Polynomial.coeff_C_mul, quad_coeff_two, mul_one] at hc
  apply mul_left_cancel₀ hC
  rw [hz, ← hc, map_mul, mul_assoc]

private lemma three_quads {A : Type*} [CommRing A] [IsDomain A]
    {u v w : A} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {f : Polynomial A} (hf : f.natDegree ≤ 2)
    (hv : quad v ∣ quad u * f) (hw : quad w ∣ quad u * f) : f = 0 := by
  have H := (quad_cofactor huv hf hv).symm.trans (quad_cofactor huw hf hw)
  have J := congrArg (fun p : Polynomial A => p.coeff 0) H
  simp only [Polynomial.coeff_C_mul, quad_coeff_zero] at J
  have hf2 : f.coeff 2 = 0 := by
    by_contra hn
    exact hvw (neg_injective (mul_left_cancel₀ hn J))
  rw [quad_cofactor huv hf hv, hf2, map_zero, zero_mul]

private lemma restrict_singleton_eq {p : Poly} {h : Poly}
    (hp : restrict {0, 1} p = pairQuartic 0 1 * h)
    {i : Fin 4} (hi : i ∈ ({0, 1} : Finset (Fin 4))) :
    restrict {i} p = restrict {i} (pairQuartic 0 1) * restrict {i} h := by
  have H := congrArg (restrict {i}) hp
  rwa [restrict_of_subset (Finset.singleton_subset_iff.mpr hi), map_mul] at H

private lemma vanish_singleton_zero {p h : Poly} (hp : Invariant p)
    (he : restrict {0, 1} p = pairQuartic 0 1 * h)
    (hd : (univariate (restrict {0} h)).natDegree ≤ 2) :
    restrict {0} h = 0 := by
  have h0 := restrict_singleton_eq he (i := 0) (by decide)
  have relate (σ : Equiv.Perm (Fin 4)) (hσ : ∀ i, σ i ∈ ({0} : Finset (Fin 4)) ↔ i ∈
      ({0} : Finset (Fin 4))) (hσ0 : σ 0 = 0) (j : Fin 4) (hσ1 : σ 1 = j) :
      restrict {0} p =
        restrict {0} (pairQuartic 0 j) * restrict {0} (rename (permVar σ) h) := by
    have H := congrArg (rename (permVar σ)) h0
    rw [← restrict_rename σ hσ, hp σ, map_mul, ← restrict_rename σ hσ,
      ← restrict_rename σ hσ, rename_quartic, hσ0, hσ1] at H
    exact H
  have h2 := relate (Equiv.swap 1 2) (by decide) (by decide) 2 (by decide)
  have h3 := relate (Equiv.swap 1 3) (by decide) (by decide) 3 (by decide)
  have H0 := congrArg univariate h0
  have H2 := congrArg univariate h2
  have H3 := congrArg univariate h3
  rw [map_mul, univariate_quartic (by decide)] at H0 H2 H3
  have hdvd (j : Fin 4) (Hj : univariate (restrict {0} p) = (quad common * quad (extra j)) *
      univariate (restrict {0} (rename (permVar (Equiv.swap 1 j)) h))) :
      quad (extra j) ∣ quad (extra 1) * univariate (restrict {0} h) := by
    refine ⟨univariate (restrict {0} (rename (permVar (Equiv.swap 1 j)) h)),
      mul_left_cancel₀ (quad_ne_zero common) ?_⟩
    simpa only [mul_assoc] using H0.symm.trans Hj
  have Hz := three_quads (extra_ne (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 2))
    (extra_ne (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 3))
    (extra_ne (by decide) (by decide) (by decide : (2 : Fin 4) ≠ 3))
    hd (hdvd 2 H2) (hdvd 3 H3)
  exact univariate.injective (Hz.trans (map_zero univariate).symm)

private lemma vanish_singleton_one {p h : Poly} (hp : Invariant p)
    (he : restrict {0, 1} p = pairQuartic 0 1 * h) (h0 : restrict {0} h = 0) :
    restrict {1} h = 0 := by
  have hperm : ∀ i : Fin 4, Equiv.swap 0 1 i ∈ ({1} : Finset (Fin 4)) ↔
      i ∈ ({0} : Finset (Fin 4)) := by decide
  have H0 := restrict_singleton_eq he (i := 0) (by decide)
  have H1 := restrict_singleton_eq he (i := 1) (by decide)
  rw [h0, mul_zero] at H0
  have Hz := restrict_rename (Equiv.swap 0 1) hperm p
  rw [hp _, H0, map_zero, H1] at Hz
  have hq : restrict {1} (pairQuartic 0 1) ≠ 0 := by
    have H := restrict_rename (Equiv.swap 0 1) hperm (pairQuartic 0 1)
    rw [rename_quartic, show Equiv.swap 0 1 (0 : Fin 4) = 1 by decide,
      show Equiv.swap 0 1 (1 : Fin 4) = 0 by decide, ← quartic_comm 0 1] at H
    rw [H]
    apply (rename_eq_zero_iff_of_injective _ (permVar_injective _)).not.mpr
    intro heq
    have J := univariate_quartic (j := 1) (by decide)
    rw [heq, map_zero] at J
    exact mul_ne_zero (quad_ne_zero _) (quad_ne_zero _) J.symm
  exact (mul_eq_zero.mp Hz).resolve_left hq

private def fits (A : Finset (Fin 4)) (m : Var →₀ ℕ) : Prop :=
  ∀ i : Fin 4, i ∉ A → m (.inl i) = 0

open scoped Classical in
private lemma restrict_monomial (A : Finset (Fin 4)) (m : Var →₀ ℕ) (r : ℝ) :
    restrict A (monomial m r) = if fits A m then monomial m r else 0 := by
  split_ifs with h
  · trans aeval X (monomial m r : Poly)
    swap
    · exact aeval_X_left_apply _
    rw [restrict, aeval_monomial, aeval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    rintro (i | j) _
    · by_cases hi : i ∈ A <;> simp [hi, D, h i]
    · rfl
  · obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨hi, hm⟩ := Classical.not_imp.mp hi
    rw [restrict, aeval_monomial, Finsupp.prod,
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hm), mul_zero]
    simp [hi, zero_pow hm]

open scoped Classical in
private lemma restrict_coeff (A : Finset (Fin 4)) (p : Poly) (m : Var →₀ ℕ) :
    coeff m (restrict A p) = if fits A m then coeff m p else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial n r =>
    rw [restrict_monomial]
    by_cases h : n = m
    · subst n
      by_cases hm : fits A m <;> simp [hm]
    · by_cases hn : fits A n <;> by_cases hm : fits A m <;> simp [hn, hm, coeff_monomial, h]
  | add p q hp hq =>
    by_cases hm : fits A m <;> simp [hm, hp, hq]

private lemma cofactor_exponents {h : Poly} (hpair : restrict {0, 1} h = h)
    (hzero : restrict {0} h = 0) (hone : restrict {1} h = 0)
    {m : Var →₀ ℕ} (hm : m ∈ h.support) :
    m (.inl 0) ≠ 0 ∧ m (.inl 1) ≠ 0 := by
  classical
  have hc := mem_support_iff.mp hm
  have hfit : fits {0, 1} m := by
    by_contra hn
    have H := restrict_coeff {0, 1} h m
    rw [hpair, if_neg hn] at H
    exact hc H
  have missing {i j : Fin 4} (hij : ({i, j} : Finset (Fin 4)) = {0, 1})
      (hz : restrict {j} h = 0) (hi : m (.inl i) = 0) : False := by
    have hj : fits {j} m := by
      intro k hk
      by_cases hki : k = i
      · simpa [hki] using hi
      · apply hfit k
        rw [← hij]
        simpa [hki] using hk
    have H := restrict_coeff {j} h m
    rw [hz, coeff_zero, if_pos hj] at H
    exact hc H.symm
  exact ⟨missing (by decide : ({0, 1} : Finset (Fin 4)) = {0, 1}) hone,
    missing (by decide : ({1, 0} : Finset (Fin 4)) = {0, 1}) hzero⟩

private lemma cofactor_dvd {h : Poly}
    (hm : ∀ m ∈ h.support, m (.inl 0) ≠ 0 ∧ m (.inl 1) ≠ 0) :
    D 0 * D 1 ∣ h := by
  conv_rhs => rw [h.as_sum]
  apply Finset.dvd_sum
  intro m hms
  obtain ⟨h0, h1⟩ := hm m hms
  let e : Var →₀ ℕ := Finsupp.single (.inl 0) 1 + Finsupp.single (.inl 1) 1
  have he : e ≤ m := by
    intro v
    change Finsupp.single (Sum.inl (0 : Fin 4)) 1 v +
      Finsupp.single (Sum.inl (1 : Fin 4)) 1 v ≤ m v
    rcases v with i | j
    · by_cases hi : i = 0
      · subst i
        simpa using Nat.one_le_iff_ne_zero.mpr h0
      · by_cases hj : i = 1
        · subst i
          simpa using Nat.one_le_iff_ne_zero.mpr h1
        · simp [Finsupp.single_eq_of_ne, hi, hj]
    · simp [Finsupp.single_eq_of_ne]
  refine ⟨monomial (m - e) (coeff m h), ?_⟩
  have He : D 0 * D 1 = monomial e 1 := by
    simp [D, X, e, monomial_mul]
  rw [He, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le he]

private lemma admissible_of_small_degree {p : Poly} {n : ℕ} (hn : n ≤ 6)
    (hp : Admissible n p) :
    n = 6 ∧ ∃ a : ℝ, a ≠ 0 ∧ project p = C a * (D 0 * D 1 * pairQuartic 0 1) := by
  obtain ⟨hp, hinv, hp0, h, hh⟩ := hp
  rw [project_eq] at hp0 hh ⊢
  have hh0 : h ≠ 0 := by
    intro hz
    exact hp0 (by rw [hh, hz, mul_zero])
  have hq : restrict {0, 1} (pairQuartic 0 1) = pairQuartic 0 1 :=
    restrict_quartic (by decide) (by decide)
  have hfixed : restrict {0, 1} h = h := by
    have H := congrArg (restrict {0, 1}) hh
    rw [restrict_of_subset (Finset.Subset.rfl), map_mul, hq, hh] at H
    exact mul_left_cancel₀ quartic_ne_zero H.symm
  have hdeg := congrArg totalDegree hh
  rw [(restrict_homogeneous hp _).totalDegree hp0,
    totalDegree_mul_of_isDomain quartic_ne_zero hh0,
    (quartic_homogeneous 0 1).totalDegree quartic_ne_zero] at hdeg
  have h2 : (univariate (restrict {0} h)).natDegree ≤ 2 := by
    have hm : (restrict {0} h).totalDegree ≤ h.totalDegree := by
      classical
      unfold totalDegree
      apply Finset.sup_mono
      intro m hm
      rw [mem_support_iff, restrict_coeff] at hm
      split_ifs at hm
      · exact mem_support_iff.mpr hm
      · exact (hm rfl).elim
    exact (univariate_degree_le _).trans (hm.trans (by omega))
  have hz0 := vanish_singleton_zero hinv hh h2
  have hz1 := vanish_singleton_one hinv hh hz0
  obtain ⟨g, hg⟩ := cofactor_dvd (fun _ => cofactor_exponents hfixed hz0 hz1)
  have hg0 : g ≠ 0 := by
    intro hz
    exact hh0 (by rw [hg, hz, mul_zero])
  have hD (i : Fin 4) : (D i).IsHomogeneous 1 := isHomogeneous_X ℝ _
  have hD0 (i : Fin 4) : D i ≠ 0 := X_ne_zero _
  have hpD := mul_ne_zero (hD0 0) (hD0 1)
  rw [hg, totalDegree_mul_of_isDomain hpD hg0, ((hD 0).mul (hD 1)).totalDegree hpD] at hdeg
  have hgC := (totalDegree_eq_zero_iff_eq_C (p := g)).mp (by omega)
  refine ⟨by omega, coeff 0 g, C_ne_zero.mp (hgC ▸ hg0), ?_⟩
  conv_lhs => rw [hh, hg, hgC]
  ring

private lemma particular_homogeneous : particular.IsHomogeneous 6 := by
  unfold particular
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  split_ifs
  · exact isHomogeneous_zero _ ℝ _
  · exact ((isHomogeneous_X ℝ (Sum.inl i : Var)).mul
      (isHomogeneous_X ℝ (Sum.inl j : Var))).mul (quartic_homogeneous i j)

private lemma particular_invariant : Invariant particular := by
  intro σ
  let f (i j : Fin 4) : Poly :=
    if i = j then 0 else D i * D j * pairQuartic i j
  have hf (i j : Fin 4) : rename (permVar σ) (f i j) = f (σ i) (σ j) := by
    by_cases h : i = j <;> simp [f, h]
  change rename (permVar σ) (C (1 / 2 : ℝ) * ∑ i, ∑ j, f i j) = _
  unfold particular
  simp only [map_mul, algHom_C, map_sum, hf]
  congr 1
  calc
    (∑ i, ∑ j, f (σ i) (σ j)) = ∑ i, ∑ j, f (σ i) j :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (f (σ i))
    _ = ∑ i, ∑ j, f i j := Equiv.sum_comp σ (fun i => ∑ j, f i j)

private lemma project_particular : project particular = D 0 * D 1 * pairQuartic 0 1 := by
  rw [project_eq]
  unfold particular
  simp (disch := decide) only [map_mul, map_add, algHom_C, algebraMap_eq,
    Fin.sum_univ_four, if_pos, if_neg, restrict_D, zero_mul, mul_zero, zero_add, add_zero]
  have hq : restrict {0, 1} (pairQuartic 0 1) = pairQuartic 0 1 :=
    restrict_quartic (by decide) (by decide)
  rw [← quartic_comm 0 1, hq]
  have hhalf : C (1 / 2 : ℝ) * (1 + 1 : Poly) = 1 := by
    rw [← map_one (C : ℝ →+* Poly), ← map_add, ← map_mul]
    norm_num
  calc
    _ = (C (1 / 2 : ℝ) * (1 + 1 : Poly)) * (D 0 * D 1 * pairQuartic 0 1) := by ring
    _ = _ := by rw [hhalf, one_mul]

private lemma kernel_iff {p : Poly} (hp : Invariant p) :
    project p = 0 ↔ ThreeIndexTerms p := by
  classical
  rw [project_eq]
  let T : Finset (Fin 4) := {0, 1}
  have hT : T.card = 2 := by decide
  change restrict T p = 0 ↔ _
  constructor
  · intro hz m hm
    let A : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 => 0 < m (Sum.inl i)
    change 3 ≤ A.card
    by_contra! hsmall
    obtain ⟨B, hBT, hB⟩ :=
      Finset.exists_subset_card_eq (s := T) (n := A.card) (by omega)
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq A B hB.symm
    have hσin : ∀ i ∈ A, σ i ∈ T := fun i hi =>
      hBT (hσ ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    have hinj := permVar_injective σ
    let m' := m.mapDomain (permVar σ)
    have hfit : fits T m' := by
      intro i hi
      have He : permVar σ (Sum.inl (σ.symm i)) = Sum.inl i := by simp [permVar]
      change m.mapDomain (permVar σ) (Sum.inl i) = 0
      rw [← He, Finsupp.mapDomain_apply hinj]
      by_contra hn
      have hmem : σ.symm i ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩
      exact hi (by simpa using hσin (σ.symm i) hmem)
    have HC := coeff_rename_mapDomain (permVar σ) hinj p m
    change coeff m' (rename (permVar σ) p) = coeff m p at HC
    rw [hp σ] at HC
    have HZ := restrict_coeff T p m'
    rw [hz, coeff_zero, if_pos hfit, HC] at HZ
    exact (mem_support_iff.mp hm) HZ.symm
  · intro hp3
    ext m
    rw [coeff_zero, restrict_coeff]
    split_ifs with hfit
    · by_contra hm
      have hcard := hp3 m (mem_support_iff.mpr hm)
      have hsub : (Finset.univ.filter fun i : Fin 4 => 0 < m (Sum.inl i)) ⊆ T := by
        intro i hi
        by_contra hn
        have hpos := (Finset.mem_filter.mp hi).2
        simp [hfit i hn] at hpos
      have hle := Finset.card_le_card hsub
      omega
    · rfl

private lemma scaled_particular_admissible (a : ℝ) (ha : a ≠ 0) (k : Poly)
    (hk : k.IsHomogeneous 6) (hi : Invariant k) (h3 : ThreeIndexTerms k) :
    Admissible 6 (C a * particular + k) := by
  refine ⟨(particular_homogeneous.C_mul a).add hk, ?_, ?_⟩
  · intro σ
    simp [algHom_C, particular_invariant σ, hi σ]
  have hpr : project (C a * particular + k) =
      pairQuartic 0 1 * (C a * (D 0 * D 1)) := by
    rw [map_add, map_mul, algHom_C, algebraMap_eq, project_particular, (kernel_iff hi).mpr h3, add_zero]
    ring
  rw [hpr]
  exact ⟨mul_ne_zero quartic_ne_zero
    (mul_ne_zero (C_ne_zero.mpr ha) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))),
    dvd_mul_right _ _⟩

private lemma particular_admissible : Admissible 6 particular := by
  simpa using scaled_particular_admissible 1 one_ne_zero 0 (isHomogeneous_zero _ ℝ _)
    (fun σ => map_zero (rename (permVar σ))) (by simp [ThreeIndexTerms])

private lemma solution_aux : type_of% @OMA.S_mo_175804.main := by
  constructor
  · refine ⟨⟨particular, particular_admissible⟩, ?_⟩
    rintro n ⟨p, hp⟩
    by_contra! h
    exact (Nat.ne_of_lt h) (admissible_of_small_degree h.le hp).1
  · intro p
    constructor
    · intro hp
      obtain ⟨_, a, ha, he⟩ := admissible_of_small_degree le_rfl hp
      let k := p - C a * particular
      have hk : k.IsHomogeneous 6 := hp.1.sub (particular_homogeneous.C_mul a)
      have hi : Invariant k := by
        intro σ
        simp [k, algHom_C, hp.2.1 σ, particular_invariant σ]
      have h3 : ThreeIndexTerms k := (kernel_iff hi).mp (by
        rw [show k = p - C a * particular from rfl, map_sub, map_mul, algHom_C,
          algebraMap_eq, project_particular, he, sub_self])
      exact ⟨a, k, ha, hk, hi, h3, by dsimp [k]; ring⟩
    · rintro ⟨a, k, ha, hk, hi, h3, rfl⟩
      exact scaled_particular_admissible a ha k hk hi h3

end OMA.Mo175804Proof

theorem OMA.solution : type_of% @OMA.S_mo_175804.main :=
  OMA.Mo175804Proof.solution_aux
