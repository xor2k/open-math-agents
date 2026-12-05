import OMAStatements.S_mo_260679
open OMA.S_mo_260679
open MvPolynomial Matrix

universe u

variable {K : Type u} [Field K]

noncomputable def moCubic (K : Type u) [Field K] (i : Fin 4) : MvPolynomial (Fin 2) K :=
  X0 K ^ (i : ℕ) * X1 K ^ (3 - (i : ℕ))

lemma moCubic_hom (i : Fin 4) : (moCubic K i).IsHomogeneous 3 := by
  have h := ((isHomogeneous_X K (0 : Fin 2)).pow (i : ℕ)).mul
    ((isHomogeneous_X K (1 : Fin 2)).pow (3 - (i : ℕ)))
  have hn : (i : ℕ) + (3 - (i : ℕ)) = 3 := by omega
  simpa [moCubic, hn] using h

lemma moCubic_span (f : MvPolynomial (Fin 2) K) (hf : f.IsHomogeneous 3) :
    ∃ c : Fin 4 → K, f = ∑ i, c i • moCubic K i := by
  classical
  have aux (d : Fin 2 →₀ ℕ) (hd : d ∈ f.support) :
      ∃ i : Fin 4, monomial d (coeff d f) = coeff d f • moCubic K i := by
    have hh := hf (mem_support_iff.mp hd)
    change Finsupp.linearCombination ℕ (1 : Fin 2 → ℕ) d = 3 at hh
    simp only [Finsupp.linearCombination_apply, Pi.one_apply, smul_eq_mul, mul_one] at hh
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hh
    let i : Fin 4 := ⟨d 0, by omega⟩
    refine ⟨i, ?_⟩
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, smul_eq_C_mul]
    have h1 : 3 - d 0 = d 1 := by omega
    simp [moCubic, i, h1]
  let idx : f.support → Fin 4 := fun d => Classical.choose (aux d d.property)
  let c : Fin 4 → K := fun i =>
    ∑ d ∈ f.support.attach.filter (fun d => idx d = i), coeff d.val f
  refine ⟨c, ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [← Finset.sum_attach]
  simp only [c, Finset.sum_smul]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_ite_eq _ _]
  simpa [idx] using Classical.choose_spec (aux d d.property)

abbrev moRing (K : Type u) [Field K] := MonoidAlgebra K (GL (Fin 2) K)

abbrev moModule (K : Type u) [Field K] := (weylRep K 3 0).asModule

noncomputable def moPoly (S : Submodule (moRing K) (moModule K)) : Submodule K (MvPolynomial (Fin 2) K) :=
  (S.restrictScalars K).map
    ((homogeneousSubmodule (Fin 2) K 3).subtype.comp (weylRep K 3 0).asModuleEquiv.toLinearMap)

lemma moPoly_action (S : Submodule (moRing K) (moModule K)) (g : GL (Fin 2) K)
    {f : MvPolynomial (Fin 2) K} (hf : f ∈ moPoly S) :
    aeval (subst K g) f ∈ moPoly S := by
  obtain ⟨x, hx, rfl⟩ := hf
  refine ⟨MonoidAlgebra.single g (1 : K) • x, S.smul_mem _ hx, ?_⟩
  rw [Representation.single_smul, one_smul]
  change ((weylRep K 3 0 g ((weylRep K 3 0).asModuleEquiv x) : SymPow K 3) :
    MvPolynomial (Fin 2) K) = aeval (subst K g) ((weylRep K 3 0).asModuleEquiv x).val
  simp [weylRep, detScalar, symPowRep, symPowAct, LinearMap.coe_restrict_apply]

lemma moSeparate {V : Type u} [AddCommGroup V] [Module K V]
    {F : V →ₗ[K] V} {S : Submodule K V} (hF : ∀ x ∈ S, F x ∈ S)
    {w : Fin 4 → K} (hw : Function.Injective w) (i : Fin 4) :
    ∀ (s : Finset (Fin 4)), i ∉ s → ∀ (v : Fin 4 → V),
    (∀ j, F (v j) = w j • v j) →
    v i + ∑ j ∈ s, v j ∈ S → v i ∈ S := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hi v hv h
    let D : V →ₗ[K] V := F - w a • LinearMap.id
    have dapply (j : Fin 4) : D (v j) = (w j - w a) • v j := by
      simp [D, hv, sub_smul]
    have hd : D (v i + ∑ j ∈ insert a s, v j) ∈ S :=
      S.sub_mem (hF _ h) (S.smul_mem _ h)
    rw [map_add, map_sum, Finset.sum_insert ha, dapply a, sub_self, zero_smul, zero_add] at hd
    have hdi : D (v i) ∈ S :=
      ih (fun h => hi (Finset.mem_insert_of_mem h)) (fun j => D (v j))
        (fun j => by rw [dapply, map_smul, hv, smul_comm (w j - w a) (w j)]) hd
    rw [dapply] at hdi
    have hn : w i - w a ≠ 0 := sub_ne_zero.mpr (fun he => hi (by simp [hw he]))
    simpa [smul_smul, inv_mul_cancel₀ hn] using S.smul_mem (w i - w a)⁻¹ hdi

lemma moScalar [CharP K 2] [IsAlgClosed K] :
    ∃ t : K, t ≠ 0 ∧ Function.Injective (fun i : Fin 4 => t ^ (i : ℕ)) := by
  let f : Polynomial K := Polynomial.X ^ 3 + Polynomial.X + 1
  have hd : f.natDegree = 3 := by
    change (Polynomial.X ^ 3 + Polynomial.X + (1 : Polynomial K)).natDegree = 3
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hd' : f.degree ≠ 0 := by
    intro h
    have h' := Polynomial.natDegree_eq_of_degree_eq_some h
    exact (by decide : (0 : ℕ) ≠ 3) (h'.symm.trans hd)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root f hd'
  have ht' : t ^ 3 + t + 1 = 0 := by
    simpa [f, Polynomial.IsRoot] using ht
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at ht'
  have ht1 : t ^ 1 ≠ 1 := by
    simp only [pow_one]
    intro h
    rw [h] at ht'
    norm_num at ht'
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination ht' - h2
  have ht2 : t ^ 2 ≠ 1 := by
    intro h
    have e : t ^ 3 = t := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, h, one_mul, pow_one]
    rw [e] at ht'
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination ht' - t * h2
  have ht3 : t ^ 3 ≠ 1 := by
    intro h
    rw [h] at ht'
    apply ht0
    linear_combination ht' - h2
  refine ⟨t, ht0, ?_⟩
  have less (a b : Fin 4) (hab : a < b) (he : t ^ (a : ℕ) = t ^ (b : ℕ)) : False := by
    have he' : (a : ℕ) + ((b : ℕ) - a) = (b : ℕ) := by omega
    rw [← he', pow_add] at he
    have hh : t ^ ((b : ℕ) - a) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero _ ht0)
      rw [← he, mul_one]
    have hn : (b : ℕ) - a = 1 ∨ (b : ℕ) - a = 2 ∨ (b : ℕ) - a = 3 := by omega
    rcases hn with h | h | h
    · exact ht1 (h ▸ hh)
    · exact ht2 (h ▸ hh)
    · exact ht3 (h ▸ hh)
  intro a b he
  rcases lt_trichotomy a b with h | h | h
  · exact (less a b h he).elim
  · exact h
  · exact (less b a h he.symm).elim

noncomputable def moGL (a b c d : K) (h : a * d - b * c ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by simpa [Matrix.det_fin_two] using h)

lemma moGL_zero (a b c d : K) (h : a * d - b * c ≠ 0) :
    subst K (moGL a b c d h) 0 = C a * X0 K + C c * X1 K := by
  rw [subst_zero]
  rfl

lemma moGL_one (a b c d : K) (h : a * d - b * c ≠ 0) :
    subst K (moGL a b c d h) 1 = C b * X0 K + C d * X1 K := by
  rw [subst_one]
  rfl

lemma moTorus (t : K) (ht : t ≠ 0) (i : Fin 4) :
    aeval (subst K (moGL t 0 0 1 (by simpa using ht))) (moCubic K i) =
      t ^ (i : ℕ) • moCubic K i := by
  simp only [moCubic, map_mul, map_pow, aeval_X, moGL_zero, moGL_one,
    map_zero, map_one, zero_mul, one_mul, add_zero, zero_add, smul_eq_C_mul, mul_pow]
  rw [mul_assoc]

lemma moComponents (S : Submodule (moRing K) (moModule K)) (t : K) (ht : t ≠ 0)
    (hi : Function.Injective (fun i : Fin 4 => t ^ (i : ℕ)))
    (c : Fin 4 → K) (h : ∑ i, c i • moCubic K i ∈ moPoly S) :
    ∀ i, c i • moCubic K i ∈ moPoly S := by
  classical
  intro i
  let F : MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K := (aeval (subst K (moGL t 0 0 1 (by simpa using ht)))).toLinearMap
  have hf (x : MvPolynomial (Fin 2) K) (hx : x ∈ moPoly S) : F x ∈ moPoly S :=
    moPoly_action S _ hx
  apply moSeparate (F := F) hf hi i (Finset.univ.erase i) (by simp) (fun j => c j • moCubic K j)
  · intro j
    rw [map_smul]
    change c j • aeval (subst K (moGL t 0 0 1 (by simpa using ht))) (moCubic K j) =
      t ^ (j : ℕ) • (c j • moCubic K j)
    rw [moTorus t ht, smul_comm]
  · rwa [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

lemma moSquare [CharP K 2] (x y : MvPolynomial (Fin 2) K) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h : (2 : MvPolynomial (Fin 2) K) = 0 := by
    calc
      (2 : MvPolynomial (Fin 2) K) = C (2 : K) :=
        (map_ofNat (C : K →+* MvPolynomial (Fin 2) K) 2).symm
      _ = 0 := by rw [h2, map_zero]
  linear_combination x * y * h

lemma moTopMonomial [CharP K 2] (S : Submodule (moRing K) (moModule K))
    (i : Fin 4) (h : moCubic K i ∈ moPoly S) : moCubic K 3 ∈ moPoly S := by
  let U : GL (Fin 2) K := moGL 1 1 0 1 (by simp)
  have he (f : MvPolynomial (Fin 2) K) (hf : f ∈ moPoly S) :
      aeval (subst K U) f ∈ moPoly S := moPoly_action S U hf
  fin_cases i
  · change moCubic K 0 ∈ moPoly S at h
    let W : GL (Fin 2) K := moGL 0 1 1 0 (by simp)
    have hh := moPoly_action S W h
    have ha : aeval (subst K W) (moCubic K 0) = moCubic K 3 := by
      norm_num [moCubic, W, moGL_zero, moGL_one]
    rw [ha] at hh
    exact hh
  · change moCubic K 1 ∈ moPoly S at h
    have hh := he _ h
    have ha : aeval (subst K U) (moCubic K 1) = moCubic K 3 + moCubic K 1 := by
      norm_num [moCubic, U, moGL_zero, moGL_one, moSquare]
      ring
    rw [ha] at hh
    simpa using (moPoly S).sub_mem hh h
  · change moCubic K 2 ∈ moPoly S at h
    have hh := he _ h
    have ha : aeval (subst K U) (moCubic K 2) = moCubic K 3 + moCubic K 2 := by
      norm_num [moCubic, U, moGL_zero, moGL_one]
      ring
    rw [ha] at hh
    simpa using (moPoly S).sub_mem hh h
  · exact h

lemma moAllMonomials [CharP K 2] (S : Submodule (moRing K) (moModule K))
    (t : K) (ht : t ≠ 0) (hi : Function.Injective (fun i : Fin 4 => t ^ (i : ℕ)))
    (h : moCubic K 3 ∈ moPoly S) (i : Fin 4) : moCubic K i ∈ moPoly S := by
  let L : GL (Fin 2) K := moGL 1 0 1 1 (by simp)
  have hh := moPoly_action S L h
  have ha : aeval (subst K L) (moCubic K 3) = ∑ i : Fin 4, (1 : K) • moCubic K i := by
    norm_num [moCubic, L, moGL_zero, moGL_one, Fin.sum_univ_succ]
    rw [pow_succ _ 2, moSquare]
    ring
  rw [ha] at hh
  simpa using moComponents S t ht hi (fun _ => 1) hh i

lemma moCubic_simple [CharP K 2] [IsAlgClosed K] :
    IsSimpleModule (moRing K) (moModule K) := by
  classical
  let e := (weylRep K 3 0).asModuleEquiv
  let m : moModule K := e.symm ⟨moCubic K 3, (mem_homogeneousSubmodule _ _).mpr (moCubic_hom 3)⟩
  have hm : m ≠ 0 := by
    intro h
    have he := congrArg (fun x : moModule K => (e x).val) h
    change (e (e.symm _)).val = (e 0).val at he
    rw [LinearEquiv.apply_symm_apply, map_zero] at he
    have hn : (X0 K) ^ 3 ≠ 0 := pow_ne_zero _ (X_ne_zero _)
    apply hn
    simpa [moCubic] using he
  letI : Nontrivial (moModule K) := nontrivial_of_ne m 0 hm
  obtain ⟨t, ht, hi⟩ := moScalar (K := K)
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.mk
  intro S
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ S, x ≠ 0 := by
    by_contra! h
    exact hS ((Submodule.eq_bot_iff S).mpr h)
  let f : MvPolynomial (Fin 2) K := (e x).val
  have hf : f ∈ moPoly S := ⟨x, hx, rfl⟩
  have hf0 : f ≠ 0 := by
    intro h
    apply hx0
    apply e.injective
    apply Subtype.ext
    simpa [f] using h
  obtain ⟨c, hc⟩ := moCubic_span f ((mem_homogeneousSubmodule _ _).mp (e x).property)
  obtain ⟨i, hci⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hn
    exact hf0 (by simp [hc, hn])
  rw [hc] at hf
  have hv := moComponents S t ht hi c hf i
  have hvi : moCubic K i ∈ moPoly S := by
    simpa [smul_smul, inv_mul_cancel₀ hci] using (moPoly S).smul_mem (c i)⁻¹ hv
  have hall := moAllMonomials S t ht hi (moTopMonomial S i hvi)
  apply Submodule.eq_top_iff'.mpr
  intro y
  let g : MvPolynomial (Fin 2) K := (e y).val
  obtain ⟨d, hd⟩ := moCubic_span g ((mem_homogeneousSubmodule _ _).mp (e y).property)
  have hg : g ∈ moPoly S := by
    rw [hd]
    exact (moPoly S).sum_mem (fun j _ => (moPoly S).smul_mem (d j) (hall j))
  obtain ⟨z, hz, hez⟩ := hg
  have hey : z = y := e.injective (Subtype.ext hez)
  exact hey ▸ hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260679.main) := by
  intro H
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (H (AlgebraicClosure (ULift (ZMod 2))) 2).2 3 0
  have hh : (3 : ℕ) < 2 := h.mp moCubic_simple
  omega
