import OMAStatements.S_mo_418665
open OMA.S_mo_418665
open MvPolynomial

private noncomputable def quartic {F : Type*} [Field F] (b c : F) :
    MvPolynomial (Fin 3) F :=
  X 0 ^ 4 + C b * X 1 ^ 4 + C c * X 2 ^ 4

private lemma quartic_hom {F : Type*} [Field F] (b c : F) :
    (quartic b c).IsHomogeneous 4 := by
  apply IsHomogeneous.add
  · apply IsHomogeneous.add
    · simpa using (isHomogeneous_X F (0 : Fin 3)).pow 4
    · simpa using (isHomogeneous_C (σ := Fin 3) b).mul
          ((isHomogeneous_X F (1 : Fin 3)).pow 4)
  · simpa using (isHomogeneous_C (σ := Fin 3) c).mul
        ((isHomogeneous_X F (2 : Fin 3)).pow 4)

private lemma quartic_jac {F : Type*} [Field F] [CharZero F] (b c : F)
    (hb : b ≠ 0) (hc : c ≠ 0) (x : Fin 3 → F) (hx : x ≠ 0)
    (hz : coordZeros (Ideal.span {quartic b c}) x) :
    Module.finrank F (jacobianSpan (Ideal.span {quartic b c}) x) + 2 = 3 := by
  classical
  let f := quartic b c
  let v : Fin 3 → F := fun i => eval x (pderiv i f)
  have hf : f ∈ Ideal.span {f} := Ideal.subset_span (by simp)
  have he : eval x f = 0 := hz f hf
  have hspan : jacobianSpan (Ideal.span {f}) x = F ∙ v := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      apply Submodule.mem_span_singleton.mpr
      refine ⟨eval x q, ?_⟩
      funext i
      simp [v, he, mul_comm]
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Submodule.subset_span ⟨f, hf, rfl⟩
  have hv : v ≠ 0 := by
    intro h
    apply hx
    funext i
    have H := congrFun h i
    fin_cases i <;>
      simpa [f, v, quartic, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply,
        hb, hc, mul_assoc] using H
  change Module.finrank F (jacobianSpan (Ideal.span {f}) x) + 2 = 3
  rw [hspan, finrank_span_singleton hv]

private lemma ratFunc_field {K : Type*} [Field K] [Algebra ℂ K]
    (e : RatFunc ℂ ≃ₐ[ℂ] K) : IsComplexCurveFunctionField K := by
  refine ⟨e RatFunc.X, ?_, ?_⟩
  · intro h
    exact RatFunc.transcendental_X ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp h)
  let S := IntermediateField.adjoin ℂ ({e RatFunc.X} : Set K)
  change Module.Finite S K
  have he : S = ⊤ := by
    have H : (⊤ : IntermediateField ℂ (RatFunc ℂ)) ≤ S.comap e.toAlgHom := by
      rw [← RatFunc.adjoin_X]
      apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      obtain rfl : y = RatFunc.X := by simpa using hy
      exact IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    exact H (show y ∈ (⊤ : IntermediateField ℂ (RatFunc ℂ)) by simp)
  rw [he]
  exact Module.Finite.of_surjective (Algebra.linearMap (⊤ : IntermediateField ℂ K)
    K) (fun x => ⟨⟨x, by simp⟩, rfl⟩)

private lemma fin_succ_C {F : Type*} [Field F] {n : ℕ} (a : F) :
    finSuccEquiv F n (C a) = Polynomial.C (C a) := by
  simp [finSuccEquiv_apply]

set_option maxHeartbeats 2000000 in
private lemma quartic_prime {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Ideal.span {quartic b c}).IsPrime := by
  classical
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-c / b) (n := 4) (by decide)
  have hab : b * a ^ 4 + c = 0 := by
    rw [ha]
    field_simp
    ring
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, hc] at hab
  let R := MvPolynomial (Fin 2) F
  let z : MvPolynomial (Fin 1) F := X 0
  let e := finSuccEquiv F 1
  let w : R := C b * X 0 ^ 4 + C c * X 1 ^ 4
  let l : R := e.symm (Polynomial.X - Polynomial.C (C a * z))
  have hl : Prime l := by
    apply (MulEquiv.prime_iff e).mp
    change Prime (e (e.symm _))
    rw [AlgEquiv.apply_symm_apply]
    exact Polynomial.prime_X_sub_C _
  have hew : e w = Polynomial.C (C b) * Polynomial.X ^ 4 +
      Polynomial.C (C c * z ^ 4) := by
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    change finSuccEquiv F 1 (C b * X 0 ^ 4 + C c * X 1 ^ 4) = _
    rw [h1]
    simp only [map_add, map_mul, map_pow, fin_succ_C, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ, z]
  have hev : Polynomial.eval (C a * z) (e w) = 0 := by
    rw [hew]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, ← add_mul, ← map_add, hab, map_zero, zero_mul]
  have hd : l ∣ w := by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev
    refine ⟨e.symm q, e.injective ?_⟩
    rw [map_mul]
    change e w = e (e.symm _) * e (e.symm q)
    simpa only [AlgEquiv.apply_symm_apply] using hq
  have hd2 : ¬ l ^ 2 ∣ w := by
    rintro ⟨q, hq⟩
    have H := congrArg (fun p : R => Polynomial.eval (C a * z)
      (Polynomial.derivative (e p))) hq
    have hleft : Polynomial.eval (C a * z) (Polynomial.derivative (e w)) ≠ 0 := by
      rw [hew]
      have hB : (C b : MvPolynomial (Fin 1) F) ≠ 0 := C_ne_zero.mpr hb
      have hA : (C a * z : MvPolynomial (Fin 1) F) ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr ha0) (by simp [z])
      have h4 : ((4 : ℕ) : MvPolynomial (Fin 1) F) ≠ 0 := by norm_num
      have hprod := mul_ne_zero hB (mul_ne_zero h4 (pow_ne_zero (4-1) hA))
      simpa only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X_pow, zero_mul, zero_add, mul_zero, add_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hprod
    apply hleft
    rw [H]
    simp [l, Polynomial.derivative_mul, Polynomial.derivative_pow]
  let P : Ideal R := Ideal.span {l}
  have hwP : w ∈ P := Ideal.mem_span_singleton.mpr hd
  have hwP2 : w ∉ P ^ 2 := by
    rw [show P = Ideal.span {l} from rfl, Ideal.span_singleton_pow]
    exact fun h => hd2 (Ideal.mem_span_singleton.mp h)
  let e₃ := finSuccEquiv F 2
  have he₃ : e₃ (quartic b c) = Polynomial.X ^ 4 + Polynomial.C w := by
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    change finSuccEquiv F 2 (quartic b c) = _
    unfold quartic
    rw [h1, h2]
    simp only [map_add, map_mul, map_pow, fin_succ_C, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ, w, add_assoc]
  have hm : (Polynomial.X ^ 4 + Polynomial.C w : Polynomial R).Monic :=
    Polynomial.monic_X_pow_add_C w (by decide)
  have hdeg : (Polynomial.X ^ 4 + Polynomial.C w : Polynomial R).degree = 4 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_X_pow_add_C]
    rfl
  have hir : Irreducible (e₃ (quartic b c)) := by
    rw [he₃]
    apply Polynomial.irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime hl.ne_zero).mpr hl) _ _ _ _ hm.isPrimitive
    · rw [hm.leadingCoeff]
      exact (Ideal.ne_top_iff_one P).mp ((Ideal.span_singleton_prime hl.ne_zero).mpr hl).ne_top
    · intro n hn
      have hn4 : n ≠ 4 := by intro h; subst n; simpa [hdeg] using hn
      by_cases hn0 : n = 0
      · subst n
        simpa [Polynomial.coeff_add, Polynomial.coeff_X_pow] using hwP
      · simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, hn0, hn4]
    · simp [hdeg]
    · simpa [Polynomial.coeff_add, Polynomial.coeff_X_pow] using hwP2
  have hp : Prime (quartic b c) := ((MulEquiv.irreducible_iff e₃).mp hir).prime
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

private lemma homogeneous_rank {F : Type*} [Field F] (m : ℕ) :
    2 * Module.finrank F (homogeneousSubmodule (Fin 3) F m) = (m+1)*(m+2) := by
  classical
  let S : Set (Fin 3 →₀ ℕ) := {d | Finsupp.degree d = m}
  let e : Sym (Fin 3) m ≃ S := Sym.equivNatSum (Fin 3) m
  letI : Fintype S := Fintype.ofEquiv _ e
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change 2 * Module.finrank F (AddMonoidAlgebra.supported F F S) = _
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := F) (S := F) S).finrank_eq,
    Module.finrank_eq_card_basis Finsupp.basisSingleOne, ← Fintype.card_congr e,
    Sym.card_sym_eq_multichoose]
  simp only [Fintype.card_fin, Nat.multichoose_eq]
  rw [show 3 + m - 1 = m+2 by omega]
  have hch : (m+2).choose m = (m+2).choose 2 := by
    simpa using (Nat.choose_symm (n := m+2) (k := 2) (by omega))
  rw [hch, Nat.choose_two_right, show m+2-1 = m+1 by omega]
  have hd : 2 ∣ (m+2)*(m+1) := by
    by_cases h : 2 ∣ m+2
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ m+1) _
  rw [Nat.mul_div_cancel' hd, Nat.mul_comm]

private lemma homogeneous_cancel {F : Type*} [Field F] {f q : MvPolynomial (Fin 3) F}
    (hf : f.IsHomogeneous 4) (hf0 : f ≠ 0) {k : ℕ}
    (hp : (f * q).IsHomogeneous (k + 4)) : q.IsHomogeneous k := by
  classical
  let G := homogeneousSubmodule (Fin 3) F
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra
  let u := DirectSum.decompose G q
  have hs : (∑ i ∈ u.support, (u i : MvPolynomial (Fin 3) F)) = q :=
    DirectSum.sum_support_decompose G q
  have hz (j : ℕ) (hj : j ∈ u.support) (hne : j ≠ k) : (u j : MvPolynomial (Fin 3) F) = 0 := by
    have H := homogeneousComponent_of_mem (m := 4 + j) hp
    have hne' : 4 + j ≠ k + 4 := by omega
    rw [if_neg hne', ← hs, Finset.mul_sum, map_sum] at H
    have H' : (∑ i ∈ u.support,
        homogeneousComponent (4+j) (f * (u i : MvPolynomial (Fin 3) F))) =
        f * (u j : MvPolynomial (Fin 3) F) := by
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [homogeneousComponent_of_mem (hf.mul (u j).property), if_pos rfl]
      · intro i hi hij
        rw [homogeneousComponent_of_mem (hf.mul (u i).property)]
        split_ifs with h
        · omega
        · rfl
    rw [H'] at H
    exact (mul_eq_zero.mp H).resolve_left hf0
  change q ∈ G k
  rw [← hs]
  apply Submodule.sum_mem
  intro i hi
  by_cases he : i = k
  · subst i
    exact (u k).property
  · rw [hz i hi he]
    exact Submodule.zero_mem _

private lemma quartic_hilbert {F : Type*} [Field F] (b c : F)
    (hf0 : quartic b c ≠ 0) (m : ℕ) (hm : 4 ≤ m) :
    (hilbertFunction (Ideal.span {quartic b c}) m : ℤ) = 4 * (m : ℤ) + 1 - 3 := by
  classical
  let f := quartic b c
  let G := homogeneousSubmodule (Fin 3) F
  let I : Ideal (MvPolynomial (Fin 3) F) := Ideal.span {f}
  let T := (Ideal.Quotient.mkₐ F I).toLinearMap
  let L := T.comp (G m).subtype
  have hL : L.range = (G m).map T := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  let U : G (m-4) →ₗ[F] G m := {
    toFun := fun q => ⟨f * q.val, by
      have h := (quartic_hom b c).mul q.property
      rwa [show 4 + (m - 4) = m by omega] at h⟩
    map_add' := by intros; apply Subtype.ext; simp [mul_add]
    map_smul' := by intros; apply Subtype.ext; simp [Algebra.mul_smul_comm] }
  have hU (q : G (m-4)) : U q ∈ L.ker := by
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk I (f * q.val) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨q.val, rfl⟩)
  let V : G (m-4) →ₗ[F] L.ker := U.codRestrict L.ker hU
  have hi : Function.Injective V := by
    intro x y he
    have he' : f * x.val = f * y.val := congrArg (fun z : L.ker => z.val.val) he
    exact Subtype.ext (mul_left_cancel₀ hf0 he')
  have hs : Function.Surjective V := by
    intro x
    have h : Ideal.Quotient.mk I x.val.val = 0 := LinearMap.mem_ker.mp x.property
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hq' : (f*q).IsHomogeneous ((m-4)+4) := by
      rw [show (m-4)+4 = m by omega, ← hq]
      exact x.val.property
    exact ⟨⟨q, homogeneous_cancel (quartic_hom b c) hf0 hq'⟩,
      Subtype.ext (Subtype.ext hq.symm)⟩
  have hk := (LinearEquiv.ofBijective V ⟨hi, hs⟩).finrank_eq
  have h₁ := homogeneous_rank (F := F) m
  have h₂ := homogeneous_rank (F := F) (m-4)
  change 2 * Module.finrank F (G m) = _ at h₁
  change 2 * Module.finrank F (G (m-4)) = _ at h₂
  letI : FiniteDimensional F (G m) := FiniteDimensional.of_finrank_pos (by
    have H : 0 < (m+1)*(m+2) := Nat.mul_pos (by omega) (by omega)
    omega)
  have hr := LinearMap.finrank_range_add_finrank_ker L
  rw [← hk, hL] at hr
  change hilbertFunction I m + Module.finrank F (G (m - 4)) = Module.finrank F (G m) at hr
  have he : (m+1)*(m+2) = (m-4+1)*(m-4+2) + 2*(4*m-2) := by
    have hh : m = (m-4)+4 := by omega
    have hh' : 4*m-2 = 4*(m-4)+14 := by omega
    rw [hh']
    conv_lhs => rw [hh]
    ring
  change (hilbertFunction I m : ℤ) = _
  omega

private lemma rat_pow_degree {x : RatFunc ℂ} (hx : x ≠ 0) :
    (x ^ 4).intDegree = 4 * x.intDegree := by
  rw [show (4 : ℕ) = 2+2 by decide, pow_add, RatFunc.intDegree_mul (pow_ne_zero _ hx) (pow_ne_zero _ hx)]
  rw [pow_two, RatFunc.intDegree_mul hx hx]
  ring

private lemma rat_cancel {a b c : RatFunc ℂ} (ha : a ≠ 0) (_hb : b ≠ 0)
    (hc : c ≠ 0) (h : a + b + c = 0) :
    a.intDegree ≤ max b.intDegree c.intDegree := by
  have he : b+c = -a := by linear_combination h
  have hbc : b+c ≠ 0 := by rw [he]; exact neg_ne_zero.mpr ha
  have H : (b+c).intDegree ≤ max b.intDegree c.intDegree := by
    apply RatFunc.intDegree_add_le <;> assumption
  simpa [he, RatFunc.intDegree_neg] using H

private lemma rat_quartic_no_points (x : Fin 3 → RatFunc ℂ)
    (hz : eval x (quartic RatFunc.X (RatFunc.X ^ 2)) = 0) : x = 0 := by
  let a := x 0 ^ 4
  let b := RatFunc.X * x 1 ^ 4
  let c := RatFunc.X ^ 2 * x 2 ^ 4
  have h : a + b + c = 0 := by simpa [a, b, c, quartic] using hz
  have da (ha : a ≠ 0) : a.intDegree = 4 * (x 0).intDegree :=
    rat_pow_degree (by intro h0; simp [a, h0] at ha)
  have db (hb : b ≠ 0) : b.intDegree = 1 + 4 * (x 1).intDegree := by
    have H : x 1 ≠ 0 := by intro h0; simp [b, h0] at hb
    simp [b, RatFunc.intDegree_mul RatFunc.X_ne_zero (pow_ne_zero _ H),
      RatFunc.intDegree_X, rat_pow_degree H]
  have dc (hc : c ≠ 0) : c.intDegree = 2 + 4 * (x 2).intDegree := by
    have H : x 2 ≠ 0 := by intro h0; simp [c, h0] at hc
    rw [show c = RatFunc.X ^ 2 * x 2 ^ 4 by rfl,
      RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ H),
      rat_pow_degree H, pow_two, RatFunc.intDegree_mul RatFunc.X_ne_zero RatFunc.X_ne_zero,
      RatFunc.intDegree_X]
    norm_num
  have pair (u v : RatFunc ℂ) (h : u+v=0) : u.intDegree = v.intDegree := by
    have he : u = -v := eq_neg_of_add_eq_zero_left h
    rw [he, RatFunc.intDegree_neg]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
  · have h0 : x 0 = 0 := by simpa [a] using ha
    have h1 : x 1 = 0 := by simpa [b, RatFunc.X_ne_zero] using hb
    have h2 : x 2 = 0 := by simpa [c, RatFunc.X_ne_zero] using hc
    funext i
    fin_cases i <;> assumption
  · simp [ha, hb, hc] at h
  · simp [ha, hb, hc] at h
  · have H := pair b c (by simpa [ha] using h)
    rw [db hb, dc hc] at H
    omega
  · simp [ha, hb, hc] at h
  · have H := pair a c (by simpa [hb] using h)
    rw [da ha, dc hc] at H
    omega
  · have H := pair a b (by simpa [hc] using h)
    rw [da ha, db hb] at H
    omega
  · have H₁ := rat_cancel ha hb hc h
    have H₂ := rat_cancel hb ha hc (by linear_combination h)
    have H₃ := rat_cancel hc ha hb (by linear_combination h)
    rw [da ha, db hb, dc hc] at H₁ H₂ H₃
    omega

set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418665.main) := by
  intro h
  specialize h (ULift (RatFunc ℂ))
  let K := ULift (RatFunc ℂ)
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  let e : RatFunc ℂ ≃ₐ[ℂ] K := ULift.algEquiv.symm
  let t : K := e RatFunc.X
  have ht : t ≠ 0 := (map_ne_zero e).mpr RatFunc.X_ne_zero
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {quartic t (t ^ 2)}
  let b := algebraMap K (AlgebraicClosure K) t
  let c := algebraMap K (AlgebraicClosure K) (t ^ 2)
  have hb : b ≠ 0 := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr ht
  have hc : c ≠ 0 := (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr (pow_ne_zero _ ht)
  have hbase : baseChangeIdeal I = Ideal.span {quartic b c} := by
    simp [I, Ideal.map_span, quartic, b, c]
  have hhom : homogeneousIdeal I := by
    letI : GradedAlgebra (homogeneousSubmodule (Fin 3) K) := MvPolynomial.gradedAlgebra
    change Ideal.IsHomogeneous (homogeneousSubmodule (Fin 3) K) I
    exact Ideal.homogeneous_span _ _ (by
      intro p hp
      obtain rfl : p = quartic t (t^2) := by simpa using hp
      exact ⟨4, quartic_hom _ _⟩)
  have hprim : (baseChangeIdeal I).IsPrime := by
    rw [hbase]
    exact quartic_prime b c hb hc
  have hf0 : quartic t (t ^ 2) ≠ 0 := by
    intro he
    have H := congrArg (eval (![1, 0, 0] : Fin 3 → K)) he
    simpa [quartic] using H
  obtain ⟨x, hx, hz⟩ := h (ratFunc_field e) 3 I hhom hprim
    (by rw [hbase]; exact fun x hx hz => quartic_jac b c hb hc x hx hz)
    ⟨4, 3, 4, by decide, by decide, fun m hm => quartic_hilbert t (t^2) hf0 m hm⟩
  apply hx
  have H := hz (quartic t (t ^ 2)) (Ideal.subset_span (by simp))
  have HE := congrArg e.symm H
  have he0 : e.symm t = RatFunc.X := e.symm_apply_apply _
  have hx0 : (fun i => e.symm (x i)) = 0 := by
    apply rat_quartic_no_points
    simpa [quartic, he0] using HE
  funext i
  apply e.symm.injective
  simpa using congrFun hx0 i
