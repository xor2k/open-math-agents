import OMAStatements.S_mo_322457

open Polynomial DualNumber

namespace OMA.S_mo_322457.Proof

private lemma eval₂_add_sq_zero {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (p : R[X]) (x y : S) (hy : y * y = 0) :
    p.eval₂ i (x + y) = p.eval₂ i x + y * p.derivative.eval₂ i x := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, derivative_add, hp, hq]
    ring
  | monomial n a hn =>
    have hpow : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
    have hderiv : derivative ((C a * X ^ n) * X) = derivative (C a * X ^ n) * X + C a * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [hpow, eval₂_mul, eval₂_X, hn, hderiv]
    simp only [eval₂_add, eval₂_mul, eval₂_X]
    linear_combination (eval₂ i x (derivative (C a * X ^ n))) * hy

private lemma dualNumber_decomp {K : Type*} [CommRing K] (r : DualNumber K) :
    r = algebraMap K (DualNumber K) r.fst + DualNumber.eps * algebraMap K (DualNumber K) r.snd := by
  have h1 : ∀ a : K, algebraMap K (DualNumber K) a = TrivSqZeroExt.inl a := fun _ => rfl
  rw [h1, h1]
  ext <;> simp

private lemma poly_dualNumber_decomp {K : Type*} [CommRing K] (f : (DualNumber K)[X]) :
    f = (f.map (TrivSqZeroExt.fstHom K K K).toRingHom).map (algebraMap K (DualNumber K)) +
      C (DualNumber.eps : DualNumber K) *
        ∑ i ∈ f.support, C (algebraMap K (DualNumber K) (f.coeff i).snd) * X ^ i := by
  apply Polynomial.ext
  intro n
  simp only [coeff_add, coeff_map, coeff_C_mul, finsetSum_coeff, coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · exact dualNumber_decomp (f.coeff n)
  · have h0 : f.coeff n = 0 := notMem_support_iff.mp hn
    simp [h0]

private lemma eval₂_of_root {R : Type*} [CommRing R] (P g : R[X]) :
    g.eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) = AdjoinRoot.mk P g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]

private lemma ker_reduceModEps {K : Type} [Field K] (P : K[X])
    (z : AdjoinRoot (P.map (algebraMap K (DualNumber K))))
    (hz : reduceModEps P z = 0) :
    ∃ u, z = algebraMap (DualNumber K) _ DualNumber.eps * u := by
  induction z using AdjoinRoot.induction_on with
  | ih f =>
    let f0 : K[X] := f.map (TrivSqZeroExt.fstHom K K K).toRingHom
    have hred : reduceModEps P (AdjoinRoot.mk _ f) = AdjoinRoot.mk P f0 := by
      rw [reduceModEps, AdjoinRoot.lift_mk, ← eval₂_map, eval₂_of_root]
    rw [hred, AdjoinRoot.mk_eq_zero] at hz
    rcases hz with ⟨q, hq⟩
    have hmk0 : AdjoinRoot.mk (P.map (algebraMap K (DualNumber K)))
        (f0.map (algebraMap K (DualNumber K))) = 0 := by
      rw [AdjoinRoot.mk_eq_zero]
      refine ⟨q.map (algebraMap K (DualNumber K)), ?_⟩
      rw [hq, Polynomial.map_mul]
    let f1 : (DualNumber K)[X] :=
      ∑ i ∈ f.support, C (algebraMap K (DualNumber K) (f.coeff i).snd) * X ^ i
    refine ⟨AdjoinRoot.mk _ f1, ?_⟩
    conv_lhs => rw [poly_dualNumber_decomp f]
    rw [map_add, map_mul, hmk0, zero_add, AdjoinRoot.mk_C]
    rfl

private lemma part1 (K : Type) [Field K] (P : K[X]) (hsep : P.Separable)
    (φ : AdjoinRoot (P.map (algebraMap K (DualNumber K))) →ₐ[DualNumber K]
      AdjoinRoot (P.map (algebraMap K (DualNumber K))))
    (hφ : ∀ z, reduceModEps P (φ z) = reduceModEps P z) :
    φ = AlgHom.id (DualNumber K) _ := by
  apply AdjoinRoot.algHom_ext
  let P' := P.map (algebraMap K (DualNumber K))
  let x := AdjoinRoot.root P'
  have hdiff : reduceModEps P (φ x - x) = 0 := by
    rw [map_sub, hφ x, sub_self]
  rcases ker_reduceModEps P (φ x - x) hdiff with ⟨u, hu⟩
  let y : AdjoinRoot P' := algebraMap (DualNumber K) (AdjoinRoot P') DualNumber.eps * u
  have hφx : φ x = x + y := by
    calc
      φ x = (φ x - x) + x := (sub_add_cancel _ _).symm
      _ = y + x := by rw [hu]
      _ = x + y := add_comm _ _
  have hy2 : y * y = 0 := by
    calc
      y * y = (algebraMap (DualNumber K) (AdjoinRoot P') (DualNumber.eps * DualNumber.eps)) * (u * u) := by
        rw [map_mul]; ring
      _ = 0 := by rw [DualNumber.eps_mul_eps, map_zero, zero_mul]
  have hroot_x : P'.eval₂ (AdjoinRoot.of P') x = 0 := by
    rw [eval₂_of_root]
    exact AdjoinRoot.mk_self
  have hroot_φx : P'.eval₂ (AdjoinRoot.of P') (φ x) = 0 := by
    have hmap : φ.toRingHom.comp (AdjoinRoot.of P') = AdjoinRoot.of P' :=
      RingHom.ext fun r => φ.commutes r
    have hev := Polynomial.hom_eval₂ P' (AdjoinRoot.of P') φ.toRingHom x
    rw [hmap] at hev
    change P'.eval₂ (AdjoinRoot.of P') (φ.toRingHom x) = 0
    rw [← hev, hroot_x, map_zero]
  rw [hφx, eval₂_add_sq_zero _ P' x y hy2, hroot_x, zero_add] at hroot_φx
  rcases hsep with ⟨U, V, hUV⟩
  have hUV_map : (U.map (algebraMap K (DualNumber K))) * P' +
      (V.map (algebraMap K (DualNumber K))) * P'.derivative = 1 := by
    have h1 := congrArg (Polynomial.map (algebraMap K (DualNumber K))) hUV
    dsimp [P']
    rw [Polynomial.derivative_map]
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using h1
  have hUV_eval := congrArg (Polynomial.eval₂ (AdjoinRoot.of P') x) hUV_map
  simp only [eval₂_add, eval₂_mul, eval₂_one, hroot_x, mul_zero, zero_add] at hUV_eval
  have hy_zero : y = 0 := by
    calc
      y = y * 1 := (mul_one y).symm
      _ = y * ((V.map (algebraMap K (DualNumber K))).eval₂ (AdjoinRoot.of P') x *
            P'.derivative.eval₂ (AdjoinRoot.of P') x) := by rw [hUV_eval]
      _ = (y * P'.derivative.eval₂ (AdjoinRoot.of P') x) *
            (V.map (algebraMap K (DualNumber K))).eval₂ (AdjoinRoot.of P') x := by ring
      _ = 0 := by rw [hroot_φx, zero_mul]
  rw [hφx, hy_zero, add_zero]
  rfl

private lemma part2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K) :
    let Q : K[X] := X ^ p - C a
    ∃ ψ : AdjoinRoot (Q.map (algebraMap K (DualNumber K))) ≃ₐ[DualNumber K]
          AdjoinRoot (Q.map (algebraMap K (DualNumber K))),
      (∀ z, reduceModEps Q (ψ z) = reduceModEps Q z) ∧
      ψ ≠ AlgEquiv.refl := by
  intro Q
  let Q' := Q.map (algebraMap K (DualNumber K))
  let A := AdjoinRoot Q'
  let x : A := AdjoinRoot.root Q'
  let e : A := algebraMap (DualNumber K) A DualNumber.eps
  have hp_prime : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hp_prime.two_le
  have hp_ne : p ≠ 0 := hp_prime.ne_zero
  have he2 : e * e = 0 := by
    dsimp [e]
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hp_char : (p : A) = 0 := by
    have hK : (p : K) = 0 := CharP.cast_eq_zero K p
    have hR : (p : DualNumber K) = 0 := by
      rw [← map_natCast (algebraMap K (DualNumber K)) p, hK, map_zero]
    rw [← map_natCast (algebraMap (DualNumber K) A) p, hR, map_zero]
  have hofId : (Algebra.ofId (DualNumber K) A : DualNumber K →+* A) = AdjoinRoot.of Q' :=
    RingHom.ext fun _ => rfl
  have hQ'_eval : ∀ (d : A), d * d = 0 → Q'.eval₂ (AdjoinRoot.of Q') (x + d) = 0 := by
    intro d hd2
    have hx_eval : Q'.eval₂ (AdjoinRoot.of Q') x = 0 := AdjoinRoot.eval₂_root Q'
    have hdQ : Q'.derivative = (p : (DualNumber K)[X]) * X ^ (p - 1) := by
      dsimp [Q', Q]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      simp [derivative_sub, derivative_X_pow, derivative_C]
    rw [eval₂_add_sq_zero _ Q' x d hd2, hx_eval, zero_add, hdQ]
    simp only [eval₂_mul, eval₂_natCast, hp_char, zero_mul, mul_zero]
  let ψ1 : A →ₐ[DualNumber K] A :=
    AdjoinRoot.liftAlgHom Q' (Algebra.ofId (DualNumber K) A) (x + e) (by
      rw [hofId]
      exact hQ'_eval e he2)
  let ψ2 : A →ₐ[DualNumber K] A :=
    AdjoinRoot.liftAlgHom Q' (Algebra.ofId (DualNumber K) A) (x - e) (by
      have hne2 : (-e) * (-e) = 0 := by rw [neg_mul_neg, he2]
      rw [hofId, sub_eq_add_neg]
      exact hQ'_eval (-e) hne2)
  have hψ1x : ψ1 (AdjoinRoot.root Q') = x + e := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hψ2x : ψ2 (AdjoinRoot.root Q') = x - e := AdjoinRoot.liftAlgHom_root _ _ _ _
  have h12 : ψ1.comp ψ2 = AlgHom.id (DualNumber K) A := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply]
    change ψ1 (ψ2 (AdjoinRoot.root Q')) = x
    rw [hψ2x, map_sub, hψ1x]
    have hψ1e : ψ1 e = e := ψ1.commutes DualNumber.eps
    rw [hψ1e]
    abel
  have h21 : ψ2.comp ψ1 = AlgHom.id (DualNumber K) A := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply]
    change ψ2 (ψ1 (AdjoinRoot.root Q')) = x
    rw [hψ1x, map_add, hψ2x]
    have hψ2e : ψ2 e = e := ψ2.commutes DualNumber.eps
    rw [hψ2e]
    abel
  let ψ : A ≃ₐ[DualNumber K] A := AlgEquiv.ofAlgHom ψ1 ψ2 h12 h21
  have hψx : ψ (AdjoinRoot.root Q') = x + e := hψ1x
  refine ⟨ψ, ?_, ?_⟩
  · intro z
    induction z using AdjoinRoot.induction_on with
    | ih f =>
      let g1 : A →+* AdjoinRoot Q := (reduceModEps Q).comp (ψ : A →+* A)
      let g2 : A →+* AdjoinRoot Q := reduceModEps Q
      suffices h : g1 = g2 from congrArg (fun φ => φ (AdjoinRoot.mk Q' f)) h
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro r
        change reduceModEps Q (ψ (AdjoinRoot.of Q' r)) = reduceModEps Q (AdjoinRoot.of Q' r)
        rw [show AdjoinRoot.of Q' r = algebraMap (DualNumber K) A r from rfl, ψ.commutes r]
      · change reduceModEps Q (ψ (AdjoinRoot.root Q')) = reduceModEps Q (AdjoinRoot.root Q')
        rw [hψx, map_add]
        have he0 : reduceModEps Q e = 0 := by
          dsimp [e]
          rw [reduceModEps]
          change AdjoinRoot.lift _ _ _ (AdjoinRoot.of Q' DualNumber.eps) = 0
          rw [AdjoinRoot.lift_of]
          simp
        rw [he0, add_zero]
  · intro hrefl
    have hx : ψ (AdjoinRoot.root Q') = AdjoinRoot.root Q' := by
      rw [hrefl]; rfl
    rw [hψx] at hx
    have he0 : e = 0 := by
      calc
        e = (x + e) - x := by abel
        _ = x - x := by rw [hx]
        _ = 0 := sub_self x
    have hof0 : AdjoinRoot.mk Q' (C (DualNumber.eps : DualNumber K)) = 0 := by
      rw [AdjoinRoot.mk_C]
      exact he0
    rw [AdjoinRoot.mk_eq_zero] at hof0
    rcases hof0 with ⟨g, hg⟩
    have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub_C a hp_ne
    have hQ'_monic : Q'.Monic := hQ_monic.map (algebraMap K (DualNumber K))
    have hCeps_ne : C (DualNumber.eps : DualNumber K) ≠ 0 := by
      intro h
      have h1 := congrArg (fun p : (DualNumber K)[X] => (p.coeff 0).snd) h
      simp at h1
    have hg_ne : g ≠ 0 := by
      intro h
      rw [h, mul_zero] at hg
      exact hCeps_ne hg
    have hdeg := hQ'_monic.natDegree_mul' hg_ne
    rw [← hg, natDegree_C] at hdeg
    have hdegQ' : Q'.natDegree = p := by
      dsimp [Q']
      rw [hQ_monic.natDegree_map, Polynomial.natDegree_X_pow_sub_C]
    omega

end OMA.S_mo_322457.Proof

theorem OMA.solution : type_of% @OMA.S_mo_322457.main :=
  ⟨OMA.S_mo_322457.Proof.part1, OMA.S_mo_322457.Proof.part2⟩
