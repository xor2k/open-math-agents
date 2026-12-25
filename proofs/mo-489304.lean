import OMAStatements.S_mo_489304

open OMA.S_mo_489304

namespace OMA.P489304

open Polynomial

section additive

variable {p : ℕ} [Fact p.Prime] {V W : Type} [AddGroup V] [AddGroup W]

theorem extend_hom (hV : ∀ x y : V, x + y = y + x) (hVp : ∀ x : V, p • x = 0)
    (hW : ∀ x y : W, x + y = y + x) (hWp : ∀ x : W, p • x = 0) (i : V →+ W)
    (hi : Function.Injective i) (m : V →+ ZMod p) : ∃ l : W →+ ZMod p, l.comp i = m := by
  letI cV : AddCommGroup V := { ‹AddGroup V› with add_comm := hV }
  letI cW : AddCommGroup W := { ‹AddGroup W› with add_comm := hW }
  letI mV : Module (ZMod p) V := AddCommGroup.zmodModule hVp
  letI mW : Module (ZMod p) W := AddCommGroup.zmodModule hWp
  let i' : V →ₗ[ZMod p] W := AddMonoidHom.toZModLinearMap p i
  obtain ⟨π, hπ⟩ := i'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  refine ⟨m.comp π.toAddMonoidHom, ?_⟩
  ext x
  exact congrArg m (LinearMap.congr_fun hπ x)

instance finite_dual [Finite V] : Finite (V →+ ZMod p) :=
  Finite.of_injective (fun f => (f : V → ZMod p)) DFunLike.coe_injective

noncomputable instance fintype_dual [Finite V] : Fintype (V →+ ZMod p) := Fintype.ofFinite _

theorem card_pow (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Finite U] :
    Nat.card U = p ^ Module.finrank (ZMod p) U := by
  have hf : Module.Finite (ZMod p) U := Module.Finite.of_finite
  have b := Module.finBasis (ZMod p) U
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem rank_aux (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Finite U] :
    ∃ r, Nat.card U = p ^ r ∧ Nonempty (Module.Basis (Fin r) (ZMod p) (U →+ ZMod p)) := by
  have hf : Module.Finite (ZMod p) U := Module.Finite.of_finite
  have hf' : Module.Finite (ZMod p) (U →+ ZMod p) := Module.Finite.of_finite
  have b := Module.finBasis (ZMod p) U
  have h2 : Nat.card (U →+ ZMod p) = p ^ Module.finrank (ZMod p) U := by
    rw [Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv (M := U) (M₁ := ZMod p) p).toEquiv,
      Nat.card_congr (b.constr (M' := ZMod p) ℕ).symm.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h3 : Module.finrank (ZMod p) (U →+ ZMod p) = Module.finrank (ZMod p) U :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le ((card_pow (p := p) (U →+ ZMod p)).symm.trans h2)
  exact ⟨_, card_pow (p := p) U, ⟨Module.finBasisOfFinrankEq _ _ h3⟩⟩

theorem rank_dual [Finite V] (hV : ∀ x y : V, x + y = y + x) (hVp : ∀ x : V, p • x = 0) :
    ∃ r, Nat.card V = p ^ r ∧ Nonempty (Module.Basis (Fin r) (ZMod p) (V →+ ZMod p)) := by
  letI cV : AddCommGroup V := { ‹AddGroup V› with add_comm := hV }
  letI mV : Module (ZMod p) V := AddCommGroup.zmodModule hVp
  exact rank_aux V

theorem card_dual [Finite V] (hV : ∀ x y : V, x + y = y + x) (hVp : ∀ x : V, p • x = 0) :
    Fintype.card (V →+ ZMod p) = Nat.card V := by
  obtain ⟨r, h1, ⟨b⟩⟩ := rank_dual hV hVp
  haveI : Module.Finite (ZMod p) (V →+ ZMod p) := Module.Finite.of_basis b
  rw [h1, ← Nat.card_eq_fintype_card, card_pow (p := p) (V →+ ZMod p), Module.finrank_eq_card_basis b, Fintype.card_fin]

theorem prod_surj {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (φ : A →+ B)
    (hφ : Function.Surjective φ) : ∃ k, Fintype.card A = Fintype.card B * k ∧
      ∀ (M : Type) [CommMonoid M] (F : B → M), ∏ a, F (φ a) = (∏ b, F b) ^ k := by
  classical
  have hk : ∀ b : B, (Finset.univ.filter fun a => φ a = b).card = (Finset.univ.filter fun a => φ a = 0).card :=
    fun b => AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ b) (hφ 0)
  refine ⟨(Finset.univ.filter fun a => φ a = 0).card, ?_, ?_⟩
  · rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ) (by simp),
      Finset.sum_congr rfl fun b _ => hk b, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · intro M _ F
    rw [← Finset.prod_fiberwise Finset.univ φ, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← hk b, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]

variable (p) in
abbrev Sy (V : Type) [AddGroup V] : Type := SymmetricAlgebra (ZMod p) (V →+ ZMod p)

variable (p) in
noncomputable def ch (V : Type) [AddGroup V] [Finite V] : (Sy p V)[X] :=
  ∏ l : V →+ ZMod p, (X - C (SymmetricAlgebra.ι (ZMod p) _ l))

theorem ch_map [Finite V] [Finite W] (hV : ∀ x y : V, x + y = y + x) (hVp : ∀ x : V, p • x = 0)
    (hW : ∀ x y : W, x + y = y + x) (hWp : ∀ x : W, p • x = 0) (i : V →+ W)
    (hi : Function.Injective i) (ρ : Sy p W →+* Sy p V)
    (hρ : ∀ l : W →+ ZMod p, ρ (SymmetricAlgebra.ι (ZMod p) _ l) = SymmetricAlgebra.ι (ZMod p) _ (l.comp i)) :
    ∃ k, Nat.card W = Nat.card V * k ∧ (ch p W).map ρ = ch p V ^ k := by
  let φ : (W →+ ZMod p) →+ (V →+ ZMod p) :=
    { toFun := fun l => l.comp i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨k, hk, hF⟩ := prod_surj φ (extend_hom hV hVp hW hWp i hi)
  refine ⟨k, by rw [← card_dual hW hWp, ← card_dual hV hVp, hk], ?_⟩
  rw [ch, ch, Polynomial.map_prod, ← hF]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Polynomial.map_sub, map_X, map_C, hρ]
  rfl

variable (p) in
noncomputable def tot (N : ℕ) (V : Type) [AddGroup V] [Finite V] : (Sy p V)[X] :=
  ch p V ^ (N / Nat.card V)

theorem tot_map [Finite V] [Finite W] (hV : ∀ x y : V, x + y = y + x) (hVp : ∀ x : V, p • x = 0)
    (hW : ∀ x y : W, x + y = y + x) (hWp : ∀ x : W, p • x = 0) (i : V →+ W)
    (hi : Function.Injective i) (ρ : Sy p W →+* Sy p V)
    (hρ : ∀ l : W →+ ZMod p, ρ (SymmetricAlgebra.ι (ZMod p) _ l) = SymmetricAlgebra.ι (ZMod p) _ (l.comp i))
    (N : ℕ) (hN : Nat.card W ∣ N) : (tot p N W).map ρ = tot p N V := by
  obtain ⟨k, hk, h⟩ := ch_map hV hVp hW hWp i hi ρ hρ
  obtain ⟨m, rfl⟩ := hN
  have hWpos : 0 < Nat.card W := Nat.card_pos
  have hVpos : 0 < Nat.card V := Nat.card_pos
  rw [tot, tot, Polynomial.map_pow, h, ← pow_mul, Nat.mul_div_cancel_left _ hWpos, hk, mul_assoc,
    Nat.mul_div_cancel_left _ hVpos]

theorem ch_monic [Finite V] : (ch p V).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem tot_monic [Finite V] (N : ℕ) : (tot p N V).Monic := ch_monic.pow _

theorem tot_natDegree [Finite V] (hV : ∀ x y : V, x + y = y + x) (hVp : ∀ x : V, p • x = 0)
    (N : ℕ) (hN : Nat.card V ∣ N) : (tot p N V).natDegree = N := by
  rw [tot, ch_monic.natDegree_pow, ch, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [card_dual hV hVp, Nat.div_mul_cancel hN]

theorem tot_root [Finite V] (N : ℕ) (hN : Nat.card V ∣ N) (hN0 : 0 < N) (l : V →+ ZMod p) :
    (tot p N V).eval (SymmetricAlgebra.ι (ZMod p) _ l) = 0 := by
  have h : (ch p V).eval (SymmetricAlgebra.ι (ZMod p) _ l) = 0 := by
    rw [ch, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
  rw [tot, eval_pow, h, zero_pow]
  exact (Nat.div_pos (Nat.le_of_dvd hN0 hN) Nat.card_pos).ne'

end additive

section dimension

theorem dim_le_of_integral {L A : Type} [CommRing L] [CommRing A] [Algebra L A] [Algebra.IsIntegral L A]
    (hinj : Function.Injective (algebraMap L A)) : ringKrullDim L ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal A) (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]
    exact bot_le)
  haveI : Q.LiesOver (RelSeries.head l).asIdeal := ⟨hQl.symm⟩
  obtain ⟨M, hM, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hM]
  exact Order.LTSeries.length_le_krullDim M

theorem dim_ge_of_integral {L A : Type} [CommRing L] [CommRing A] [Algebra L A] [Algebra.IsIntegral L A] :
    ringKrullDim A ≤ ringKrullDim L :=
  Order.krullDim_le_of_strictMono (fun P => PrimeSpectrum.comap (algebraMap L A) P)
    fun P _ h => Ideal.IsIntegral.comap_lt_comap (I := P.asIdeal) h

theorem dim_pi_le {ι : Type} [Finite ι] {R : ι → Type} [∀ i, CommRing (R i)] (d : WithBot ℕ∞)
    (hd : ∀ i, ringKrullDim (R i) ≤ d) : ringKrullDim (∀ i, R i) ≤ d := by
  refine iSup_le fun l => ?_
  obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq l.head
  have hs : Function.Surjective (Pi.evalRingHom R i) := RingHomSurjective.is_surjective
  have hker : ∀ j, RingHom.ker (Pi.evalRingHom R i) ≤ (l j).asIdeal := by
    intro j
    have h1 : l.head ≤ l j := l.monotone (Fin.zero_le j)
    refine le_trans ?_ h1
    rw [← hq]
    exact Ideal.ker_le_comap _
  have hback : ∀ j, ((l j).asIdeal.map (Pi.evalRingHom R i)).comap (Pi.evalRingHom R i) = (l j).asIdeal := by
    intro j
    rw [Ideal.comap_map_of_surjective _ hs, sup_eq_left]
    exact hker j
  let M : LTSeries (PrimeSpectrum (R i)) :=
    { length := l.length
      toFun := fun j => ⟨(l j).asIdeal.map (Pi.evalRingHom R i), Ideal.map_isPrime_of_surjective hs (hker j)⟩
      step := fun j => by
        have h := l.step j
        refine lt_of_le_not_ge (Ideal.map_mono (le_of_lt h)) fun h2 => ?_
        have h3 := Ideal.comap_mono (f := Pi.evalRingHom R i) h2
        have h4 : (l j.succ).asIdeal ≤ (l j.castSucc).asIdeal := by
          rw [← hback j.succ, ← hback j.castSucc]
          exact h3
        exact absurd h4 (not_le_of_gt h) }
  exact (Order.LTSeries.length_le_krullDim M).trans (hd i)

end dimension

section main

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G]

abbrev Idx : Type := {E : Subgroup G // IsElementaryAbelian p E}

variable {p G}

theorem comm_add (E : Idx p G) : ∀ x y : Additive E.1, x + y = y + x := fun x y =>
  Subtype.ext (E.2.1 _ (Additive.toMul x).2 _ (Additive.toMul y).2)

theorem tors (E : Idx p G) : ∀ x : Additive E.1, p • x = 0 := fun x =>
  Subtype.ext (E.2.2 _ (Additive.toMul x).2)

variable [Finite G]

instance (E : Subgroup G) : Finite (Additive E) := inferInstanceAs (Finite E)

theorem card_dvd (E : Subgroup G) : Nat.card (Additive E) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card E

theorem dim_sym (E : Idx p G) : ∃ s : ℕ, Nat.card E.1 = p ^ s ∧ ringKrullDim (SymDual p E.1) = s := by
  obtain ⟨s, h1, ⟨b⟩⟩ := rank_dual (comm_add E) (tors E)
  refine ⟨s, h1, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- The coefficients of the total Chern polynomials form elements of the limit ring. -/
noncomputable def w (n : ℕ) : limitRing p G :=
  ⟨fun E => (tot p (Nat.card G) (Additive E.1)).coeff n, by
    intro E E' g h
    have hi : Function.Injective (MonoidHom.toAdditive (conjHom g E.1 E'.1 h)) := by
      intro x y hxy
      have h1 : g * ((Additive.toMul x : E.1) : G) * g⁻¹ = g * ((Additive.toMul y : E.1) : G) * g⁻¹ :=
        congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    have h2 := tot_map (comm_add E) (tors E) (comm_add E') (tors E') _ hi
      (restr p g E.1 E'.1 h : SymDual p E'.1 →+* SymDual p E.1)
      (fun l => SymmetricAlgebra.lift_ι_apply _ l) (Nat.card G) (card_dvd E'.1)
    have h3 := congrArg (fun P => Polynomial.coeff P n) h2
    simp only [Polynomial.coeff_map] at h3
    exact h3⟩

theorem integral_gen [DecidableEq (Idx p G)] (E : Idx p G) (l : DualGroup p E.1) :
    IsIntegral (limitRing p G) (Pi.single E (SymmetricAlgebra.ι (ZMod p) _ l) : ∀ E : Idx p G, SymDual p E.1) := by
  set N := Nat.card G with hN
  have hmon : (X ^ N + ∑ i : Fin N, C (w (p := p) (G := G) i) * X ^ (i : ℕ)).Monic :=
    monic_X_pow_add (degree_sum_fin_lt _)
  refine ⟨X * (X ^ N + ∑ i : Fin N, C (w (p := p) (G := G) i) * X ^ (i : ℕ)), monic_X.mul hmon, ?_⟩
  rw [eval₂_mul, eval₂_X]
  funext F
  rw [Pi.mul_apply]
  by_cases hF : F = E
  · subst hF
    have h1 := tot_root N (card_dvd F.1) Nat.card_pos l
    rw [eval_eq_sum_range' (n := N + 1) (by
      rw [tot_natDegree (comm_add F) (tors F) _ (card_dvd F.1)]; exact Nat.lt_succ_self _),
      Finset.sum_range_succ] at h1
    have h2 : (tot p N (Additive F.1)).coeff N = 1 := by
      have h3 := tot_monic (p := p) (V := Additive F.1) N
      rwa [Monic, leadingCoeff, tot_natDegree (comm_add F) (tors F) _ (card_dvd F.1)] at h3
    rw [h2, one_mul, Finset.sum_range] at h1
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, Pi.add_apply, Finset.sum_apply, Pi.pow_apply, Pi.single_eq_same]
    have h4 : ∀ i : Fin N, (eval₂ (algebraMap (limitRing p G) (∀ E : Idx p G, SymDual p E.1))
        (Pi.single F (SymmetricAlgebra.ι (ZMod p) _ l)) (C (w (p := p) (G := G) i) * X ^ (i : ℕ))) F =
        (tot p N (Additive F.1)).coeff i * SymmetricAlgebra.ι (ZMod p) _ l ^ (i : ℕ) := by
      intro i
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, Pi.mul_apply, Pi.pow_apply, Pi.single_eq_same]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h4 i, add_comm, h1, mul_zero]
    rfl
  · rw [Pi.single_eq_of_ne hF, zero_mul]
    rfl

theorem integral_single [DecidableEq (Idx p G)] (E : Idx p G) (s : SymDual p E.1) :
    IsIntegral (limitRing p G) (Pi.single E s : ∀ E : Idx p G, SymDual p E.1) := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    have h1 : IsIntegral (limitRing p G) (Pi.single E 1 : ∀ E : Idx p G, SymDual p E.1) := by
      refine ⟨X ^ 2 - X, monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by exact_mod_cast one_lt_two)), ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_X, sq, ← Pi.single_mul, one_mul, sub_self]
    have h2 : IsIntegral (limitRing p G) (algebraMap (ZMod p) (∀ E : Idx p G, SymDual p E.1) r) :=
      isIntegral_algebraMap (R := limitRing p G) (x := algebraMap (ZMod p) (limitRing p G) r)
    have h3 := h2.mul h1
    have h4 : (Pi.single E (algebraMap (ZMod p) (SymDual p E.1) r) : ∀ E : Idx p G, SymDual p E.1) =
        algebraMap (ZMod p) (∀ E : Idx p G, SymDual p E.1) r * Pi.single E 1 := by
     funext F
     rw [Pi.mul_apply, Pi.algebraMap_apply]
     by_cases hF : F = E
     · subst hF
       rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
     · rw [Pi.single_eq_of_ne hF, Pi.single_eq_of_ne hF, mul_zero]
    rw [h4]
    exact h3
  | ι l => exact integral_gen E l
  | mul a b ha hb => rw [Pi.single_mul]; exact ha.mul hb
  | add a b ha hb => rw [Pi.single_add]; exact ha.add hb

instance isIntegral_limit : Algebra.IsIntegral (limitRing p G) (∀ E : Idx p G, SymDual p E.1) := by
  classical
  letI : Fintype (Idx p G) := Fintype.ofFinite _
  refine ⟨fun a => ?_⟩
  rw [← Finset.univ_sum_single a]
  exact IsIntegral.sum _ fun E _ => integral_single E (a E)

theorem main' (r : ℕ) (h1 : ∃ E : Subgroup G, IsElementaryAbelian p E ∧ Nat.card E = p ^ r)
    (h2 : ∀ (E : Subgroup G) (s : ℕ), IsElementaryAbelian p E → Nat.card E = p ^ s → s ≤ r) :
    ringKrullDim (limitRing p G) = r := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  apply le_antisymm
  · refine (dim_le_of_integral (L := limitRing p G) (A := ∀ E : Idx p G, SymDual p E.1) Subtype.val_injective).trans ?_
    refine dim_pi_le _ fun E => ?_
    obtain ⟨s, hs, hd⟩ := dim_sym E
    rw [hd]
    exact_mod_cast h2 E.1 s E.2 hs
  · obtain ⟨E, hE, hr⟩ := h1
    obtain ⟨s, hs, hd⟩ := dim_sym (⟨E, hE⟩ : Idx p G)
    have hsr : s = r := Nat.pow_right_injective hp (hs.symm.trans hr)
    subst hsr
    rw [← hd]
    exact (ringKrullDim_le_of_surjective (Pi.evalRingHom (fun E : Idx p G => SymDual p E.1) ⟨E, hE⟩)
      RingHomSurjective.is_surjective).trans (dim_ge_of_integral (L := limitRing p G))

end main

end OMA.P489304

theorem OMA.solution : type_of% @OMA.S_mo_489304.main :=
  fun _ _ _ _ _ r h1 h2 => OMA.P489304.main' r h1 h2
