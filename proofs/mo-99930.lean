import OMAStatements.S_mo_99930

open OMA.S_mo_99930 Polynomial

namespace OMA.S_mo_99930

private lemma aug_ker_map {R T O : Type*} [CommRing R] [CommRing T] [CommRing O]
    (φ : R →+* T) (πR : R →+* O) (πT : T →+* O)
    (hsurj : Function.Surjective φ) (hcomp : πT.comp φ = πR) :
    (RingHom.ker πR).map φ = RingHom.ker πT := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    show πT (φ r) = 0
    have : (πT.comp φ) r = πR r := by rw [hcomp]
    rw [RingHom.comp_apply] at this
    rw [this, hr]
  · intro t ht
    rcases hsurj t with ⟨r, rfl⟩
    apply Ideal.mem_map_of_mem
    show πR r = 0
    rw [← hcomp, RingHom.comp_apply]
    exact ht

private lemma aug_ker_sq_map {R T O : Type*} [CommRing R] [CommRing T] [CommRing O]
    (φ : R →+* T) (πR : R →+* O) (πT : T →+* O)
    (hsurj : Function.Surjective φ) (hcomp : πT.comp φ = πR) :
    ((RingHom.ker πR) ^ 2).map φ = (RingHom.ker πT) ^ 2 := by
  rw [Ideal.map_pow, aug_ker_map φ πR πT hsurj hcomp]

private lemma cong_ideal_equiv {R T O : Type*} [CommRing R] [CommRing T] [CommRing O]
    (e : R ≃+* T) (πR : R →+* O) (πT : T →+* O)
    (hcomp : πT.comp e.toRingHom = πR) :
    (Submodule.annihilator (RingHom.ker πR)).map πR =
    (Submodule.annihilator (RingHom.ker πT)).map πT := by
  have hmem_ann : ∀ (r : R), r ∈ Submodule.annihilator (RingHom.ker πR) ↔
      e r ∈ Submodule.annihilator (RingHom.ker πT) := by
    intro r
    simp only [Submodule.mem_annihilator]
    constructor
    · intro hr t ht
      have hpre : e.symm t ∈ RingHom.ker πR := by
        show πR (e.symm t) = 0
        rw [← hcomp, RingHom.comp_apply]
        change πT (e (e.symm t)) = 0
        rw [e.apply_symm_apply]
        exact ht
      have := hr (e.symm t) hpre
      have hmap := congrArg e this
      simp only [smul_eq_mul, map_mul, map_zero, e.apply_symm_apply] at hmap
      simpa [smul_eq_mul, mul_comm] using hmap
    · intro ht r' hr'
      have himg : e r' ∈ RingHom.ker πT := by
        show πT (e r') = 0
        have := congrArg (fun f : R →+* O => f r') hcomp
        simp only [RingHom.comp_apply] at this
        change πT (e r') = πR r' at this
        rw [this]
        exact hr'
      have := ht (e r') himg
      have hmap := congrArg e.symm this
      simp only [smul_eq_mul, map_mul, map_zero, e.symm_apply_apply] at hmap
      simpa [smul_eq_mul, mul_comm] using hmap
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap]
    have hval : πR r = πT (e r) := by
      rw [← hcomp, RingHom.comp_apply]; rfl
    rw [hval]
    exact Ideal.mem_map_of_mem πT ((hmem_ann r).mp hr)
  · rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap]
    have hr : e.symm t ∈ Submodule.annihilator (RingHom.ker πR) := by
      rw [hmem_ann, e.apply_symm_apply]
      exact ht
    have hval : πT t = πR (e.symm t) := by
      rw [← hcomp, RingHom.comp_apply]
      change πT t = πT (e (e.symm t))
      rw [e.apply_symm_apply]
    rw [hval]
    exact Ideal.mem_map_of_mem πR hr

private lemma wiles_poly_decomp (n : ℕ) (p : Polynomial ℤ) :
    ∃ a b : ℤ,
      p - (C a + C b * X) ∈ Ideal.span {X * (X - C (n : ℤ))} := by
  let f : Polynomial ℤ := X * (X - C (n : ℤ))
  have hf_monic : f.Monic := by
    have h1 : (X : Polynomial ℤ).Monic := monic_X
    have h2 : (X - C (n : ℤ)).Monic := monic_X_sub_C (n : ℤ)
    exact h1.mul h2
  have hdeg_f : f.natDegree = 2 := by
    have h1 : (X : Polynomial ℤ).natDegree = 1 := natDegree_X
    have h2 : (X - C (n : ℤ)).natDegree = 1 := natDegree_X_sub_C (n : ℤ)
    change (X * (X - C (n : ℤ))).natDegree = 2
    rw [natDegree_mul monic_X.ne_zero (monic_X_sub_C _).ne_zero, h1, h2]
  let r := p %ₘ f
  have hdiv : p = r + f * (p /ₘ f) := (Polynomial.modByMonic_add_div p f).symm
  have hdeg_r : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hlt : r.degree < f.degree := Polynomial.degree_modByMonic_lt p hf_monic
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf_monic.ne_zero, hdeg_f] at hlt
      exact_mod_cast hlt
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext k
    match k with
    | 0 =>
      change r.coeff 0 = (C (r.coeff 0) + C (r.coeff 1) * X).coeff 0
      rw [coeff_add, coeff_C, if_pos rfl, coeff_C_mul, coeff_X_zero, mul_zero, add_zero]
    | 1 =>
      rw [coeff_add, coeff_C, if_neg one_ne_zero, zero_add, coeff_C_mul, coeff_X_one, mul_one]
    | k + 2 =>
      have hz : r.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, coeff_add, coeff_C, if_neg (by omega), zero_add, coeff_C_mul,
        coeff_X, if_neg (by omega), mul_zero]
  rw [Ideal.mem_span_singleton]
  refine ⟨p /ₘ f, ?_⟩
  rw [← hr_eq]
  linear_combination hdiv

private lemma wiles_model_rep (n : ℕ) (x : WilesModel n) :
    ∃ a b : ℤ,
      x = Ideal.Quotient.mk _ (C a + C b * X) := by
  refine Quotient.inductionOn x fun p => ?_
  rcases wiles_poly_decomp n p with ⟨a, b, hmem⟩
  refine ⟨a, b, ?_⟩
  change Ideal.Quotient.mk _ p = Ideal.Quotient.mk _ (C a + C b * X)
  rw [Ideal.Quotient.eq]
  exact hmem

private lemma wiles_model_eq_iff (n : ℕ) (a b : ℤ) :
    (Ideal.Quotient.mk (Ideal.span {X * (X - C (n : ℤ))}) (C a + C b * X)) = 0 ↔
      a = 0 ∧ b = 0 := by
  constructor
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    rcases h with ⟨q, hq⟩
    have h0 := congrArg (Polynomial.eval 0) hq
    simp only [eval_add, eval_C, eval_mul, eval_X, eval_sub, mul_zero, zero_mul, add_zero] at h0
    subst h0
    simp only [map_zero, zero_add] at hq
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      have := congrArg (fun p : Polynomial ℤ => p.coeff 1) hq
      simp at this
      exact ⟨rfl, this⟩
    · exfalso
      have hdeg_f : (X * (X - C (n : ℤ))).natDegree = 2 := by
        rw [natDegree_mul monic_X.ne_zero (monic_X_sub_C _).ne_zero, natDegree_X, natDegree_X_sub_C]
      have hne_f : (X * (X - C (n : ℤ)) : Polynomial ℤ) ≠ 0 :=
        (monic_X.mul (monic_X_sub_C (n : ℤ))).ne_zero
      have hdeg_rhs : (X * (X - C (n : ℤ)) * q).natDegree ≥ 2 := by
        rw [natDegree_mul hne_f hq0, hdeg_f]; omega
      have hdeg_lhs : (C b * X : Polynomial ℤ).natDegree ≤ 1 := by
        by_cases hb : b = 0
        · simp [hb]
        · rw [natDegree_C_mul hb, natDegree_X]
      rw [hq] at hdeg_lhs
      omega
  · rintro ⟨rfl, rfl⟩
    simp

private lemma wiles_model_aug_apply (n : ℕ) (a b : ℤ) :
    wilesAug n (Ideal.Quotient.mk _ (C a + C b * X)) = a := by
  simp [wilesAug]

private lemma wiles_cong_ideal (n : ℕ) (hn : 0 < n) :
    wilesCongIdeal n = Ideal.span {(n : ℤ)} := by
  let I := Ideal.span {(X * (X - C (n : ℤ)) : Polynomial ℤ)}
  let mk : Polynomial ℤ →+* WilesModel n := Ideal.Quotient.mk I
  have hmem_aug : ∀ a b : ℤ, mk (C a + C b * X) ∈ wilesAugIdeal n ↔ a = 0 := by
    intro a b
    change wilesAug n (mk (C a + C b * X)) = 0 ↔ a = 0
    rw [wiles_model_aug_apply]
  have hx_mem : mk X ∈ wilesAugIdeal n := by
    have := (hmem_aug 0 1).mpr rfl
    simpa using this
  apply le_antisymm
  · rw [wilesCongIdeal, Ideal.map_le_iff_le_comap]
    intro r hr
    rcases wiles_model_rep n r with ⟨a, b, rfl⟩
    rw [Submodule.mem_annihilator] at hr
    have hmul : mk (C a + C b * X) * mk X = 0 := by
      have := hr (mk X) hx_mem
      rw [smul_eq_mul] at this
      exact this
    have hcalc : mk (C a + C b * X) * mk X = mk (C 0 + C (a + b * n) * X) := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      refine ⟨C b, ?_⟩
      simp; ring
    rw [hcalc, wiles_model_eq_iff] at hmul
    have hab : a + b * n = 0 := hmul.2
    show wilesAug n (mk (C a + C b * X)) ∈ Ideal.span {(n : ℤ)}
    rw [wiles_model_aug_apply, Ideal.mem_span_singleton]
    exact ⟨-b, by linarith⟩
  · rw [Ideal.span_singleton_le_iff_mem, wilesCongIdeal]
    have hmem_ann : mk (C (n : ℤ) + C (-1 : ℤ) * X) ∈ Submodule.annihilator (wilesAugIdeal n) := by
      rw [Submodule.mem_annihilator]
      intro y hy
      rcases wiles_model_rep n y with ⟨a, b, rfl⟩
      rw [hmem_aug] at hy
      subst hy
      rw [smul_eq_mul, ← map_mul]
      exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (Ideal.mem_span_singleton.mpr ⟨C (-b), by
        simp only [map_zero, zero_add, map_neg, map_one, neg_mul, one_mul]; ring⟩)
    have hev : wilesAug n (mk (C (n : ℤ) + C (-1 : ℤ) * X)) = (n : ℤ) :=
      wiles_model_aug_apply n (n : ℤ) (-1)
    exact Ideal.subset_span ⟨mk (C (n : ℤ) + C (-1 : ℤ) * X), hmem_ann, hev⟩

private lemma wiles_cotangent_card (n : ℕ) (hn : 0 < n) :
    Nat.card (cotangent (wilesAug n)) = n := by
  let I := Ideal.span {(X * (X - C (n : ℤ)) : Polynomial ℤ)}
  let mk : Polynomial ℤ →+* WilesModel n := Ideal.Quotient.mk I
  let mkQ := Ideal.Quotient.mk ((wilesAugIdeal n) ^ 2)
  have hsq_mem : ∀ a b : ℤ,
      mk (C a + C b * X) ∈ (wilesAugIdeal n) ^ 2 ↔ a = 0 ∧ (n : ℤ) ∣ b := by
    have hx_mem : mk X ∈ wilesAugIdeal n := by
      have : mk X = mk (C 0 + C 1 * X) := by
        congr 1; simp only [map_zero, zero_add, map_one, one_mul]
      rw [this]
      exact (wiles_model_aug_apply n 0 1)
    have hx2_eq : mk X * mk X = mk (C 0 + C (n : ℤ) * X) := by
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (Ideal.mem_span_singleton.mpr ⟨1, by
        simp only [map_zero, zero_add, mul_one]; ring⟩)
    intro a b
    constructor
    · intro h
      have hsub : (wilesAugIdeal n) ^ 2 ≤
          (Ideal.span {mk (C 0 + C (n : ℤ) * X)} : Ideal (WilesModel n)) := by
        rw [sq, Ideal.mul_le]
        intro u hu v hv
        rcases wiles_model_rep n u with ⟨ua, ub, rfl⟩
        rcases wiles_model_rep n v with ⟨va, vb, rfl⟩
        have hua : ua = 0 := by
          have := hu; change wilesAug n (mk _) = 0 at this
          rwa [wiles_model_aug_apply] at this
        have hva : va = 0 := by
          have := hv; change wilesAug n (mk _) = 0 at this
          rwa [wiles_model_aug_apply] at this
        subst hua; subst hva
        rw [Ideal.mem_span_singleton]
        refine ⟨mk (C (ub * vb)), ?_⟩
        rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine ⟨C (ub * vb), ?_⟩
        simp; ring
      have hmem := hsub h
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨q, hq⟩
      rcases wiles_model_rep n q with ⟨qa, qb, rfl⟩
      have hcalc : mk (C 0 + C (n : ℤ) * X) * mk (C qa + C qb * X) =
          mk (C 0 + C ((n : ℤ) * (qa + qb * n)) * X) := by
        rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
        refine ⟨C ((n : ℤ) * qb), ?_⟩
        simp; ring
      rw [hcalc, ← sub_eq_zero, ← map_sub] at hq
      have hsub_eq : C a + C b * X - (C 0 + C ((n : ℤ) * (qa + qb * n)) * X) =
          C a + C (b - (n : ℤ) * (qa + qb * n)) * X := by
        simp [map_sub]; ring
      rw [hsub_eq, wiles_model_eq_iff] at hq
      exact ⟨hq.1, ⟨qa + qb * n, by linarith⟩⟩
    · rintro ⟨rfl, ⟨k, rfl⟩⟩
      have hnx : mk (C 0 + C ((n : ℤ) * k) * X) = mk (C k) * (mk X * mk X) := by
        rw [hx2_eq, ← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
        refine ⟨0, ?_⟩
        simp; ring
      rw [hnx]
      have hsq : mk X * mk X ∈ (wilesAugIdeal n) ^ 2 := by
        rw [sq]; exact Ideal.mul_mem_mul hx_mem hx_mem
      exact Ideal.mul_mem_left _ _ hsq
  -- Bijection between ZMod n and cotangent (wilesAug n)
  let f : ZMod n → cotangent (wilesAug n) := fun z =>
    ⟨mkQ (mk (C 0 + C (z.val : ℤ) * X)), by
      refine ⟨mk (C 0 + C (z.val : ℤ) * X), ?_, rfl⟩
      change wilesAug n (mk (C 0 + C (z.val : ℤ) * X)) = 0
      exact wiles_model_aug_apply n 0 (z.val : ℤ)⟩
  have hbij : Function.Bijective f := by
    haveI : NeZero n := ⟨hn.ne'⟩
    constructor
    · intro z1 z2 heq
      have hq : mkQ (mk (C 0 + C (z1.val : ℤ) * X)) =
          mkQ (mk (C 0 + C (z2.val : ℤ) * X)) := congrArg Subtype.val heq
      rw [Ideal.Quotient.eq] at hq
      have hsub : mk (C 0 + C (z1.val : ℤ) * X) - mk (C 0 + C (z2.val : ℤ) * X) =
          mk (C 0 + C ((z1.val : ℤ) - (z2.val : ℤ)) * X) := by
        rw [← map_sub]; congr 1; simp [map_sub]; ring
      rw [hsub, hsq_mem] at hq
      have hdvd : (n : ℤ) ∣ (z1.val : ℤ) - (z2.val : ℤ) := hq.2
      have hlt1 : z1.val < n := z1.val_lt
      have hlt2 : z2.val < n := z2.val_lt
      have heqv : z1.val = z2.val := by
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        subst hk0
        omega
      exact ZMod.val_injective n heqv
    · rintro ⟨q, hq⟩
      rcases hq with ⟨y, hy, rfl⟩
      rcases wiles_model_rep n y with ⟨a, b, rfl⟩
      have ha : a = 0 := by
        change wilesAug n (mk (C a + C b * X)) = 0 at hy
        rwa [wiles_model_aug_apply] at hy
      subst ha
      refine ⟨(b : ZMod n), Subtype.ext ?_⟩
      change mkQ (mk (C 0 + C (((b : ZMod n).val : ℤ)) * X)) =
        mkQ (mk (C 0 + C b * X))
      rw [Ideal.Quotient.eq]
      have hsub : mk (C 0 + C (((b : ZMod n).val : ℤ)) * X) - mk (C 0 + C b * X) =
          mk (C 0 + C (((b : ZMod n).val : ℤ) - b) * X) := by
        rw [← map_sub]; congr 1; simp [map_sub]; ring
      rw [hsub, hsq_mem]
      refine ⟨rfl, ?_⟩
      have : (((b : ZMod n).val : ℤ) : ZMod n) = (b : ZMod n) := by simp
      have hmod : ((b : ZMod n).val : ℤ) ≡ b [ZMOD n] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa using this
      exact Int.modEq_iff_dvd.mp hmod.symm
  have e : ZMod n ≃ cotangent (wilesAug n) := Equiv.ofBijective f hbij
  rw [← Nat.card_congr e]
  exact Nat.card_zmod n

private lemma int_quot_span_card (n : ℕ) (hn : 0 < n) :
    Nat.card (ℤ ⧸ Ideal.span {(n : ℤ)}) = n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let e : (ℤ ⧸ Ideal.span {(n : ℤ)}) ≃+* ZMod n := Int.quotientSpanNatEquivZMod n
  rw [Nat.card_congr e.toEquiv]
  exact Nat.card_zmod n

end OMA.S_mo_99930

theorem OMA.solution : type_of% @OMA.S_mo_99930.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R T O _ _ _ φ πR πT hsurj hcomp
    exact ⟨aug_ker_map φ πR πT hsurj hcomp, aug_ker_sq_map φ πR πT hsurj hcomp⟩
  · intro R T O _ _ _ e πR πT hcomp
    exact cong_ideal_equiv e πR πT hcomp
  · intro n hn
    have hcong := wiles_cong_ideal n hn
    refine ⟨wiles_cotangent_card n hn, hcong, ?_⟩
    rw [hcong]
    exact int_quot_span_card n hn
  · intro m k hm hk
    haveI : NeZero k := ⟨hk.ne'⟩
    have hsurj : Function.Surjective (wilesExtProj m k) := fun r => ⟨(r, 0), rfl⟩
    have hcomp : (wilesAug m).comp (wilesExtProj m k) = wilesExtAug m k := rfl
    have hsq_mem : ∀ (r : WilesModel m) (y : ZMod k),
        ((r, y) : WilesExt m k) ∈ (RingHom.ker (wilesExtAug m k)) ^ 2 ↔
          r ∈ (wilesAugIdeal m) ^ 2 ∧ y = 0 := by
      intro r y
      constructor
      · intro h
        let J : Ideal (WilesExt m k) :=
          { carrier := { p : WilesExt m k | p.1 ∈ (wilesAugIdeal m) ^ 2 ∧ p.2 = 0 }
            add_mem' := fun {a b} ha hb => ⟨Ideal.add_mem _ ha.1 hb.1, by
              show a.2 + b.2 = 0; rw [ha.2, hb.2, add_zero]⟩
            zero_mem' := ⟨Ideal.zero_mem _, rfl⟩
            smul_mem' := fun c {a} ha => ⟨by
              change c.1 * a.1 ∈ (wilesAugIdeal m) ^ 2
              exact Ideal.mul_mem_left _ c.1 ha.1, by
              change (wilesAug m c.1 : ZMod k) * a.2 + (wilesAug m a.1 : ZMod k) * c.2 = 0
              have hzero : wilesAug m a.1 = 0 := by
                have hle : (wilesAugIdeal m) ^ 2 ≤ wilesAugIdeal m :=
                  Ideal.pow_le_self (by norm_num)
                exact hle ha.1
              rw [ha.2, hzero]; simp⟩ }
        have hsub : (RingHom.ker (wilesExtAug m k)) ^ 2 ≤ J := by
          rw [sq, Ideal.mul_le]
          intro u hu v hv
          have hu1 : u.1 ∈ wilesAugIdeal m := hu
          have hv1 : v.1 ∈ wilesAugIdeal m := hv
          refine ⟨?_, ?_⟩
          · rw [sq]; exact Ideal.mul_mem_mul hu1 hv1
          · change (wilesAug m u.1 : ZMod k) * v.2 + (wilesAug m v.1 : ZMod k) * u.2 = 0
            change wilesAug m u.1 = 0 at hu1
            change wilesAug m v.1 = 0 at hv1
            rw [hu1, hv1]; simp
        exact hsub h
      · rintro ⟨hr, rfl⟩
        let inl : WilesModel m →+* WilesExt m k :=
          { toFun := fun s => (s, 0)
            map_one' := rfl
            map_mul' := fun a b => by
              change (a * b, (0 : ZMod k)) =
                (a * b, (wilesAug m a : ZMod k) * 0 + (wilesAug m b : ZMod k) * 0)
              simp
            map_zero' := rfl
            map_add' := fun a b => by
              change (a + b, (0 : ZMod k)) = (a + b, (0 : ZMod k) + 0)
              simp }
        have hmem_map : ∀ s ∈ (wilesAugIdeal m) ^ 2, inl s ∈
            (RingHom.ker (wilesExtAug m k)) ^ 2 := by
          intro s hs
          rw [sq] at hs ⊢
          refine Submodule.mul_induction_on hs ?_ ?_
          · intro u hu v hv
            rw [map_mul]
            exact Ideal.mul_mem_mul hu hv
          · intro u v hu hv
            rw [map_add]
            exact Ideal.add_mem _ hu hv
        exact hmem_map r hr
    let mkM := Ideal.Quotient.mk ((wilesAugIdeal m) ^ 2)
    let mkE := Ideal.Quotient.mk ((RingHom.ker (wilesExtAug m k)) ^ 2)
    let g : cotangent (wilesAug m) × ZMod k → cotangent (wilesExtAug m k) := fun ⟨q, y⟩ =>
      ⟨mkE (q.val.out, y), by
        rcases q.property with ⟨r, hr, hrq⟩
        have hdiff : q.val.out - r ∈ (wilesAugIdeal m) ^ 2 := by
          have : mkM q.val.out = mkM r := by
            change Ideal.Quotient.mk _ q.val.out = Ideal.Quotient.mk _ r
            exact (Quotient.out_eq q.val).trans hrq.symm
          exact Ideal.Quotient.eq.mp this
        have hrm : q.val.out ∈ wilesAugIdeal m := by
          have hle : (wilesAugIdeal m) ^ 2 ≤ wilesAugIdeal m := Ideal.pow_le_self (by norm_num)
          have := Ideal.add_mem _ (hle hdiff) hr
          simpa using this
        exact ⟨(q.val.out, y), hrm, rfl⟩⟩
    have hbij : Function.Bijective g := by
      constructor
      · rintro ⟨q1, y1⟩ ⟨q2, y2⟩ heq
        have hq : mkE ((q1.val.out, y1) : WilesExt m k) =
            mkE ((q2.val.out, y2) : WilesExt m k) := congrArg Subtype.val heq
        have hmem := Ideal.Quotient.eq.mp hq
        have hsub : ((q1.val.out, y1) : WilesExt m k) - ((q2.val.out, y2) : WilesExt m k) =
            ((q1.val.out - q2.val.out, y1 - y2) : WilesExt m k) := rfl
        have hmem' := (hsq_mem (q1.val.out - q2.val.out) (y1 - y2)).mp (hsub ▸ hmem)
        apply Prod.ext
        · apply Subtype.ext
          have h1 : mkM q1.val.out = mkM q2.val.out := Ideal.Quotient.eq.mpr hmem'.1
          exact (Quotient.out_eq q1.val).symm.trans (h1.trans (Quotient.out_eq q2.val))
        · exact sub_eq_zero.mp hmem'.2
      · rintro ⟨q, hq⟩
        rcases hq with ⟨⟨r, y⟩, hry, rfl⟩
        refine ⟨(⟨mkM r, ⟨r, hry, rfl⟩⟩, y), Subtype.ext ?_⟩
        change mkE (((mkM r).out, y) : WilesExt m k) = mkE ((r, y) : WilesExt m k)
        refine Ideal.Quotient.eq.mpr ?_
        have hsub : (((mkM r).out, y) : WilesExt m k) - ((r, y) : WilesExt m k) =
            (((mkM r).out - r, 0) : WilesExt m k) :=
          Prod.ext rfl (sub_self y)
        exact (hsub.symm ▸ (hsq_mem ((mkM r).out - r) 0).mpr
          ⟨Ideal.Quotient.eq.mp (Quotient.out_eq (mkM r)), rfl⟩)
    have hcard : Nat.card (cotangent (wilesExtAug m k)) = m * k := by
      rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_prod,
        wiles_cotangent_card m hm, Nat.card_zmod k]
    have hcong_card : Nat.card (ℤ ⧸ wilesCongIdeal m) = m := by
      rw [wiles_cong_ideal m hm]
      exact int_quot_span_card m hm
    refine ⟨hsurj, hcomp, hcard, ?_⟩
    rw [hcard, hcong_card]
    constructor
    · intro hbij_p
      have hk1 : k = 1 := by
        by_contra hk_ne
        have hsub : Subsingleton (ZMod k) := by
          refine ⟨fun y1 y2 => ?_⟩
          have heq : ((0, y1) : WilesExt m k) = (0, y2) :=
            hbij_p.1 (rfl : wilesExtProj m k (0, y1) = wilesExtProj m k (0, y2))
          exact congrArg Prod.snd heq
        have := Nat.card_zmod k
        have hle1 : Nat.card (ZMod k) ≤ 1 := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      rw [hk1, mul_one]
    · intro hle
      have hk1 : k = 1 := by nlinarith
      subst hk1
      refine ⟨?_, hsurj⟩
      intro a b hab
      exact Prod.ext hab (Subsingleton.elim a.2 b.2)
