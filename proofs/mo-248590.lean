import OMAStatements.S_mo_248590
import Mathlib

open OMA.S_mo_248590

private lemma signInv_monomial {k : Type*} [CommRing k] (d : Fin 2 →₀ ℕ) (c : k) :
    signInv k (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d ((-1 : k) ^ (d 0 + d 1) * c) := by
  unfold signInv
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  rw [show (-MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 =
        MvPolynomial.C ((-1 : k) ^ d 0) * MvPolynomial.X 0 ^ d 0 by
      rw [show (-MvPolynomial.X 0 : MvPolynomial (Fin 2) k) = MvPolynomial.C (-1) * MvPolynomial.X 0 by
        simp, mul_pow, map_pow]]
  rw [show (-MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ d 1 =
        MvPolynomial.C ((-1 : k) ^ d 1) * MvPolynomial.X 1 ^ d 1 by
      rw [show (-MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = MvPolynomial.C (-1) * MvPolynomial.X 1 by
        simp, mul_pow, map_pow]]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two,
    pow_add, map_mul, map_mul]
  ring

private lemma monomial_even_in_range {k : Type*} [CommRing k] (d : Fin 2 →₀ ℕ) (c : k)
    (he : Even (d 0 + d 1)) :
    MvPolynomial.monomial d c ∈ (a1Map k).range := by
  have heq : MvPolynomial.monomial d c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    ring
  rw [heq]
  have hC : MvPolynomial.C c ∈ (a1Map k).range := ⟨MvPolynomial.C c, by simp [a1Map]⟩
  have hx02 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 ∈ (a1Map k).range :=
    ⟨MvPolynomial.X 0, by simp [a1Map]⟩
  have hxy : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 ∈ (a1Map k).range :=
    ⟨MvPolynomial.X 1, by simp [a1Map]⟩
  have hx12 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 ∈ (a1Map k).range :=
    ⟨MvPolynomial.X 2, by simp [a1Map]⟩
  have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 * MvPolynomial.X 1 ^ d 1 ∈
      (a1Map k).range := by
    by_cases h0 : Even (d 0)
    · obtain ⟨a, ha⟩ := h0
      have h1 : Even (d 1) := by obtain ⟨t, ht⟩ := he; exact ⟨t - a, by omega⟩
      obtain ⟨b, hb⟩ := h1
      rw [ha, hb, ← two_mul, ← two_mul, pow_mul, pow_mul]
      exact (a1Map k).range.mul_mem ((a1Map k).range.pow_mem hx02 a) ((a1Map k).range.pow_mem hx12 b)
    · have ho0 : Odd (d 0) := Nat.not_even_iff_odd.mp h0
      obtain ⟨a, ha⟩ := ho0
      have ho1 : Odd (d 1) := by obtain ⟨t, ht⟩ := he; exact ⟨t - a - 1, by omega⟩
      obtain ⟨b, hb⟩ := ho1
      have hrw : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ d 0 * MvPolynomial.X 1 ^ d 1 =
          ((MvPolynomial.X 0 ^ 2) ^ a * (MvPolynomial.X 1 ^ 2) ^ b) *
            (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        rw [ha, hb, ← pow_mul, ← pow_mul]; ring
      rw [hrw]
      exact (a1Map k).range.mul_mem
        ((a1Map k).range.mul_mem ((a1Map k).range.pow_mem hx02 a) ((a1Map k).range.pow_mem hx12 b))
        hxy
  rw [mul_assoc]
  exact (a1Map k).range.mul_mem hC hmon

private lemma a1_coeff_inj {k : Type*} [CommRing k] (a b c : ℕ) :
    ∀ p : MvPolynomial (Fin 3) k,
      (∀ d ∈ p.support, d 1 ≤ 1) → a1Map k p = 0 → p = 0 := by
  intro p hdeg hp0
  by_contra hne
  have hex : ∃ d ∈ p.support, MvPolynomial.coeff d p ≠ 0 := by
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hne
    exact ⟨d, hd, MvPolynomial.mem_support_iff.mp hd⟩
  obtain ⟨d, hd, hcd⟩ := hex
  have hval : MvPolynomial.coeff (Finsupp.single 0 (2 * d 0 + d 1) + Finsupp.single 1 (d 1 + 2 * d 2))
      (a1Map k p) = MvPolynomial.coeff d p := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
    · have hmon : a1Map k (MvPolynomial.monomial d (MvPolynomial.coeff d p)) =
          MvPolynomial.monomial (Finsupp.single 0 (2 * d 0 + d 1) + Finsupp.single 1 (d 1 + 2 * d 2))
            (MvPolynomial.coeff d p) := by
        unfold a1Map
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
        rw [← pow_mul, mul_pow, ← pow_mul]
        ring
      rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro e he hed
      have he1 : e 1 ≤ 1 := hdeg e he
      have hd1 : d 1 ≤ 1 := hdeg d hd
      have hmon : a1Map k (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
          MvPolynomial.monomial (Finsupp.single 0 (2 * e 0 + e 1) + Finsupp.single 1 (e 1 + 2 * e 2))
            (MvPolynomial.coeff e p) := by
        unfold a1Map
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
        rw [← pow_mul, mul_pow, ← pow_mul]
        ring
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have h0 := congrFun (congrArg DFunLike.coe heq) 0
      have h1 := congrFun (congrArg DFunLike.coe heq) 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
      apply hed; apply Finsupp.ext; intro i; fin_cases i
      · change e 0 = d 0; omega
      · change e 1 = d 1; omega
      · change e 2 = d 2; omega
    · intro hnot; exact absurd hd hnot
  rw [hp0, MvPolynomial.coeff_zero] at hval
  exact hcd hval.symm

theorem OMA.solution : type_of% @OMA.S_mo_248590.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    apply MvPolynomial.algHom_ext; intro i
    simp [signInv]
  · intro k _ h2
    have hinv_iff : ∀ p : MvPolynomial (Fin 2) k,
        signInv k p = p ↔ ∀ d ∈ p.support, Even (d 0 + d 1) := by
      intro p
      constructor
      · intro hp d hd
        have hc := congrArg (MvPolynomial.coeff d) hp
        conv_lhs at hc => rw [p.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single d] at hc
        · rw [signInv_monomial, MvPolynomial.coeff_monomial, if_pos rfl] at hc
          by_contra hnot
          have ho : Odd (d 0 + d 1) := Nat.not_even_iff_odd.mp hnot
          rw [ho.neg_one_pow, neg_one_mul] at hc
          have h2c : (2 : k) * MvPolynomial.coeff d p = 0 := by linear_combination -hc
          have hc0 : MvPolynomial.coeff d p = 0 := (mul_eq_zero.mp h2c).resolve_left h2
          exact MvPolynomial.mem_support_iff.mp hd hc0
        · intro e _ hed
          rw [signInv_monomial, MvPolynomial.coeff_monomial, if_neg hed]
        · intro hnot; exact absurd hd hnot
      · intro hall
        conv_lhs => rw [p.as_sum]
        conv_rhs => rw [p.as_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro d hd
        rw [signInv_monomial, (hall d hd).neg_one_pow, one_mul]
    have hrange : (a1Map k).range = invSubalg k := by
      apply le_antisymm
      · rintro _ ⟨q, rfl⟩
        change signInv k (a1Map k q) = a1Map k q
        have hcomp : (signInv k).comp (a1Map k) = a1Map k := by
          apply MvPolynomial.algHom_ext; intro i
          fin_cases i <;> simp [signInv, a1Map]
        exact AlgHom.congr_fun hcomp q
      · intro p hp
        rw [p.as_sum]
        refine (a1Map k).range.sum_mem ?_
        intro d hd
        exact monomial_even_in_range d _ ((hinv_iff p).mp hp d hd)
    have hred : ∀ p : MvPolynomial (Fin 3) k,
        ∃ q : MvPolynomial (Fin 3) k,
          (∀ d ∈ q.support, d 1 ≤ 1) ∧ p - q ∈ Ideal.span {a1Poly k} := by
      intro p
      have hmon : ∀ (d : Fin 3 →₀ ℕ) (c : k),
          ∃ q : MvPolynomial (Fin 3) k,
            (∀ e ∈ q.support, e 1 ≤ 1) ∧ MvPolynomial.monomial d c - q ∈ Ideal.span {a1Poly k} := by
        intro d c
        have hpow : ∀ n : ℕ, ∃ (a b : ℕ),
            (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ n -
              (MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ a * MvPolynomial.X 1 ^ b) ∈
              Ideal.span {a1Poly k} ∧ b ≤ 1 := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            by_cases hlt : n ≤ 1
            · exact ⟨0, n, by simp, hlt⟩
            · obtain ⟨a, b, hab, hb⟩ := ih (n - 2) (by omega)
              refine ⟨a + 1, b, ?_, hb⟩
              have hstep : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ n -
                  MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 2 ^ (a + 1) * MvPolynomial.X 1 ^ b =
                  -(MvPolynomial.X 1 ^ (n - 2) * a1Poly k) +
                  (MvPolynomial.X 0 * MvPolynomial.X 2) *
                    (MvPolynomial.X 1 ^ (n - 2) - MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ a * MvPolynomial.X 1 ^ b) := by
                have hn2 : n = (n - 2) + 2 := by omega
                conv_lhs => rw [hn2]
                unfold a1Poly; rw [pow_add, pow_succ, pow_succ]; ring
              rw [hstep]
              exact (Ideal.span {a1Poly k}).add_mem
                ((Ideal.span {a1Poly k}).neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
                (Ideal.mul_mem_left _ _ hab)
        obtain ⟨a, b, hab, hb⟩ := hpow (d 1)
        let e : Fin 3 →₀ ℕ :=
          Finsupp.single 0 (d 0 + a) + Finsupp.single 1 b + Finsupp.single 2 (d 2 + a)
        refine ⟨MvPolynomial.monomial e c, ?_, ?_⟩
        · intro f hf
          have hfe : f = e := by
            by_contra hne
            have := MvPolynomial.mem_support_iff.mp hf
            rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)] at this
            exact this rfl
          rw [hfe]
          simp only [e, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add]
          exact hb
        · have hdiff : MvPolynomial.monomial d c - MvPolynomial.monomial e c =
              (MvPolynomial.C c * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 2 ^ d 2) *
                (MvPolynomial.X 1 ^ d 1 -
                  MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ a * MvPolynomial.X 1 ^ b) := by
            rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
              Finsupp.prod_fintype _ _ (fun _ => by simp),
              Finsupp.prod_fintype _ _ (fun _ => by simp),
              Fin.prod_univ_three, Fin.prod_univ_three]
            simp only [e, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, zero_add]
            rw [pow_add, pow_add]; ring
          rw [hdiff]
          exact Ideal.mul_mem_left _ _ hab
      rw [p.as_sum]
      induction p.support using Finset.induction_on with
      | empty => exact ⟨0, by simp, by simp⟩
      | insert d s hd ih =>
        obtain ⟨q1, hq1, h1⟩ := hmon d (MvPolynomial.coeff d p)
        obtain ⟨q2, hq2, h2⟩ := ih
        refine ⟨q1 + q2, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_union.mp (Finsupp.support_add he) with he1 | he2
          · exact hq1 e he1
          · exact hq2 e he2
        · rw [Finset.sum_insert hd,
            show MvPolynomial.monomial d (MvPolynomial.coeff d p) +
                ∑ x ∈ s, MvPolynomial.monomial x (MvPolynomial.coeff x p) - (q1 + q2) =
              (MvPolynomial.monomial d (MvPolynomial.coeff d p) - q1) +
                (∑ x ∈ s, MvPolynomial.monomial x (MvPolynomial.coeff x p) - q2) by ring]
          exact (Ideal.span {a1Poly k}).add_mem h1 h2
    have hker : RingHom.ker (a1Map k).toRingHom = Ideal.span {a1Poly k} := by
      apply le_antisymm
      · intro p hp
        obtain ⟨q, hq, hdiff⟩ := hred p
        have hq_mem : a1Map k q = 0 := by
          have hmem : a1Map k (p - q) = 0 := by
            have hle : Ideal.span {a1Poly k} ≤ RingHom.ker (a1Map k).toRingHom :=
              Ideal.span_le.mpr (by rintro _ rfl; simp [RingHom.mem_ker, a1Map, a1Poly]; ring)
            exact hle hdiff
          have hp0 : a1Map k p = 0 := hp
          rw [map_sub, hp0, zero_sub, neg_eq_zero] at hmem
          exact hmem
        have hq0 : q = 0 := a1_coeff_inj 0 0 0 q hq hq_mem
        rw [hq0, sub_zero] at hdiff
        exact hdiff
      · refine Ideal.span_le.mpr ?_
        rintro _ rfl
        simp [RingHom.mem_ker, a1Map, a1Poly]; ring
    let f : MvPolynomial (Fin 3) k →ₐ[k] invSubalg k :=
      (a1Map k).codRestrict (invSubalg k) (fun q => by rw [← hrange]; exact ⟨q, rfl⟩)
    let φ : (MvPolynomial (Fin 3) k ⧸ Ideal.span {a1Poly k}) →ₐ[k] invSubalg k :=
      Ideal.Quotient.liftₐ (Ideal.span {a1Poly k}) f (fun p hp => by
        have h0 : a1Map k p = 0 := by rw [← hker] at hp; exact hp
        exact Subtype.ext h0)
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply (Ideal.Quotient.eq).mpr
        rw [← hker, RingHom.mem_ker]
        have h1 : a1Map k a = a1Map k b := congrArg Subtype.val hxy
        change a1Map k (a - b) = 0
        rw [map_sub, h1, sub_self]
      · rintro ⟨y, hy⟩
        rw [← hrange] at hy
        obtain ⟨a, ha⟩ := hy
        exact ⟨Ideal.Quotient.mk _ a, Subtype.ext ha⟩
    exact ⟨hinv_iff, hrange, hker, ⟨AlgEquiv.ofBijective φ hbij⟩⟩
  · intro k _
    refine ⟨by simp [a1Poly], fun i => ?_⟩
    fin_cases i <;>
      simp [a1Poly, map_sub, Derivation.leibniz, pow_two, smul_eq_mul, MvPolynomial.pderiv_X]
