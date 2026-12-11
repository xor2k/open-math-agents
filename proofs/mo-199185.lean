import OMAStatements.S_mo_199185
open Polynomial

namespace OMA.Helper199185

lemma res_map (f : ℤ[X]) (hp : (OMA.S_mo_199185.removeZeroRoots f).Monic) :
    (OMA.S_mo_199185.rootQuotientPolynomial f).map (algebraMap ℚ ℂ) =
      (((OMA.S_mo_199185.removeZeroRoots f).map (algebraMap ℚ ℂ)).roots.map
        (fun α => ((OMA.S_mo_199185.removeZeroRoots f).map (algebraMap ℚ ℂ)).comp (X * C α))).prod := by
  unfold OMA.S_mo_199185.rootQuotientPolynomial
  simp only []
  generalize OMA.S_mo_199185.removeZeroRoots f = p at hp ⊢
  set P := p.map (algebraMap ℚ ℂ) with hP
  set ψ : ℚ[X] →+* ℂ[X] := mapRingHom (algebraMap ℚ ℂ)
  have hψ : Function.Injective ψ := Polynomial.map_injective _ (algebraMap ℚ ℂ).injective
  change ψ _ = _
  rw [← resultant_map_map]
  have h1 : (p.map C).map ψ = P.map C := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext x : 1
    simp [ψ]
  have h2 : ((p.map C).comp (C X * X)).map ψ = (P.map C).comp (C X * X) := by
    rw [Polynomial.map_comp, h1]
    simp [ψ]
  have hdeg : (p.map C).natDegree = (P.map C).natDegree := by
    rw [← h1, natDegree_map_eq_of_injective hψ]
  rw [h1, h2, hdeg]
  have hPm : P.Monic := hp.map _
  have hsplit : (P.map C).Splits := (IsAlgClosed.splits P).map _
  rw [resultant_eq_prod_eval _ _ _ (by rw [← h2]; exact natDegree_map_le) hsplit]
  rw [(IsAlgClosed.splits P).roots_map, (hPm.map C).leadingCoeff, one_pow, one_mul, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro α _
  simp only [Function.comp_apply, eval_comp, eval_mul, eval_C, eval_X, eval_map]
  rw [comp, mul_comm]

lemma totient_odd (n : ℕ) : Odd n → n ≤ n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp ha =>
    intro hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rw [Nat.totient_prime_pow hp ha]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : p ≤ (p-1)^2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p-3, by omega⟩
      simp only [show q + 3 - 1 = q + 2 by omega]; nlinarith
    have h2 : p^b ≤ p^b * p^b := Nat.le_mul_of_pos_left _ (by positivity)
    calc p^(b+1) = p^b * p := pow_succ _ _
      _ ≤ (p^b * p^b) * (p-1)^2 := Nat.mul_le_mul h2 h1
      _ = (p^b * (p-1))^2 := by ring
  | zero => intro h; simp at h
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hoa) (ihb hob)

lemma totient_bound (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨a, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hcop : Nat.Coprime (2 ^ a) r := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hr)
  rw [Nat.totient_mul hcop, mul_pow]
  have hr' := totient_odd r hr
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp; omega
  rw [Nat.totient_prime_pow Nat.prime_two ha]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a-1, by omega⟩
  simp only [Nat.add_sub_cancel, show (2:ℕ) - 1 = 1 from rfl, mul_one]
  have : 2 ^ (b+1) ≤ 2 * (2^b)^2 := by
    rw [pow_succ, ← pow_mul]
    have : 2^b ≤ 2^(b*2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc 2 ^ (b+1) * r ≤ (2 * (2^b)^2) * r.totient ^ 2 := Nat.mul_le_mul this hr'
    _ = _ := by ring

lemma distinct_part (f : ℤ[X]) (R : ℚ[X]) (Q : ℂ[X]) (n : ℕ) (hQm : Q.Monic)
    (hQ0 : Q.eval 0 ≠ 0)
    (hF : f.map (Int.castRingHom ℂ) = Q * X ^ n)
    (heval : ∀ ζ : ℂ, aeval ζ R = 0 ↔ ∃ α ∈ Q.roots, Q.eval (ζ * α) = 0)
    (hR0 : R ≠ 0) (hRdeg : R.natDegree ≤ f.natDegree ^ 2)
    (hcyc : ∀ (m : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ m → 0 < m →
      (cyclotomic m ℚ ∣ R ↔ aeval ζ R = 0)) :
    (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ (f.map (Int.castRingHom ℂ)).IsRoot α ∧
      (f.map (Int.castRingHom ℂ)).IsRoot β ∧ α ≠ β ∧ ∃ k : ℕ, 0 < k ∧ (α / β) ^ k = 1) ↔
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 2 * f.natDegree ^ 4 ∧ cyclotomic k ℚ ∣ R := by
  have hroot : ∀ α : ℂ, α ≠ 0 → ((f.map (Int.castRingHom ℂ)).IsRoot α ↔ α ∈ Q.roots) := by
    intro α hα
    rw [mem_roots hQm.ne_zero, hF]
    simp [hα]
  have hne : ∀ α ∈ Q.roots, α ≠ 0 := by
    rintro α hα rfl
    exact hQ0 ((mem_roots hQm.ne_zero).mp hα)
  constructor
  · rintro ⟨α, β, hα, hβ, hrα, hrβ, hab, k, hk, hk1⟩
    set ζ := α / β
    have hm : 0 < orderOf ζ := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hk1⟩)
    have hprim : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
    have hm1 : orderOf ζ ≠ 1 := by
      intro h1
      rw [orderOf_eq_one_iff, div_eq_one_iff_eq hβ] at h1
      exact hab h1
    have hdvd : cyclotomic (orderOf ζ) ℚ ∣ R := by
      rw [hcyc _ ζ hprim hm, heval]
      refine ⟨β, (hroot β hβ).mp hrβ, ?_⟩
      rw [div_mul_cancel₀ α hβ]
      exact (mem_roots hQm.ne_zero).mp ((hroot α hα).mp hrα)
    refine ⟨orderOf ζ, by omega, ?_, hdvd⟩
    have h1 := natDegree_le_of_dvd hdvd hR0
    rw [natDegree_cyclotomic] at h1
    have h2 := totient_bound (orderOf ζ)
    have h3 : (orderOf ζ).totient ^ 2 ≤ (f.natDegree ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (h1.trans hRdeg) 2
    have h4 : (f.natDegree ^ 2) ^ 2 = f.natDegree ^ 4 := by ring
    rw [h4] at h3
    omega
  · rintro ⟨k, hk2, -, hdvd⟩
    have hk0 : 0 < k := by omega
    have hprim := Complex.isPrimitiveRoot_exp k hk0.ne'
    set ζ := Complex.exp (2 * Real.pi * Complex.I / k)
    obtain ⟨α, hαr, hζα⟩ := (heval ζ).mp ((hcyc k ζ hprim hk0).mp hdvd)
    have hα := hne α hαr
    have hζ0 : ζ ≠ 0 := hprim.ne_zero hk0.ne'
    have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
    refine ⟨ζ * α, α, mul_ne_zero hζ0 hα, hα, ?_, (hroot α hα).mpr hαr, ?_, k, hk0, ?_⟩
    · rw [hroot _ (mul_ne_zero hζ0 hα), mem_roots hQm.ne_zero]; exact hζα
    · intro h
      apply hζ1
      have : ζ * α = 1 * α := by rw [one_mul]; exact h
      exact mul_right_cancel₀ hα this
    · rw [mul_div_cancel_right₀ _ hα]; exact hprim.pow_eq_one

lemma mult_part (p : ℚ[X]) (Q : ℂ[X]) (n : ℕ) (F : ℂ[X]) (hQm : Q.Monic)
    (hQ0 : Q.eval 0 ≠ 0) (hP : p.map (algebraMap ℚ ℂ) = Q)
    (hF : F = Q * X ^ n) :
    (∃ α : ℂ, α ≠ 0 ∧ F.IsRoot α ∧ F.derivative.IsRoot α) ↔ ¬ Squarefree p := by
  have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hQm.ne_zero (pow_ne_zero _ X_ne_zero)
  have hmul : ∀ α : ℂ, α ≠ 0 → rootMultiplicity α F = rootMultiplicity α Q := by
    intro α hα
    rw [hF, rootMultiplicity_mul (hF ▸ hF0), rootMultiplicity_eq_zero (p := X ^ n) (by simp [hα]),
      add_zero]
  rw [← PerfectField.separable_iff_squarefree, ← separable_map (algebraMap ℚ ℂ), hP,
    ← nodup_roots_iff_of_splits hQm.ne_zero (IsAlgClosed.splits Q), Multiset.nodup_iff_count_le_one]
  push_neg
  simp only [count_roots]
  constructor
  · rintro ⟨α, hα, h1, h2⟩
    refine ⟨α, ?_⟩
    rw [← hmul α hα]
    exact (one_lt_rootMultiplicity_iff_isRoot hF0).mpr ⟨h1, h2⟩
  · rintro ⟨α, hα⟩
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hQ0 ((one_lt_rootMultiplicity_iff_isRoot hQm.ne_zero).mp hα).1
    rw [← hmul α hα0] at hα
    exact ⟨α, hα0, (one_lt_rootMultiplicity_iff_isRoot hF0).mp hα⟩

end OMA.Helper199185

open OMA.Helper199185 in
theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  intro f cM hf
  have hfac : f.reverse.reverse * X ^ f.natTrailingDegree = f := by
    have h := f.mirror_mirror
    rw [mirror, mirror_natTrailingDegree, mirror, reverse_mul_X_pow] at h
    exact h
  set q := f.reverse.reverse with hq
  set n := f.natTrailingDegree
  have hp : OMA.S_mo_199185.removeZeroRoots f = q.map (Int.castRingHom ℚ) := rfl
  have hqm : q.Monic := by
    have := hf.leadingCoeff; rw [← hfac, leadingCoeff_mul_X_pow] at this; exact this
  have hpm : (OMA.S_mo_199185.removeZeroRoots f).Monic := by rw [hp]; exact hqm.map _
  have hqdeg : q.natDegree ≤ f.natDegree :=
    (reverse_natDegree_le _).trans (reverse_natDegree_le _)
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hq, coeff_zero_reverse, reverse_leadingCoeff]
    exact mt trailingCoeff_eq_zero.mp hf.ne_zero
  set Q := q.map (Int.castRingHom ℂ) with hQ
  have hP : (OMA.S_mo_199185.removeZeroRoots f).map (algebraMap ℚ ℂ) = Q := by
    rw [hp, Polynomial.map_map]; congr 1
  have hF : f.map (Int.castRingHom ℂ) = Q * X ^ n := by
    conv_lhs => rw [← hfac]
    simp [Polynomial.map_mul, hQ]
  have hQm : Q.Monic := hqm.map _
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, hQ, coeff_map]; simpa using hq0
  have hQdeg : Q.natDegree ≤ f.natDegree := by
    rw [hQ, natDegree_map_eq_of_injective (RingHom.injective_int _)]; exact hqdeg
  set R := OMA.S_mo_199185.rootQuotientPolynomial f
  have hR : R.map (algebraMap ℚ ℂ) = (Q.roots.map (fun α => Q.comp (X * C α))).prod := by
    rw [res_map f hpm, hP]
  have heval : ∀ ζ : ℂ, aeval ζ R = 0 ↔ ∃ α ∈ Q.roots, Q.eval (ζ * α) = 0 := by
    intro ζ
    rw [← eval_map_algebraMap, hR, eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.map_map, Multiset.mem_map]
    simp only [Function.comp_apply, eval_comp, eval_mul, eval_X, eval_C, mul_comm ζ]
  have hR0 : R ≠ 0 := by
    intro h
    have h2 := hR
    rw [h, Polynomial.map_zero, eq_comm, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
    obtain ⟨α, _, hα⟩ := h2
    apply hQ0
    have := congrArg (eval 0) hα
    simpa [eval_comp] using this
  have hRdeg : R.natDegree ≤ f.natDegree ^ 2 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), hR]
    refine (natDegree_multiset_prod_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ Q.natDegree ?_).trans ?_
    · intro x hx
      obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Function.comp_apply]
      refine natDegree_comp_le.trans ?_
      have : (X * C α).natDegree ≤ 1 := by compute_degree
      nlinarith
    · rw [Multiset.card_map, smul_eq_mul, sq]
      exact Nat.mul_le_mul ((card_roots' Q).trans hQdeg) hQdeg
  have hcyc : ∀ (m : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ m → 0 < m →
      (cyclotomic m ℚ ∣ R ↔ aeval ζ R = 0) := by
    intro m ζ h hm
    rw [cyclotomic_eq_minpoly_rat h hm]
    exact ⟨fun ⟨c, hc⟩ => by rw [hc, map_mul, minpoly.aeval, zero_mul],
      fun h0 => minpoly.dvd ℚ ζ h0⟩
  have hD := distinct_part f R Q n hQm hQ0 hF heval hR0 hRdeg hcyc
  have hM := mult_part _ Q n _ hQm hQ0 hP hF
  rw [← hD, ← hM]
  unfold OMA.S_mo_199185.HasRootOfUnityQuotient
  simp only []
  constructor
  · rintro ⟨α, β, hα, hβ, hrα, hrβ, hor, k, hk, hk1⟩
    rcases hor with hab | ⟨hc, hd⟩
    · exact Or.inr ⟨α, β, hα, hβ, hrα, hrβ, hab, k, hk, hk1⟩
    · exact Or.inl ⟨hc, α, hα, hrα, hd⟩
  · rintro (⟨hc, α, hα, hrα, hd⟩ | ⟨α, β, hα, hβ, hrα, hrβ, hab, k, hk, hk1⟩)
    · exact ⟨α, α, hα, hα, hrα, hrα, Or.inr ⟨hc, hd⟩, 1, one_pos, by rw [div_self hα, one_pow]⟩
    · exact ⟨α, β, hα, hβ, hrα, hrβ, Or.inl hab, k, hk, hk1⟩
