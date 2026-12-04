import OMAStatements.S_mo_306297

open OMA.S_mo_306297
open NumberField Ideal Module InfinitePlace UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors BigOperators

namespace OMA.Mo306297

variable (K : Type*) [Field K] [NumberField K]

abbrev Pr := {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}

noncomputable def rationalPrime (P : Pr K) : ℕ := absNorm (under ℤ P.val)

lemma rationalPrime_prime (P : Pr K) : (rationalPrime K P).Prime := by
  let : P.val.IsPrime := P.property.1
  let : NeZero P.val := ⟨P.property.2⟩
  exact Nat.absNorm_under_prime P.val

lemma slot_exists (q : ℕ) :
    ∃ e : {P : Pr K // rationalPrime K P = q} → Fin (finrank ℚ K),
      Function.Injective e := by
  classical
  by_cases hq : q.Prime
  · let Q : Ideal ℤ := Ideal.span {(q : ℤ)}
    have hqn : Q ≠ ⊥ := by simpa [Q] using hq.ne_zero
    let : Fact q.Prime := ⟨hq⟩
    let : Q.IsMaximal := Int.ideal_span_isMaximal_of_prime q
    let S := IsDedekindDomain.primesOverFinset Q (𝓞 K)
    have hS : S.card ≤ finrank ℚ K :=
      Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hqn
    let g : {P : Pr K // rationalPrime K P = q} → S := fun P =>
      ⟨P.val.val, by
        change P.val.val ∈ IsDedekindDomain.primesOverFinset Q (𝓞 K)
        rw [IsDedekindDomain.mem_primesOverFinset_iff hqn]
        refine ⟨P.val.property.1, ?_⟩
        have h := Int.liesOver_span_absNorm P.val.val
        have hp : rationalPrime K P.val = q := P.property
        simpa only [Q, ← hp, rationalPrime] using h⟩
    refine ⟨fun P => Fin.castLE hS (S.equivFin (g P)), ?_⟩
    intro P P' h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : S => x.val) (S.equivFin.injective (Fin.castLE_injective hS h))
  · let : IsEmpty {P : Pr K // rationalPrime K P = q} :=
      ⟨fun P => hq (P.property ▸ rationalPrime_prime K P.val)⟩
    exact ⟨fun P => isEmptyElim P, fun P => isEmptyElim P⟩

noncomputable def slot (P : Pr K) : Fin (finrank ℚ K) :=
  (slot_exists K (rationalPrime K P)).choose ⟨P, rfl⟩

lemma prime_eq_of_slots (P Q : Pr K)
    (h : rationalPrime K P = rationalPrime K Q) (h' : slot K P = slot K Q) :
    P = Q := by
  have hs (q : ℕ) (X : {P : Pr K // rationalPrime K P = q}) :
      slot K X.val = (slot_exists K q).choose X := by
    rcases X with ⟨X, hX⟩
    subst q
    rfl
  exact congrArg Subtype.val ((slot_exists K (rationalPrime K Q)).choose_spec
    ((hs _ ⟨P, h⟩).symm.trans (h'.trans (hs _ ⟨Q, rfl⟩))))

noncomputable def entry (P : Pr K) (i : Fin (finrank ℚ K)) : ℕ :=
  if slot K P = i then rationalPrime K P else 1

noncomputable def encode (m : Multiset (Pr K)) (i : Fin (finrank ℚ K)) : ℕ :=
  (m.map (fun P => entry K P i)).prod

lemma entry_ne_zero (P : Pr K) (i : Fin (finrank ℚ K)) : entry K P i ≠ 0 := by
  unfold entry
  split
  · exact (rationalPrime_prime K P).ne_zero
  · decide

lemma encode_ne_zero (m : Multiset (Pr K)) (i : Fin (finrank ℚ K)) :
    encode K m i ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [encode]
  | cons P m ih =>
    simpa only [encode, Multiset.map_cons, Multiset.prod_cons] using
      mul_ne_zero (entry_ne_zero K P i) ih

lemma encode_factorization (m : Multiset (Pr K)) (P : Pr K) :
    (encode K m (slot K P)).factorization (rationalPrime K P) = m.count P := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [encode]
  | cons Q m ih =>
    have he : encode K (Q ::ₘ m) (slot K P) =
        entry K Q (slot K P) * encode K m (slot K P) := by simp [encode]
    rw [he, Nat.factorization_mul (entry_ne_zero K Q _) (encode_ne_zero K m _),
      Finsupp.add_apply, ih, Multiset.count_cons]
    by_cases h : Q = P
    · subst Q
      simp [entry, (rationalPrime_prime K P).factorization_self, Nat.add_comm]
    · have hfac : (entry K Q (slot K P)).factorization (rationalPrime K P) = 0 := by
        by_cases hs : slot K Q = slot K P
        · have hn : rationalPrime K Q ≠ rationalPrime K P :=
            fun heq => h (prime_eq_of_slots K Q P heq hs)
          simp [entry, hs, (rationalPrime_prime K Q).factorization, Ne.symm hn]
        · simp [entry, hs]
      simp [hfac, Ne.symm h]

lemma encode_injective : Function.Injective (encode K) := by
  intro m m' h
  classical
  apply Multiset.ext.mpr
  intro P
  rw [← encode_factorization K m P, ← encode_factorization K m' P, h]

lemma encode_prod (m : Multiset (Pr K)) :
    (∏ i, encode K m i) = (m.map (rationalPrime K)).prod := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [encode]
  | cons P m ih =>
    have hentry : (∏ i, entry K P i) = rationalPrime K P := by
      simp [entry, eq_comm (a := slot K P), Finset.prod_ite_eq']
    simp only [encode, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [Finset.prod_mul_distrib, hentry, ih]

lemma encode_prod_dvd (m : Multiset (Pr K)) :
    (∏ i, encode K m i) ∣ absNorm (m.map Subtype.val).prod := by
  rw [encode_prod]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons P m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    exact Nat.mul_dvd_mul (Int.absNorm_under_dvd_absNorm P.val) ih

noncomputable def idealFactors (I : (Ideal (𝓞 K))⁰) : Multiset (Pr K) :=
  (normalizedFactors I.val).pmap (fun P h => ⟨P, h⟩) (by
    intro P hP
    exact ⟨(Ideal.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hP |>.1,
      (prime_of_normalized_factor P hP).ne_zero⟩)

lemma idealFactors_prod (I : (Ideal (𝓞 K))⁰) :
    ((idealFactors K I).map Subtype.val).prod = I.val := by
  rw [idealFactors, Multiset.map_pmap, Multiset.pmap_eq_map]
  simpa using Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)

noncomputable def factorRatio (d : ℕ) : ℝ := d.factorial / (d : ℝ)^d

noncomputable def minkowskiLimit : ℝ :=
  (4 / Real.pi) ^ nrComplexPlaces K *
    (factorRatio (finrank ℚ K) * Real.sqrt ((discr K).natAbs : ℝ))

lemma card_class_le_tuples (B : ℕ) (hB : minkowskiLimit K < (B : ℝ) + 1) :
    Nat.card (ClassGroup (𝓞 K)) ≤
      ((Finset.univ : Finset (Fin (finrank ℚ K) → Fin B)).filter
        (fun f => (∏ i, ((f i).val + 1)) ≤ B)).card := by
  classical
  have hex (C : ClassGroup (𝓞 K)) : ∃ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 I = C ∧ (absNorm I.val : ℝ) ≤ minkowskiLimit K := by
    have hz : ((discr K).natAbs : ℤ) = |discr K| := by
      by_cases h : 0 ≤ discr K
      · rw [abs_of_nonneg h]
        omega
      · rw [abs_of_neg (lt_of_not_ge h)]
        omega
    have hr : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
      calc
        _ = (((discr K).natAbs : ℤ) : ℝ) := by rw [Int.cast_natCast]
        _ = ((|discr K| : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hz
        _ = _ := by norm_cast
    simpa only [minkowskiLimit, factorRatio, hr] using exists_ideal_in_class_of_norm_le C
  choose I hI hN using hex
  have hn (C) : absNorm (I C).val ≤ B := by
    have hh := (hN C).trans_lt hB
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have hprod (C) : (∏ i, encode K (idealFactors K (I C)) i) ≤ B := by
    have hd := encode_prod_dvd K (idealFactors K (I C))
    rw [idealFactors_prod] at hd
    exact (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors (I C)) hd).trans (hn C)
  let f (C : ClassGroup (𝓞 K)) (i : Fin (finrank ℚ K)) : Fin B :=
    ⟨encode K (idealFactors K (I C)) i - 1, by
      have hh : encode K (idealFactors K (I C)) i ≤ B := by
        apply le_trans _ (hprod C)
        exact Finset.single_le_prod' (fun j _ => Nat.one_le_iff_ne_zero.mpr (encode_ne_zero K _ j))
          (Finset.mem_univ i)
      have := encode_ne_zero K (idealFactors K (I C)) i
      omega⟩
  have hf (C) (i) : (f C i).val + 1 = encode K (idealFactors K (I C)) i := by
    have := encode_ne_zero K (idealFactors K (I C)) i
    change encode K (idealFactors K (I C)) i - 1 + 1 = _
    omega
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective (fun C => (⟨f C, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf]
    exact hprod C⟩ : ↥((Finset.univ : Finset (Fin (finrank ℚ K) → Fin B)).filter
      (fun f => (∏ i, ((f i).val + 1)) ≤ B))))
  intro C D h
  have he : encode K (idealFactors K (I C)) = encode K (idealFactors K (I D)) := by
    funext i
    rw [← hf C, ← hf D, show f C = f D from congrArg Subtype.val h]
  have hi := encode_injective K he
  have hv : (I C).val = (I D).val := by
    rw [← idealFactors_prod K (I C), ← idealFactors_prod K (I D), hi]
  rw [← hI C, ← hI D, (Subtype.ext hv : I C = I D)]

lemma inverse_square_sum (B : ℕ) :
    (∑ i : Fin B, (1 : ℝ) / ((i.val : ℝ) + 1)^2) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)^2)]
  have htel (n : ℕ) :
      (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 2)^2) ≤
        1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h₁ : (0 : ℝ) < n + 1 := by positivity
      have h₂ : (0 : ℝ) < n + 2 := by positivity
      have hh : (1 : ℝ) / (n + 2)^2 ≤ 1 / (n + 1) - 1 / (n + 2) := by
        field_simp
        nlinarith
      push_cast
      rw [add_assoc, one_add_one_eq_two]
      linarith
  cases B with
  | zero => simp
  | succ B =>
    rw [Finset.sum_range_succ']
    have hh := add_le_add_right (htel B) (1 : ℝ)
    have hpos : 0 ≤ (1 : ℝ) / ((B : ℝ) + 1) := by positivity
    have hb : (∑ i ∈ Finset.range B, (1 : ℝ) / ((i : ℝ) + 2)^2) + 1 ≤ 2 := by
      linarith
    simpa [Nat.cast_add, add_assoc, show (1 + 1 : ℝ) = 2 by norm_num] using hb

lemma tuple_card_weighted (d B : ℕ) :
    (((Finset.univ : Finset (Fin d → Fin B)).filter
        (fun f => (∏ i, ((f i).val + 1)) ≤ B)).card : ℝ) ≤
      (B : ℝ)^2 * 2^d := by
  classical
  let S := (Finset.univ : Finset (Fin d → Fin B)).filter
        (fun f => (∏ i, ((f i).val + 1)) ≤ B)
  let w (a : Fin B) : ℝ := 1 / ((a.val : ℝ) + 1)^2
  change (S.card : ℝ) ≤ _
  calc
    (S.card : ℝ) = ∑ f ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ f ∈ S, (B : ℝ)^2 * ∏ i, w (f i) := by
      apply Finset.sum_le_sum
      intro f hf
      have hprod : (∏ i, ((f i).val + 1)) ≤ B := (Finset.mem_filter.mp hf).2
      have hc : (∏ i, (((f i).val : ℝ) + 1)) ≤ (B : ℝ) := by exact_mod_cast hprod
      have hp : (0 : ℝ) < ∏ i, (((f i).val : ℝ) + 1) := by positivity
      simp only [w, Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
      rw [Finset.prod_pow]
      apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
      simpa using pow_le_pow_left₀ hp.le hc 2
    _ ≤ ∑ f : Fin d → Fin B, (B : ℝ)^2 * ∏ i, w (f i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro f _ _
      dsimp [w]
      positivity
    _ = (B : ℝ)^2 * (∑ a : Fin B, w a)^d := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      simp
    _ ≤ _ := by
      gcongr
      exact inverse_square_sum B

lemma factorRatio_nonneg (d : ℕ) : 0 ≤ factorRatio d := by
  unfold factorRatio
  positivity

lemma factorRatio_succ_le (d : ℕ) (hd : 1 ≤ d) :
    factorRatio (d + 1) ≤ factorRatio d / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he' : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hi : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hb := one_add_mul_le_pow (a := (d : ℝ)⁻¹) (show (-2 : ℝ) ≤ (d : ℝ)⁻¹ by linarith) d
  rw [mul_inv_cancel₀ hd'.ne'] at hb
  have he : 1 + (d : ℝ)⁻¹ = ((d : ℝ) + 1) / d := by
    field_simp
  rw [he, div_pow] at hb
  have hp := (le_div_iff₀ (pow_pos hd' d)).mp hb
  unfold factorRatio
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (↑(d + 1) : ℝ) d, Nat.cast_succ]
  have hcancel : ((d : ℝ) + 1) * (d.factorial : ℝ) /
      (((d : ℝ) + 1)^d * ((d : ℝ) + 1)) = (d.factorial : ℝ) / ((d : ℝ) + 1)^d := by
    field_simp
  rw [hcancel, div_div]
  gcongr
  linarith

lemma factorRatio_large (d : ℕ) (hd : 3 ≤ d) :
    (8 / 3 : ℝ)^d * factorRatio d ^ 2 ≤ 1 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [factorRatio, Nat.factorial_succ]
  | succ d hd ih =>
    calc
      _ ≤ (8 / 3 : ℝ)^(d + 1) * (factorRatio d / 2)^2 := by
        gcongr
        · exact factorRatio_nonneg (d + 1)
        · exact factorRatio_succ_le d (by omega)
      _ = (2 / 3 : ℝ) * ((8 / 3 : ℝ)^d * factorRatio d ^ 2) := by rw [pow_succ]; ring
      _ ≤ 1 := by linarith

lemma minkowskiLimit_nonneg : 0 ≤ minkowskiLimit K := by
  unfold minkowskiLimit
  exact mul_nonneg (by positivity) (mul_nonneg (factorRatio_nonneg _) (Real.sqrt_nonneg _))

lemma minkowskiLimit_sq :
    minkowskiLimit K ^ 2 ≤
      (4 / 3 : ℝ) ^ finrank ℚ K * factorRatio (finrank ℚ K) ^ 2 * (discr K).natAbs := by
  have hc : 2 * nrComplexPlaces K ≤ finrank ℚ K := by
    have := card_add_two_mul_card_eq_rank K
    omega
  have ha : ((4 / Real.pi) ^ nrComplexPlaces K) ^ 2 ≤ (4 / 3 : ℝ) ^ finrank ℚ K := by
    calc
      _ = (4 / Real.pi) ^ (2 * nrComplexPlaces K) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (4 / 3 : ℝ) ^ (2 * nrComplexPlaces K) := by
        gcongr
        exact Real.pi_gt_three.le
      _ ≤ _ := by gcongr; norm_num
  unfold minkowskiLimit
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc]
  gcongr

lemma discriminant_bound : Nat.card (ClassGroup (𝓞 K)) ≤ (discr K).natAbs := by
  classical
  let d := finrank ℚ K
  let B := ⌊minkowskiLimit K⌋₊
  have hd : 0 < d := Module.finrank_pos
  have hB := card_class_le_tuples K B (Nat.lt_floor_add_one (minkowskiLimit K))
  have hb : (B : ℝ) ≤ minkowskiLimit K := Nat.floor_le (minkowskiLimit_nonneg K)
  have hb2 := pow_le_pow_left₀ (by positivity : 0 ≤ (B : ℝ)) hb 2
  have hm := minkowskiLimit_sq K
  change _ ≤ (4 / 3 : ℝ)^d * factorRatio d ^ 2 * _ at hm
  by_cases hh : 3 ≤ d
  · have ht := tuple_card_weighted d B
    have hc : (Nat.card (ClassGroup (𝓞 K)) : ℝ) ≤ (B : ℝ)^2 * 2^d :=
      (Nat.cast_le.mpr hB).trans ht
    suffices (Nat.card (ClassGroup (𝓞 K)) : ℝ) ≤ ((discr K).natAbs : ℝ) by exact_mod_cast this
    calc
      _ ≤ (B : ℝ)^2 * 2^d := hc
      _ ≤ ((4 / 3 : ℝ)^d * factorRatio d ^ 2 * (discr K).natAbs) * 2^d :=
        mul_le_mul_of_nonneg_right (hb2.trans hm) (by positivity)
      _ = ((8 / 3 : ℝ)^d * factorRatio d ^ 2) * (discr K).natAbs := by
        rw [show (8 / 3 : ℝ) = 4 / 3 * 2 by norm_num, mul_pow]
        ring
      _ ≤ _ := by
        have hpos : 0 ≤ ((discr K).natAbs : ℝ) := by positivity
        simpa using mul_le_mul_of_nonneg_right (factorRatio_large d hh) hpos
  · have ht : Nat.card (ClassGroup (𝓞 K)) ≤ B^d := by
      refine hB.trans ?_
      calc
        _ ≤ (Finset.univ : Finset (Fin d → Fin B)).card := Finset.card_filter_le _ _
        _ = B^d := by simp
    have hbsmall : B^d ≤ B^2 := by
      have hcases : d = 1 ∨ d = 2 := by omega
      rcases hcases with h | h
      · rw [h, pow_one, pow_two]
        exact Nat.le_mul_self B
      · rw [h]
    have hm' : minkowskiLimit K ^ 2 ≤ ((discr K).natAbs : ℝ) := by
      have hcases : d = 1 ∨ d = 2 := by omega
      rcases hcases with h | h
      · have hs : nrComplexPlaces K = 0 := by
          have hr := card_add_two_mul_card_eq_rank K
          change nrRealPlaces K + 2 * nrComplexPlaces K = d at hr
          omega
        unfold minkowskiLimit
        change ((4 / Real.pi)^nrComplexPlaces K * (factorRatio d * _))^2 ≤ _
        rw [hs, h]
        norm_num [factorRatio, Real.sq_sqrt]
      · have hcoef : (4 / 3 : ℝ)^2 * factorRatio 2 ^ 2 = 4 / 9 := by
          norm_num [factorRatio, Nat.factorial_succ]
        rw [h, hcoef] at hm
        have hpos : 0 ≤ ((discr K).natAbs : ℝ) := by positivity
        linarith
    suffices (Nat.card (ClassGroup (𝓞 K)) : ℝ) ≤ ((discr K).natAbs : ℝ) by exact_mod_cast this
    have hcast : (Nat.card (ClassGroup (𝓞 K)) : ℝ) ≤ (B : ℝ)^2 := by
      exact_mod_cast ht.trans hbsmall
    exact hcast.trans (hb2.trans hm')

end OMA.Mo306297

theorem OMA.solution : type_of% @OMA.S_mo_306297.main := by
  intro L _ _ _T p n hp h
  obtain ⟨f, hf, _⟩ := h
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc : Nat.card (Multiplicative (Fin n → ZMod p)) ≤ Nat.card (ClassGroup (𝓞 L)) :=
    Nat.card_le_card_of_surjective f hf
  change Nat.card (Fin n → ZMod p) ≤ _ at hc
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card] at hc
  exact hc.trans (OMA.Mo306297.discriminant_bound L)
