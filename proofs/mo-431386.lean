import OMAStatements.S_mo_431386

/-!
# Classification of the admissible weights of affine sl_2

Source: https://mathoverflow.net/questions/431386
Credit: @Kay0k1
-/

open OMA.S_mo_431386

namespace AdmProof

lemma span_top {S : Set (ℤ × ℤ)} {s q : ℤ} (hq : q ≠ 0) (h1 : ((1, s) : ℤ × ℤ) ∈ S)
    (h2 : ((1, s + q) : ℤ × ℤ) ∈ S) : ratSpan S = ⊤ := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have e1 : (((1 : ℤ) : ℚ), (s : ℚ)) ∈ ratSpan S := Submodule.subset_span ⟨_, h1, rfl⟩
  have e2 : (((1 : ℤ) : ℚ), ((s + q : ℤ) : ℚ)) ∈ ratSpan S := Submodule.subset_span ⟨_, h2, rfl⟩
  have e3 := (ratSpan S).smul_mem ((q : ℚ)⁻¹) ((ratSpan S).sub_mem e2 e1)
  have e4 : ((0 : ℚ), (1 : ℚ)) ∈ ratSpan S := by
    convert e3 using 1
    ext <;> simp [hq']
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have e5 := (ratSpan S).add_mem ((ratSpan S).smul_mem a e1)
    ((ratSpan S).smul_mem (b - a * s) e4)
  convert e5 using 1
  ext <;> simp

lemma real_top : ratSpan realCoroots = ⊤ :=
  span_top (s := 0) (q := 1) one_ne_zero (Or.inl rfl) (Or.inl rfl)

/-- If the span is everything, two different translates of the coroot are integral. -/
lemma two_integral {j k : ℂ} (h : ratSpan (integralCoroots j k) = ⊤) :
    ∃ n m a b : ℤ, n ≠ m ∧ (j + 1) + n * (k + 2) = a ∧ (j + 1) + m * (k + 2) = b := by
  by_contra hcon
  push_neg at hcon
  have key : ∃ n0 : ℤ, ∀ β ∈ integralCoroots j k, β.2 = n0 * β.1 := by
    by_cases hex : ∃ n0 a : ℤ, (j + 1) + n0 * (k + 2) = a
    · obtain ⟨n0, a, ha⟩ := hex
      refine ⟨n0, ?_⟩
      rintro ⟨e, n⟩ ⟨he, m, hm⟩
      simp only [shifted] at hm
      rcases he with he | he <;> simp only at he <;> subst he
      · by_contra hne
        exact hcon n0 n a m (fun h => hne (by simp [h])) ha (by rw [← hm]; push_cast; ring)
      · by_contra hne
        refine hcon n0 (-n) a (-m) (fun h => hne (by simp [h])) ha ?_
        push_cast at hm ⊢
        rw [← hm]; ring
    · refine ⟨0, ?_⟩
      rintro ⟨e, n⟩ ⟨he, m, hm⟩
      exfalso
      simp only [shifted] at hm
      rcases he with he | he <;> simp only at he <;> subst he
      · exact hex ⟨n, m, by rw [← hm]; push_cast; ring⟩
      · refine hex ⟨-n, -m, ?_⟩
        push_cast at hm ⊢
        rw [← hm]; ring
  obtain ⟨n0, hn0⟩ := key
  have hle : ratSpan (integralCoroots j k) ≤
      LinearMap.ker (LinearMap.snd ℚ ℚ ℚ - (n0 : ℚ) • LinearMap.fst ℚ ℚ ℚ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, rfl⟩
    have := hn0 β hβ
    simp [this]
  rw [h, top_le_iff] at hle
  have : ((0 : ℚ), (1 : ℚ)) ∈
      LinearMap.ker (LinearMap.snd ℚ ℚ ℚ - (n0 : ℚ) • LinearMap.fst ℚ ℚ ℚ) := by
    rw [hle]; trivial
  simp at this

lemma forward {j k : ℂ} (h : Admissible j k) :
    ∃ p q r s : ℕ, 2 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ 1 ≤ r ∧ r < p ∧ s < q ∧
        k + 2 = (p : ℂ) / q ∧ j + 1 = (r : ℂ) - s * ((p : ℂ) / q) := by
  obtain ⟨hdom, hsp⟩ := h
  rw [real_top] at hsp
  obtain ⟨n, m, a, b, hnm, ha, hb⟩ := two_integral hsp
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ, τ = ((a - b : ℤ) : ℚ) / ((n - m : ℤ) : ℚ) := ⟨_, rfl⟩
  have hnm' : ((n : ℂ) - m) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hnm
  have ht : k + 2 = (τ : ℂ) := by
    rw [hτ]; push_cast
    rw [eq_div_iff hnm', ← ha, ← hb]; ring
  have hq0 : (0 : ℤ) < τ.den := by exact_mod_cast τ.den_pos
  have hqC : ((τ.den : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have ht2 : (k + 2) * ((τ.den : ℤ) : ℂ) = (τ.num : ℂ) := by
    rw [ht]
    have := Rat.mul_den_eq_num τ
    exact_mod_cast this
  set q : ℤ := (τ.den : ℤ) with hq
  set P : ℤ := τ.num with hP
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = n % q := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Int.emod_nonneg _ hq0.ne'
  have hsq : s < q := hs ▸ Int.emod_lt_of_pos _ hq0
  have hn : n = s + q * (n / q) := by rw [hs]; exact (Int.emod_add_mul_ediv n q).symm
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = a - (n / q) * P := ⟨_, rfl⟩
  have hx : (j + 1) + s * (k + 2) = R := by
    have hnC : (n : ℂ) = s + q * ((n / q : ℤ) : ℂ) := by exact_mod_cast hn
    rw [hR]; push_cast
    rw [← ha, ← ht2, hnC]; ring
  -- values on the integral coroots
  have v1 : ∀ c : ℕ, 0 < R + c * P := by
    intro c
    by_contra hle
    push_neg at hle
    have hpos : ((1, s + q * c) : ℤ × ℤ) ∈ positiveRealCoroots := by
      refine ⟨Or.inl rfl, ?_⟩
      have : 0 ≤ s + q * c := by positivity
      rcases this.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, rfl⟩
    refine hdom _ hpos (-(R + c * P)).toNat ?_
    have e : (((-(R + c * P)).toNat : ℤ) : ℂ) = ((-(R + c * P) : ℤ) : ℂ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
    have e' : (((-(R + c * P)).toNat : ℕ) : ℂ) = ((-(R + c * P) : ℤ) : ℂ) := by
      rw [← e]; push_cast; rfl
    rw [e']
    simp only [shifted]
    push_cast
    rw [← hx, ← ht2]; ring
  have v2 : 0 < P - R := by
    by_contra hle
    push_neg at hle
    have hpos : ((-1, q - s) : ℤ × ℤ) ∈ positiveRealCoroots :=
      ⟨Or.inr rfl, Or.inl (by simp only; linarith)⟩
    refine hdom _ hpos (-(P - R)).toNat ?_
    have e : (((-(P - R)).toNat : ℤ) : ℂ) = ((-(P - R) : ℤ) : ℂ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
    have e' : (((-(P - R)).toNat : ℕ) : ℂ) = ((-(P - R) : ℤ) : ℂ) := by
      rw [← e]; push_cast; rfl
    rw [e']
    simp only [shifted]
    push_cast
    rw [← hx, ← ht2]; ring
  have hR1 : 0 < R := by simpa using v1 0
  have hP2 : 2 ≤ P := by linarith
  have cP : ((P.toNat : ℕ) : ℂ) = (P : ℂ) := by
    have : ((P.toNat : ℤ)) = P := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  have cR : ((R.toNat : ℕ) : ℂ) = (R : ℂ) := by
    have : ((R.toNat : ℤ)) = R := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  have cs : ((s.toNat : ℕ) : ℂ) = (s : ℂ) := by
    have : ((s.toNat : ℤ)) = s := Int.toNat_of_nonneg hs0
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  have cq : ((τ.den : ℕ) : ℂ) = (q : ℂ) := by rw [hq]; push_cast; rfl
  have hk : k + 2 = (P : ℂ) / q := by rw [eq_div_iff hqC]; exact ht2
  refine ⟨P.toNat, τ.den, R.toNat, s.toNat, by omega, by omega, ?_, by omega, by omega, by omega,
    ?_, ?_⟩
  · have := τ.reduced
    have e : τ.num.natAbs = P.toNat := by omega
    rwa [e] at this
  · rw [cP, cq, hk]
  · rw [cP, cq, cR, cs, ← hk, ← hx]; ring

lemma backward {j k : ℂ} {p q r s : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p q)
    (hr : 1 ≤ r) (hrp : r < p) (hs : s < q) (hk : k + 2 = (p : ℂ) / q)
    (hj : j + 1 = (r : ℂ) - s * ((p : ℂ) / q)) : Admissible j k := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hcZ : IsCoprime (q : ℤ) (p : ℤ) := (Nat.isCoprime_iff_coprime.2 hc).symm
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨e, n⟩ ⟨he, hpos⟩ m hm
    simp only [shifted, hk, hj] at hm
    rcases he with he | he <;> simp only at he hpos <;> subst he
    · have h1 : (n - s) * (p : ℤ) = -(m + r) * q := by
        have : ((n : ℂ) - s) * p = -(m + r) * q := by
          field_simp at hm
          push_cast at hm
          linear_combination hm
        exact_mod_cast this
      obtain ⟨c, hc'⟩ : (q : ℤ) ∣ n - s :=
        hcZ.dvd_of_dvd_mul_right (Dvd.intro_left _ h1.symm)
      rw [hc'] at h1
      have h2 : c * p = -(m + r : ℤ) := by
        have : (q : ℤ) * (c * p) = q * (-(m + r : ℤ)) := by linarith
        exact mul_left_cancel₀ hq0.ne' this
      have h3 : c < 0 := by
        by_contra hge
        push_neg at hge
        have := mul_nonneg hge hp0.le
        have : (1 : ℤ) ≤ r := by exact_mod_cast hr
        have : (0 : ℤ) ≤ m := by positivity
        linarith
      have h4 : (q : ℤ) * c ≤ q * (-1) := mul_le_mul_of_nonneg_left (by omega) hq0.le
      have h5 : (s : ℤ) < q := by exact_mod_cast hs
      rcases hpos with h | h <;> omega
    · have h1 : (n + s) * (p : ℤ) = (r - m) * q := by
        have : ((n : ℂ) + s) * p = (r - m) * q := by
          field_simp at hm
          push_cast at hm
          linear_combination hm
        exact_mod_cast this
      obtain ⟨c, hc'⟩ : (q : ℤ) ∣ n + s :=
        hcZ.dvd_of_dvd_mul_right (Dvd.intro_left _ h1.symm)
      rw [hc'] at h1
      have h2 : c * p = (r - m : ℤ) := by
        have : (q : ℤ) * (c * p) = q * (r - m : ℤ) := by linarith
        exact mul_left_cancel₀ hq0.ne' this
      have hn : 0 < n := by
        rcases hpos with h | h
        · exact h
        · exact absurd h.2 (by decide)
      have h3 : 0 < c := by
        have h6 : 0 < (q : ℤ) * c := by rw [← hc']; positivity
        exact (pos_iff_pos_of_mul_pos h6).1 hq0
      have h4 : (1 : ℤ) * p ≤ c * p := mul_le_mul_of_nonneg_right (by omega) hp0.le
      have : (r : ℤ) < p := by exact_mod_cast hrp
      have : (0 : ℤ) ≤ m := by positivity
      linarith
  · rw [real_top]
    refine span_top (s := (s : ℤ)) (q := (q : ℤ)) hq0.ne' ⟨Or.inl rfl, (r : ℤ), ?_⟩
      ⟨Or.inl rfl, (r + p : ℤ), ?_⟩
    · simp only [shifted, hk, hj]; push_cast; ring
    · simp only [shifted, hk, hj]; push_cast; field_simp; ring

lemma uniq {p q p' q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hc : Nat.Coprime p q)
    (hc' : Nat.Coprime p' q') (h : (p : ℂ) / q = (p' : ℂ) / q') : p = p' ∧ q = q' := by
  have h1 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h2 : (q' : ℂ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
  rw [div_eq_div_iff h1 h2] at h
  have h3 : p * q' = p' * q := by exact_mod_cast h
  have h4 : q ∣ q' := hc.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ h3.symm)
  have h5 : q' ∣ q := hc'.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ h3)
  have h6 := Nat.dvd_antisymm h4 h5
  subst h6
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) h3, rfl⟩

lemma at_level {p q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p q) (j : ℂ) :
    Admissible j ((p : ℂ) / q - 2) ↔
      ∃ r s : ℕ, 1 ≤ r ∧ r < p ∧ s < q ∧ j + 1 = (r : ℂ) - s * ((p : ℂ) / q) := by
  constructor
  · intro h
    obtain ⟨p', q', r, s, -, hq', hc', hr, hrp, hs, hk, hj⟩ := forward h
    rw [sub_add_cancel] at hk
    obtain ⟨rfl, rfl⟩ := uniq hq hq' hc hc' hk
    exact ⟨r, s, hr, hrp, hs, hj⟩
  · rintro ⟨r, s, hr, hrp, hs, hj⟩
    exact backward hq hc hr hrp hs (by ring) hj

lemma count {p q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p q) :
    {j : ℂ | Admissible j ((p : ℂ) / q - 2)}.ncard = (p - 1) * q := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let f : ℕ × ℕ → ℂ := fun x => (x.1 : ℂ) - x.2 * ((p : ℂ) / q) - 1
  have hset : {j : ℂ | Admissible j ((p : ℂ) / q - 2)} =
      f '' ((Finset.Ico 1 p ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext j
    simp only [Set.mem_setOf_eq, at_level hq hc, Set.mem_image, Finset.coe_product,
      Set.mem_prod, Finset.mem_coe, Finset.mem_Ico, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨r, s, hr, hrp, hs, hj⟩
      exact ⟨r, s, ⟨⟨hr, hrp⟩, hs⟩, by simp only [f]; rw [← hj]; ring⟩
    · rintro ⟨r, s, ⟨⟨hr, hrp⟩, hs⟩, hj⟩
      exact ⟨r, s, hr, hrp, hs, by rw [← hj]; simp only [f]; ring⟩
  have hinj : Set.InjOn f ((Finset.Ico 1 p ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico,
      Finset.mem_range] at h1 h2
    simp only [f] at h
    have e : ((s : ℤ) - s') * p = (r - r') * q := by
      have : ((s : ℂ) - s') * p = (r - r') * q := by
        field_simp at h
        linear_combination -h
      exact_mod_cast this
    have hcZ : IsCoprime (q : ℤ) (p : ℤ) := (Nat.isCoprime_iff_coprime.2 hc).symm
    have hd : (q : ℤ) ∣ (s : ℤ) - s' := hcZ.dvd_of_dvd_mul_right (Dvd.intro_left _ e.symm)
    have hz : (s : ℤ) - s' = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      rw [abs_lt]; omega
    rw [hz, zero_mul] at e
    have hq0 : (q : ℤ) ≠ 0 := by omega
    have : (r : ℤ) - r' = 0 := (mul_eq_zero.1 e.symm).resolve_right hq0
    ext <;> simp only <;> omega
  rw [hset, Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset]
  simp

end AdmProof

open AdmProof in
theorem OMA.solution : type_of% @OMA.S_mo_431386.main := by
  refine ⟨fun j k => ⟨forward, ?_⟩, fun p q _ hq hc => count hq hc, fun k j => ?_⟩
  · rintro ⟨p, q, r, s, -, hq, hc, hr, hrp, hs, hk, hj⟩
    exact backward hq hc hr hrp hs hk hj
  · have h := at_level (p := k + 2) (q := 1) le_rfl (Nat.coprime_one_right _) j
    have e : (((k + 2 : ℕ) : ℂ) / ((1 : ℕ) : ℂ) - 2) = k := by push_cast; ring
    rw [e] at h
    rw [h]
    constructor
    · rintro ⟨r, s, hr, hrp, hs, hj⟩
      obtain rfl : s = 0 := by omega
      refine ⟨r - 1, by omega, ?_⟩
      rw [Nat.cast_sub hr]
      push_cast at hj ⊢
      linear_combination hj
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m + 1, 0, by omega, by omega, by omega, by push_cast; ring⟩
