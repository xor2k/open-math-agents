import OMAStatements.S_mo_122015

open OMA.S_mo_122015

lemma hurwitz_eq_one_of_coprime_powers {G : Type*} [Group G]
    (a : G) {m n : ℕ} (hm : a ^ m = 1) (hn : a ^ n = 1)
    (hcop : Nat.Coprime m n) : a = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  change Nat.gcd m n = 1 at hcop
  rw [← hcop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)

lemma hurwitz_pair_eq_one {G : Type*} [Group G]
    {a b : G} {m n : ℕ} (hab : a * b = 1)
    (ha : a ^ m = 1) (hb : b ^ n = 1)
    (hcop : Nat.Coprime m n) : a = 1 ∧ b = 1 := by
  have heq : b = a⁻¹ := calc
    b = a⁻¹ * (a * b) := by simp [← mul_assoc]
    _ = a⁻¹ := by rw [hab, mul_one]
  have han : a ^ n = 1 := by simpa [heq, inv_pow] using hb
  have ha1 := hurwitz_eq_one_of_coprime_powers a ha han hcop
  exact ⟨ha1, by simp [heq, ha1]⟩

theorem OMA.solution : type_of% @OMA.S_mo_122015.main := by
  intro G C _ _ M N _ hN x g hg hx
  by_contra hg1
  obtain ⟨t, i, k, hk, hki, rfl⟩ := M.stabilizer x g hx hg1
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hgq : q (t * M.inertia i ^ k * t⁻¹) = 1 := by
    change ((t * M.inertia i ^ k * t⁻¹ : G) : G ⧸ N) = 1
    rwa [QuotientGroup.eq_one_iff]
  have hkiq : q (M.inertia i) ^ k = 1 := by
    rw [map_mul, map_mul, map_pow, map_inv] at hgq
    have h := congrArg (fun y => (q t)⁻¹ * y * q t) hgq
    simpa [← mul_assoc] using h
  have hpow (j : Fin 3) : q (M.inertia j) ^ branchOrder j = 1 := by
    rw [← map_pow, ← M.inertia_order j, pow_orderOf_eq_one, map_one]
  have hcop : ∀ (j : Fin 3) (l : Fin (branchOrder j)),
      0 < l.val → Nat.Coprime l.val (branchOrder j) := by decide
  have hi := hurwitz_eq_one_of_coprime_powers _ hkiq (hpow i) (hcop i ⟨k, hki⟩ hk)
  let a := q (M.inertia 0)
  let b := q (M.inertia 1)
  let c := q (M.inertia 2)
  have ha : a ^ 2 = 1 := hpow 0
  have hb : b ^ 3 = 1 := hpow 1
  have hc : c ^ 7 = 1 := hpow 2
  have habc : a * b * c = 1 := by
    change q (M.inertia 0) * q (M.inertia 1) * q (M.inertia 2) = 1
    rw [← map_mul, ← map_mul, M.inertia_product, map_one]
  have hall : a = 1 ∧ b = 1 ∧ c = 1 := by
    fin_cases i
    · change a = 1 at hi
      have hbc : b * c = 1 := by simpa [hi] using habc
      exact ⟨hi, hurwitz_pair_eq_one hbc hb hc (by decide)⟩
    · change b = 1 at hi
      have hac : a * c = 1 := by simpa [hi] using habc
      obtain ⟨ha1, hc1⟩ := hurwitz_pair_eq_one hac ha hc (by decide)
      exact ⟨ha1, hi, hc1⟩
    · change c = 1 at hi
      have hab : a * b = 1 := by simpa [hi] using habc
      obtain ⟨ha1, hb1⟩ := hurwitz_pair_eq_one hab ha hb (by decide)
      exact ⟨ha1, hb1, hi⟩
  apply hN
  apply top_unique
  rw [← M.generates]
  rw [Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  have hj : q (M.inertia j) = 1 := by
    fin_cases j
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  change (M.inertia j : G ⧸ N) = 1 at hj
  rwa [QuotientGroup.eq_one_iff] at hj
