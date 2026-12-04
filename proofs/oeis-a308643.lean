import OMAStatements.S_oeis_a308643

open OMA.S_oeis_a308643

private lemma a308643_cast_third {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (third p q : ℤ) = ((p - 1 : ℕ) : ℤ) * (q : ℤ) - (p : ℤ) := by
  have hp' : 1 ≤ p := by omega
  have hq' : 1 ≤ q := by omega
  have hm : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  simp only [third, Int.natCast_sub hm, Nat.cast_mul, Int.natCast_sub hp',
    Int.natCast_sub hq', Nat.cast_one]
  ring

private lemma a308643_term (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p ≠ q) (hr : (third p q).Prime) :
    IsTerm (p * q * third p q) := by
  classical
  let r := third p q
  change r.Prime at hr
  change IsTerm (p * q * r)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨a, ha⟩ := hop
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨a, ha⟩ := hoq
    omega
  have hsum : p + q + r = p * q := by
    apply Int.ofNat_inj.mp
    push_cast
    change (p : ℤ) + (q : ℤ) + (third p q : ℤ) = (p : ℤ) * (q : ℤ)
    have hp1 : 1 ≤ p := by omega
    rw [a308643_cast_third hp.two_le hq.two_le, Int.natCast_sub hp1]
    push_cast
    ring
  have hprq : p < r ∧ q < r := by
    rcases lt_or_gt_of_ne hpq with h | h
    · have hmul := Nat.mul_le_mul_right q hp3
      omega
    · have hmul := Nat.mul_le_mul_left p hq3
      omega
  have hcop {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
      a.Coprime b :=
    ha.coprime_iff_not_dvd.mpr fun h => hne ((hb.dvd_iff_eq ha.ne_one).mp h).symm
  have hc₁ := hcop hp hq hpq
  have hc₂ := (hcop hp hr hprq.1.ne).mul_left (hcop hq hr hprq.2.ne)
  have hsf : Squarefree (p * q * r) :=
    (Nat.squarefree_mul hc₂).2
      ⟨(Nat.squarefree_mul hc₁).2
        ⟨(Nat.prime_iff.mp hp).squarefree, (Nat.prime_iff.mp hq).squarefree⟩,
        (Nat.prime_iff.mp hr).squarefree⟩
  have hlt : p < p * q * r := by
    have hqr : 1 < q * r := by
      have h := Nat.mul_le_mul_left q hr.pos
      simp only [Nat.mul_one] at h
      omega
    rw [Nat.mul_assoc]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hqr hp.pos
  have hfac : (p * q * r).primeFactors = insert p (insert q {r}) := by
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors,
      hq.primeFactors, hr.primeFactors]
    ext a
    simp
  have hs : (∑ a ∈ (p * q * r).primeFactors, a) = p * q := by
    rw [hfac]
    simp [Finset.sum_insert, hpq, hprq.1.ne, hprq.2.ne, ← Nat.add_assoc, hsum]
  refine ⟨(hop.mul hoq).mul (hr.odd_of_ne_two (by omega)), hsf, by omega, ?_, ?_⟩
  · intro hk
    have hd : p ∣ p * q * r := ⟨q * r, Nat.mul_assoc p q r⟩
    exact hlt.ne ((hk.dvd_iff_eq hp.ne_one).mp hd).symm
  · rw [hs]
    exact ⟨r, rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  refine ⟨a308643_term, ?_⟩
  intro hd p hp hop
  let a : Fin 2 → ℕ := fun i => if i = 0 then 1 else p - 1
  let b : Fin 2 → ℤ := fun i => if i = 0 then 0 else -(p : ℤ)
  have ha : ∀ i, 0 < a i := by
    intro i
    have := hp.two_le
    change 0 < (if i = 0 then 1 else p - 1)
    split <;> omega
  have had : ∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℕ, ∀ i,
      ¬ (ℓ : ℤ) ∣ (a i : ℤ) * (x : ℤ) + b i := by
    intro ℓ hℓ
    have hone : ¬ (ℓ : ℤ) ∣ (1 : ℤ) := by
      intro h
      have hdvd : ℓ ∣ 1 := Int.natCast_dvd_natCast.mp h
      exact hℓ.ne_one (Nat.dvd_one.mp hdvd)
    have hp1 : 1 ≤ p := hp.pos
    refine ⟨1, ?_⟩
    intro i
    fin_cases i
    · simpa [a, b] using hone
    · change ¬ (ℓ : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * 1 + -(p : ℤ)
      have hm : ((p - 1 : ℕ) : ℤ) * 1 + -(p : ℤ) = -1 := by
        rw [Int.natCast_sub hp1]
        ring
      rw [hm, dvd_neg]
      exact hone
  have hinf := hd 2 a b ha had
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨q, hq, hlarge⟩ := hinf.exists_gt (max p n)
  have hqp : p < q := lt_of_le_of_lt (le_max_left p n) hlarge
  have hqn : n < q := lt_of_le_of_lt (le_max_right p n) hlarge
  change ∀ i, (((a i : ℤ) * (q : ℤ) + b i).toNat).Prime at hq
  have hprime : q.Prime := by simpa [a, b] using hq 0
  have hr : (third p q).Prime := by
    have hc := a308643_cast_third hp.two_le hprime.two_le
    have hs := hq 1
    change (((p - 1 : ℕ) : ℤ) * (q : ℤ) + -(p : ℤ)).toNat.Prime at hs
    rw [← sub_eq_add_neg, ← hc] at hs
    simpa using hs
  have hoq := hprime.odd_of_ne_two (by have := hp.two_le; omega)
  refine ⟨p * q * third p q, ⟨q, hprime, hoq, hqp.ne, hr, rfl,
    a308643_term p q hp hprime hop hoq hqp.ne hr⟩, ?_⟩
  apply hqn.trans_le
  calc
    q = 1 * q * 1 := by simp
    _ ≤ p * q * third p q := Nat.mul_le_mul (Nat.mul_le_mul hp.pos le_rfl) hr.pos
