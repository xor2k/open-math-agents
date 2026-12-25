import OMAStatements.S_mo_513004

open OMA.S_mo_513004

private lemma zmod_sum_pow_eq {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk0 : 0 < k) (hkp : k < 2 * (p - 1)) :
    (∑ x : ZMod p, x ^ k) = if k = p - 1 then (-1 : ZMod p) else 0 := by
  have hp : p.Prime := Fact.out
  split_ifs with h
  · subst h
    have : ∑ x : ZMod p, x ^ (p - 1) =
        ∑ x ∈ (Finset.univ.erase (0 : ZMod p)), x ^ (p - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hne : p - 1 ≠ 0 := by omega
      rw [zero_pow hne, zero_add]
    rw [this]
    have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) = (1 : ZMod p) := by
      intro x hx
      exact ZMod.pow_card_sub_one_eq_one (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    exact this
  · have hndvd : ¬ (p - 1) ∣ k := by
      intro ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        intro h0; subst h0; omega
      have hq2 : q < 2 := by
        nlinarith [hp.two_le]
      have : q = 1 := by omega
      subst this
      omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hgn : ((g : ZMod p) ^ k) ≠ 1 := by
      intro heq
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have : (g : (ZMod p)ˣ) ^ k = 1 := Units.ext heq
      exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one this)
    have hmul : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x _ y _ hxy
        exact mul_left_cancel₀ g.ne_zero hxy
      · intro y _
        refine ⟨(↑g⁻¹ : ZMod p) * y, Finset.mem_univ _, ?_⟩
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      · intro x _
        rw [mul_pow]
    have hzero : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgn)

private lemma euler_count_mod_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    (((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = c)).card : ZMod p) =
      1 + c ^ ((p - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hm : (p - 1) / 2 ≠ 0 := by have := hp.two_le; omega
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  by_cases hc : c = 0
  · subst hc
    have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hset, Finset.card_singleton, Nat.cast_one, zero_pow hm, add_zero]
  · by_cases hsq : IsSquare c
    · obtain ⟨r, rfl⟩ := hsq
      have hr : r ≠ 0 := by intro h; subst h; exact hc (by simp)
      have hne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
        have h2 : (2 : ZMod p) ≠ 0 := by
          intro h0
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) this) hp.two_le)
        exact hr ((mul_eq_zero.mp h2r).resolve_left h2)
      have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = r * r) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          have : (y - r) * (y + r) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp this with h1 | h2
          · left; exact eq_of_sub_eq_zero h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        · rintro (rfl | rfl) <;> ring
      rw [hset, Finset.card_pair hne, Nat.cast_ofNat]
      have hpow : (r * r) ^ ((p - 1) / 2) = 1 := by
        rw [← sq, ← pow_mul, h2m]
        exact ZMod.pow_card_sub_one_eq_one hr
      rw [hpow]; norm_num
    · have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = c) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← sq]; exact hy.symm⟩
      rw [hset, Finset.card_empty, Nat.cast_zero]
      have hsqpow : (c ^ ((p - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2m]
        exact ZMod.pow_card_sub_one_eq_one hc
      have hne1 : c ^ ((p - 1) / 2) ≠ 1 := by
        intro h1
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        obtain ⟨k, hk⟩ := hg (Units.mk0 c hc)
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
        have hpow_g : g ^ (k * (((p - 1) / 2 : ℕ) : ℤ)) = 1 := by
          apply Units.ext
          rw [zpow_mul, zpow_natCast]
          have hgk : ((g ^ k : (ZMod p)ˣ) : ZMod p) = c := by
            have := congrArg Units.val hk
            simpa using this
          change (((g ^ k : (ZMod p)ˣ) ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) = 1
          rw [Units.val_pow_eq_pow_val, hgk]
          exact h1
        have hdvd : ((p - 1 : ℕ) : ℤ) ∣ k * (((p - 1) / 2 : ℕ) : ℤ) := by
          have := orderOf_dvd_iff_zpow_eq_one.mpr hpow_g
          rwa [hord] at this
        have h2dvd : (2 : ℤ) ∣ k := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpos : (0 : ℤ) < (((p - 1) / 2 : ℕ) : ℤ) := by omega
          have hcast : ((p - 1 : ℕ) : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) := by omega
          rw [hcast] at hq
          have hzero : (k - 2 * q) * (((p - 1) / 2 : ℕ) : ℤ) = 0 := by linarith
          exact eq_of_sub_eq_zero ((mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpos))
        rcases h2dvd with ⟨r, rfl⟩
        apply hsq
        refine ⟨(g : ZMod p) ^ r, ?_⟩
        have hgk : ((g : ZMod p) ^ (2 * r)) = c := by
          have := congrArg Units.val hk
          simpa using this
        rw [← hgk, mul_comm, zpow_mul]
        exact zpow_two ((g : ZMod p) ^ r)
      have hneg1 : c ^ ((p - 1) / 2) = -1 := by
        have : (c ^ ((p - 1) / 2) - 1) * (c ^ ((p - 1) / 2) + 1) = 0 := by
          linear_combination hsqpow
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1))
      rw [hneg1, add_neg_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_513004.main := by
  intro p _ hp2 lam
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2
  have hm_pos : 0 < m := Nat.div_pos (by have := hp.two_le; omega) (by decide)
  have h2m : 2 * m = p - 1 := by omega
  have hcount : (legendreCount p lam : ZMod p) =
      -((-1 : ZMod p) ^ m) * hassePoly p lam := by
    unfold legendreCount hassePoly
    have hsplit :
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun q => q.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 - lam))).card =
        ∑ x : ZMod p,
          ((Finset.univ : Finset (ZMod p)).filter
            (fun y => y ^ 2 = x * (x - 1) * (x - lam))).card := by
      have hbi :
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun q => q.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 - lam))) =
          Finset.univ.biUnion (fun x : ZMod p =>
            ((Finset.univ : Finset (ZMod p)).filter
              (fun y => y ^ 2 = x * (x - 1) * (x - lam))).image (fun y => (x, y))) := by
        ext ⟨x, y⟩
        simp
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      · intro x _ x' _ hxx'
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ ha hb
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        obtain ⟨_, _, h1⟩ := ha
        obtain ⟨_, _, h2⟩ := hb
        exact hxx' ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
    rw [hsplit, Nat.cast_sum]
    simp_rw [euler_count_mod_p hp2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ZMod.natCast_self, zero_add]
    have hexpand : ∀ x : ZMod p,
        (x * (x - 1) * (x - lam)) ^ m =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          ((m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) *
           (m.choose j : ZMod p) * (-lam) ^ (m - j)) * x ^ (m + i + j) := by
      intro x
      rw [mul_pow, mul_pow]
      have h1 : (x - 1) ^ m = ∑ i ∈ Finset.range (m + 1),
          x ^ i * (-1 : ZMod p) ^ (m - i) * (m.choose i : ZMod p) := by
        simpa [sub_eq_add_neg] using add_pow x (-1 : ZMod p) m
      have h2 : (x - lam) ^ m = ∑ j ∈ Finset.range (m + 1),
          x ^ j * (-lam) ^ (m - j) * (m.choose j : ZMod p) := by
        simpa [sub_eq_add_neg] using add_pow x (-lam) m
      rw [h1, h2]
      calc
        x ^ m * (∑ i ∈ Finset.range (m + 1), x ^ i * (-1 : ZMod p) ^ (m - i) * (m.choose i : ZMod p)) *
            (∑ j ∈ Finset.range (m + 1), x ^ j * (-lam) ^ (m - j) * (m.choose j : ZMod p))
          = (∑ i ∈ Finset.range (m + 1), x ^ m * (x ^ i * (-1 : ZMod p) ^ (m - i) * (m.choose i : ZMod p))) *
            (∑ j ∈ Finset.range (m + 1), x ^ j * (-lam) ^ (m - j) * (m.choose j : ZMod p)) := by
            congr 1
            exact Finset.mul_sum _ _ _
        _ = ∑ i ∈ Finset.range (m + 1),
            (x ^ m * (x ^ i * (-1 : ZMod p) ^ (m - i) * (m.choose i : ZMod p))) *
            (∑ j ∈ Finset.range (m + 1), x ^ j * (-lam) ^ (m - j) * (m.choose j : ZMod p)) := by
            rw [Finset.sum_mul]
        _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
            ((m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) *
             (m.choose j : ZMod p) * (-lam) ^ (m - j)) * x ^ (m + i + j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_add, pow_add]
            ring
    have hsum_exp :
        ∑ x : ZMod p, (x * (x - 1) * (x - lam)) ^ m =
        ∑ x : ZMod p, ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          ((m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) *
           (m.choose j : ZMod p) * (-lam) ^ (m - j)) * x ^ (m + i + j) :=
      Finset.sum_congr rfl fun x _ => hexpand x
    rw [hsum_exp, Finset.sum_comm]
    calc
      ∑ i ∈ Finset.range (m + 1), ∑ x : ZMod p, ∑ j ∈ Finset.range (m + 1),
          ((m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) *
           (m.choose j : ZMod p) * (-lam) ^ (m - j)) * x ^ (m + i + j)
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          ((m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) *
           (m.choose j : ZMod p) * (-lam) ^ (m - j)) * ∑ x : ZMod p, x ^ (m + i + j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) *
           (m.choose (m - i) : ZMod p) * (-lam) ^ (m - (m - i))) * (-1 : ZMod p) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Finset.sum_eq_single (m - i)]
          · have hpow := zmod_sum_pow_eq (p := p) (k := m + i + (m - i))
              (by omega) (by omega)
            have heq : m + i + (m - i) = p - 1 := by omega
            rw [heq] at hpow
            simp [heq, hpow]
          · intro j hj hne
            have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hpow := zmod_sum_pow_eq (p := p) (k := m + i + j)
              (by omega) (by omega)
            have hneq : m + i + j ≠ p - 1 := by omega
            simp [hpow, hneq]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
      _ = -((-1 : ZMod p) ^ m) * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ZMod p) ^ 2 * lam ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.choose_symm hi_le, Nat.sub_sub_self hi_le]
          have hneg : (-1 : ZMod p) ^ (m - i) * (-lam) ^ i = (-1 : ZMod p) ^ m * lam ^ i := by
            rw [neg_eq_neg_one_mul lam, mul_pow, ← mul_assoc, mul_comm ((-1 : ZMod p) ^ (m - i)),
              ← pow_add, Nat.add_sub_cancel' hi_le]
          calc
            (m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) *
                (m.choose i : ZMod p) * (-lam) ^ i * (-1 : ZMod p)
              = -((m.choose i : ZMod p) ^ 2 * ((-1 : ZMod p) ^ (m - i) * (-lam) ^ i)) := by ring
            _ = -((m.choose i : ZMod p) ^ 2 * ((-1 : ZMod p) ^ m * lam ^ i)) := by rw [hneg]
            _ = -((-1 : ZMod p) ^ m) * ((m.choose i : ZMod p) ^ 2 * lam ^ i) := by ring
  refine ⟨hcount, ?_, ?_⟩
  · push_cast
    rw [ZMod.natCast_self, zero_sub, hcount]
    ring
  · push_cast
    rw [ZMod.natCast_self, zero_sub, hcount]
    simp [mul_eq_zero]
