import OMAStatements.S_arxiv_2609_31330

open OMA.S_arxiv_2609_31330

lemma cubic_nat_power_of_mem_zpowers {G : Type*} [Group G] [Finite G] {g x : G}
    (hx : x ∈ Subgroup.zpowers g) : ∃ k : ℕ, g ^ k = x := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, g ^ j = x := hx
  have hn : (0 : ℤ) ≤ j % (orderOf g : ℤ) := by
    apply Int.emod_nonneg
    exact_mod_cast (orderOf_pos g).ne'
  refine ⟨(j % (orderOf g : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hn, zpow_mod_orderOf, hj]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31330.main := by
  intro p hpFact hp3 a ha
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have ha0 : (a : ZMod p) ≠ 0 :=
    fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  unfold cubicSymbol
  by_cases h : p % 3 = 1
  · rw [if_pos h]
    let d := (p - 1) / 3
    change (∃ b : ZMod p, b ^ 3 = (a : ZMod p)) ↔ (a : ZMod p) ^ d = 1
    have hfactor : 3 * d = p - 1 := by
      dsimp [d]
      omega
    have hd : 0 < d := by omega
    constructor
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by
        intro hz
        subst b
        apply ha0
        simpa using hb.symm
      rw [← hb, ← pow_mul, hfactor]
      exact ZMod.pow_card_sub_one_eq_one hb0
    · intro hs
      let u : (ZMod p)ˣ := Units.mk0 _ ha0
      obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g :=
        IsCyclic.exists_generator
      have hgorder : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
        exact ZMod.card_units p
      obtain ⟨k, hk⟩ := cubic_nat_power_of_mem_zpowers (hg u)
      have hu : u ^ d = 1 := by
        apply Units.ext
        simpa [u] using hs
      have hgpow : g ^ (k * d) = 1 := by
        rw [pow_mul, hk, hu]
      have hdiv : 3 * d ∣ k * d := by
        rw [hfactor, ← hgorder]
        exact orderOf_dvd_of_pow_eq_one hgpow
      obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_right hd hdiv
      have hk' : (g : ZMod p) ^ k = (a : ZMod p) := by
        simpa [u] using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hk
      refine ⟨(g : ZMod p) ^ j, ?_⟩
      rwa [← pow_mul, mul_comm j 3, ← hj]
  · rw [if_neg h]
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    have h0 : p % 3 ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with he | he
      · omega
      · exact hp3 he.symm
    have h2 : p % 3 = 2 := by omega
    let k := (2 * p - 1) / 3
    have hk : k * 3 = (p - 1) + (p - 1) + 1 := by
      dsimp [k]
      omega
    refine ⟨(a : ZMod p) ^ k, ?_⟩
    rw [← pow_mul, hk]
    simp only [pow_add, ZMod.pow_card_sub_one_eq_one ha0, pow_one, one_mul]
