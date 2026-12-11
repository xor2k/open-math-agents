import OMAStatements.S_mo_422308

namespace OMA.S_mo_422308.Proof

private lemma fpdim_fib (C : FusionData Bool) (hunit : C.unit = false)
    (hm0 : C.mul true true false = 1) (hm1 : C.mul true true true = 1) :
    1 < C.dim true ∧ C.dim true < 2 ∧ FPDim C = 2 + C.dim true := by
  have hc0 : C.dim false = 1 := hunit ▸ C.dim_unit
  have hge : 1 ≤ C.dim true := C.dim_ge_one true
  have hmul := C.dim_mul true true
  simp only [Fintype.sum_bool, hm0, hm1, hc0, Nat.cast_one, one_mul] at hmul
  have hsq : C.dim true ^ 2 = 1 + C.dim true := by linarith
  have hgt : 1 < C.dim true := by nlinarith
  have hlt : C.dim true < 2 := by nlinarith
  have hfp : FPDim C = 2 + C.dim true := by
    unfold FPDim
    simp only [Fintype.sum_bool, hc0]
    linarith
  exact ⟨hgt, hlt, hfp⟩

private lemma not_nat_between_zero_one (n : ℕ) : ¬ (0 < (n : ℝ) ∧ (n : ℝ) < 1) := by
  rintro ⟨h0, h1⟩
  have hn0 : 0 < n := by exact_mod_cast h0
  have hn1 : n < 1 := by exact_mod_cast h1
  omega

private lemma not_nat_between_one_two (n : ℕ) : ¬ (1 < (n : ℝ) ∧ (n : ℝ) < 2) := by
  rintro ⟨h1, h2⟩
  have hn1 : 1 < n := by exact_mod_cast h1
  have hn2 : n < 2 := by exact_mod_cast h2
  omega

end OMA.S_mo_422308.Proof

theorem OMA.solution : type_of% @OMA.S_mo_422308.main := by
  intro C hunit hm0 hm1 I _ _ F hfp
  obtain ⟨hφ1, hφ2, hfpC⟩ := OMA.S_mo_422308.Proof.fpdim_fib C hunit hm0 hm1
  by_contra hns
  unfold OMA.S_mo_422308.Simple at hns
  push_neg at hns
  rcases hns with ⟨S, hu, _, hmulS, hne1, hne2⟩
  have hcard_le : Fintype.card I ≤ 3 := by
    have hsum : (Fintype.card I : ℝ) ≤ OMA.S_mo_422308.FPDim F := by
      calc (Fintype.card I : ℝ) = ∑ _ : I, (1 : ℝ) := by simp
        _ ≤ ∑ i : I, F.dim i ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : 1 ≤ F.dim i := F.dim_ge_one i
          nlinarith
        _ = OMA.S_mo_422308.FPDim F := rfl
    have hlt4 : (Fintype.card I : ℝ) < 4 := by linarith
    have hnat : Fintype.card I < 4 := by exact_mod_cast hlt4
    omega
  have hss1 : ({F.unit} : Finset I) ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.singleton_subset_iff.mpr hu, hne1.symm⟩
  have hss2 : S ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.subset_univ S, hne2⟩
  have hcard1 : 1 < S.card := by
    simpa using Finset.card_lt_card hss1
  have hcard2 : S.card < Fintype.card I := by
    simpa using Finset.card_lt_card hss2
  have hScard : S.card = 2 := by omega
  have hIcard : Fintype.card I = 3 := by omega
  have herase_card : (S.erase F.unit).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hScard]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp herase_card
  have haS : a ∈ S := (Finset.erase_subset F.unit S) (ha_eq ▸ Finset.mem_singleton_self a)
  have hau : a ≠ F.unit := by
    intro h
    have : a ∈ S.erase F.unit := ha_eq ▸ Finset.mem_singleton_self a
    exact (Finset.mem_erase.mp this).1 h
  have hS_eq : S = {F.unit, a} := by
    have := Finset.insert_erase hu
    rw [ha_eq] at this
    exact this.symm
  have hdiff_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hIcard, hScard]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hb_mem : b ∈ Finset.univ \ S := hb_eq ▸ Finset.mem_singleton_self b
  have hbS : b ∉ S := (Finset.mem_sdiff.mp hb_mem).2
  have hbu : b ≠ F.unit := fun h => hbS (h ▸ hu)
  have hba : b ≠ a := fun h => hbS (h ▸ haS)
  have huniv_eq : (Finset.univ : Finset I) = {F.unit, a, b} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hkS : k ∈ S
    · rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hkS
      rcases hkS with rfl | rfl <;> tauto
    · have hkdiff : k ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkS⟩
      rw [hb_eq, Finset.mem_singleton] at hkdiff
      tauto
  have hsum_univ : ∀ f : I → ℝ, (∑ k : I, f k) = f F.unit + f a + f b := by
    intro f
    change (∑ k ∈ (Finset.univ : Finset I), f k) = f F.unit + f a + f b
    rw [huniv_eq]
    rw [Finset.sum_insert (by simp [hau.symm, hbu.symm]),
        Finset.sum_insert (by simp [hba.symm]), Finset.sum_singleton]
    ring
  have hfp_eq : 1 + F.dim a ^ 2 + F.dim b ^ 2 = 2 + C.dim true := by
    have h1 : OMA.S_mo_422308.FPDim F = F.dim F.unit ^ 2 + F.dim a ^ 2 + F.dim b ^ 2 := by
      unfold OMA.S_mo_422308.FPDim
      exact hsum_univ (fun k => F.dim k ^ 2)
    rw [F.dim_unit, one_pow] at h1
    linarith
  have ha_ge : 1 ≤ F.dim a := F.dim_ge_one a
  have hb_ge : 1 ≤ F.dim b := F.dim_ge_one b
  have ha_sq_le : F.dim a ^ 2 ≤ C.dim true := by nlinarith
  have ha_sq_lt : F.dim a ^ 2 < 2 := by linarith
  have hmul_aab : F.mul a a b = 0 := by
    by_contra hne
    have hpos : 0 < F.mul a a b := Nat.pos_of_ne_zero hne
    exact hbS (hmulS a haS a haS b hpos)
  have hdm_a := F.dim_mul a a
  rw [hsum_univ (fun k => (F.mul a a k : ℝ) * F.dim k)] at hdm_a
  rw [F.dim_unit, mul_one, hmul_aab, Nat.cast_zero, zero_mul, add_zero] at hdm_a
  have ha_dim1 : F.dim a = 1 := by
    set m0 := F.mul a a F.unit
    set m1 := F.mul a a a
    have hm0_lt : (m0 : ℝ) < 2 := by
      have : (0 : ℝ) ≤ (m1 : ℝ) * F.dim a := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have hm0_nat : m0 < 2 := by exact_mod_cast hm0_lt
    rcases (by omega : m0 = 0 ∨ m0 = 1) with hm0_0 | hm0_1
    · rw [hm0_0, Nat.cast_zero, zero_add] at hdm_a
      have h_eq : (m1 : ℝ) = F.dim a := by
        have hpos : 0 < F.dim a := by linarith
        exact mul_right_cancel₀ hpos.ne' (by linarith)
      have hm1_sq : (m1 : ℝ) ^ 2 < 2 := by nlinarith
      have hm1_ge : 1 ≤ m1 := by
        have : (1 : ℝ) ≤ (m1 : ℝ) := by linarith
        exact_mod_cast this
      have hm1_lt2 : m1 < 2 := by
        by_contra hge2
        have : 2 ≤ m1 := by omega
        have : (2 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast this
        nlinarith
      have : m1 = 1 := by omega
      rw [this, Nat.cast_one] at h_eq
      exact h_eq.symm
    · rw [hm0_1, Nat.cast_one] at hdm_a
      by_cases hm1_0 : m1 = 0
      · rw [hm1_0, Nat.cast_zero, zero_mul, add_zero] at hdm_a
        nlinarith
      · have hm1_ge : (1 : ℝ) ≤ (m1 : ℝ) := by
          have : 1 ≤ m1 := Nat.pos_of_ne_zero hm1_0
          exact_mod_cast this
        have : F.dim a * F.dim a ≥ 1 + F.dim a := by
          have : (m1 : ℝ) * F.dim a ≥ 1 * F.dim a :=
            mul_le_mul_of_nonneg_right hm1_ge (by linarith)
          linarith
        linarith
  have hb_sq : F.dim b ^ 2 = C.dim true := by
    rw [ha_dim1, one_pow] at hfp_eq
    linarith
  have hb_gt : 1 < F.dim b := by nlinarith
  have hb_lt : F.dim b < C.dim true := by nlinarith
  have hdm_b := F.dim_mul b b
  rw [hsum_univ (fun k => (F.mul b b k : ℝ) * F.dim k)] at hdm_b
  rw [F.dim_unit, mul_one, ha_dim1, mul_one] at hdm_b
  set n := F.mul b b F.unit + F.mul b b a
  set k := F.mul b b b
  have hdm_b' : (n : ℝ) + (k : ℝ) * F.dim b = C.dim true := by
    push_cast [n, k]
    linarith
  have hk_lt : (k : ℝ) < 2 := by
    have hk_le : (k : ℝ) * F.dim b ≤ C.dim true := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    nlinarith
  have hk_nat : k < 2 := by exact_mod_cast hk_lt
  rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
  · rw [hk0, Nat.cast_zero, zero_mul, add_zero] at hdm_b'
    exact OMA.S_mo_422308.Proof.not_nat_between_one_two n ⟨hdm_b'.symm ▸ hφ1, hdm_b'.symm ▸ hφ2⟩
  · rw [hk1, Nat.cast_one, one_mul] at hdm_b'
    have hn_pos : 0 < (n : ℝ) := by linarith
    have hn_lt : (n : ℝ) < 1 := by linarith
    exact OMA.S_mo_422308.Proof.not_nat_between_zero_one n ⟨hn_pos, hn_lt⟩
