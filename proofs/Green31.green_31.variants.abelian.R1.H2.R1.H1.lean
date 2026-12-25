import OMAReductions.R_Green31_green_31_variants_abelian_R1_H2_R1

-- Step Green31.green_31.variants.abelian.R1.H2.R1.H1: hypothesis H1 of reduction Green31.green_31.variants.abelian.R1.H2.R1
-- Credit: @chrisneeley

open Finset

private lemma sidon_pair_eq {K : Type*} [Field K] {x y u v : K}
    (hsum : x + y = u + v) (hprod : x * y = u * v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have h0 : (x - u) * (x - v) = 0 := by
    calc
      (x - u) * (x - v) = x ^ 2 - (u + v) * x + u * v := by ring
      _ = x ^ 2 - (x + y) * x + x * y := by rw [← hsum, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp h0 with hxu | hxv
  · have h1 : x = u := sub_eq_zero.mp hxu
    left
    refine ⟨h1, ?_⟩
    rw [h1] at hsum
    exact add_left_cancel hsum
  · have h1 : x = v := sub_eq_zero.mp hxv
    right
    refine ⟨h1, ?_⟩
    rw [h1] at hsum
    rw [add_comm u v] at hsum
    exact add_left_cancel hsum

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R1_H2_R1.H1 := by
  classical
  intro G _ _ _ ⟨K, _, _, f, hf, hcard⟩
  let φ : K → G := fun x =>
    if (2 : K) ≠ 0 then f (x, x ^ 2) else f (x, x ^ 3)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_cases h2 : (2 : K) ≠ 0
    · simp only [φ, if_pos h2] at hxy
      exact congrArg Prod.fst (hf hxy)
    · simp only [φ, if_neg h2] at hxy
      exact congrArg Prod.fst (hf hxy)
  let A : Finset G := Finset.univ.image φ
  have hA_card : A.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
  let sum2 : Finset G → G := fun s => ∑ x ∈ s, x
  have hsum2_inj : Set.InjOn sum2 (A.powersetCard 2 : Set (Finset G)) := by
    intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs ht
    rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
    rcases Finset.card_eq_two.mp ht.2 with ⟨c, d, hcd, rfl⟩
    have ha : a ∈ A := hs.1 (by simp)
    have hb : b ∈ A := hs.1 (by simp)
    have hc : c ∈ A := ht.1 (by simp)
    have hd : d ∈ A := ht.1 (by simp)
    rcases Finset.mem_image.mp ha with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, -, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨v, -, rfl⟩
    have hxy : x ≠ y := fun h => hab (by rw [h])
    simp only [sum2, Finset.sum_pair hab, Finset.sum_pair hcd] at hst
    have hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      by_cases h2 : (2 : K) ≠ 0
      · simp only [φ, if_pos h2, ← map_add] at hst
        have heq := hf hst
        have hsum : x + y = u + v := congrArg Prod.fst heq
        have hsq : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2 := congrArg Prod.snd heq
        have h2prod : (2 : K) * (x * y) = (2 : K) * (u * v) := by
          calc
            (2 : K) * (x * y) = (x + y) ^ 2 - (x ^ 2 + y ^ 2) := by ring
            _ = (u + v) ^ 2 - (u ^ 2 + v ^ 2) := by rw [hsum, hsq]
            _ = (2 : K) * (u * v) := by ring
        exact sidon_pair_eq hsum (mul_left_cancel₀ h2 h2prod)
      · rw [not_ne_iff] at h2
        simp only [φ, if_neg (not_not.mpr h2), ← map_add] at hst
        have heq := hf hst
        have hsum : x + y = u + v := congrArg Prod.fst heq
        have hcube : x ^ 3 + y ^ 3 = u ^ 3 + v ^ 3 := congrArg Prod.snd heq
        have hxy_ne : x + y ≠ 0 := by
          intro h0
          apply hxy
          calc
            x = x + (x + y) - (x + y) := by ring
            _ = (2 : K) * x + y - (x + y) := by ring
            _ = 0 * x + y - 0 := by rw [h2, h0]
            _ = y := by ring
        have h3eq : (3 : K) = 1 := by
          calc
            (3 : K) = (2 : K) + 1 := by norm_num
            _ = 0 + 1 := by rw [h2]
            _ = 1 := zero_add 1
        have hprod_mul : (x * y) * (x + y) = (u * v) * (x + y) := by
          calc
            (x * y) * (x + y) = (3 : K) * (x * y) * (x + y) := by rw [h3eq, one_mul]
            _ = (x + y) ^ 3 - (x ^ 3 + y ^ 3) := by ring
            _ = (u + v) ^ 3 - (u ^ 3 + v ^ 3) := by rw [hsum, hcube]
            _ = (3 : K) * (u * v) * (u + v) := by ring
            _ = (u * v) * (x + y) := by rw [h3eq, one_mul, ← hsum]
        exact sidon_pair_eq hsum (mul_right_cancel₀ hxy_ne hprod_mul)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  have hsub : (A.powersetCard 2).image sum2 ⊆ A.offDiag.image (fun z : G × G => z.1 + z.2) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨s, hs, rfl⟩
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
    · exact Finset.mem_offDiag.mpr ⟨hs.1 (by simp), hs.1 (by simp), hab⟩
    · simp [sum2, Finset.sum_pair hab]
  have hchoose_le : Nat.choose A.card 2 ≤ (A.offDiag.image (fun z : G × G => z.1 + z.2)).card := by
    calc
      Nat.choose A.card 2 = (A.powersetCard 2).card := (Finset.card_powersetCard 2 A).symm
      _ = ((A.powersetCard 2).image sum2).card := (Finset.card_image_of_injOn hsum2_inj).symm
      _ ≤ (A.offDiag.image (fun z : G × G => z.1 + z.2)).card := Finset.card_le_card hsub
  have hsqrt : 2 * Real.sqrt (Fintype.card G) ≤ 75 * (Fintype.card K : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 75 * (Fintype.card K : ℝ) / 2 := by positivity
    have hsq : (Fintype.card G : ℝ) ≤ (75 * (Fintype.card K : ℝ) / 2) ^ 2 := by
      have hcast : (4 : ℝ) * (Fintype.card G : ℝ) ≤ 75 ^ 2 * ((Fintype.card K : ℝ) ^ 2) := by
        exact_mod_cast hcard
      linarith
    have hle := Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩
    linarith
  refine ⟨A, ?_⟩
  have hchoose_real : (Nat.choose A.card 2 : ℝ) ≤
      ((A.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ) := by
    exact_mod_cast hchoose_le
  rw [hA_card] at hchoose_real ⊢
  linarith
