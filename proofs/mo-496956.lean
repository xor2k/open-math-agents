import OMAStatements.S_mo_496956

open OMA.S_mo_496956

theorem OMA.solution : type_of% @OMA.S_mo_496956.main := by
  intro k _ c n1 n2 hc
  let T : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (n2 + 1).toNat).sigma fun j => Finset.range (n1 + c * (j : ℤ) + 1).toNat
  let e : (Σ _ : ℕ, ℕ) → ℤ × ℤ := fun x => ((x.2 : ℤ), (x.1 : ℤ))
  have he : Function.Injective e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [e, Prod.mk.injEq, Nat.cast_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hH : H0 k c n1 n2 = Finsupp.supported k k ((T.image e : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    unfold H0
    rw [← Finsupp.supported_inter, ← Finsupp.supported_inter, ← Finsupp.supported_inter]
    congr 1
    ext ⟨i, j⟩
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image,
      Finset.mem_coe]
    constructor
    · rintro ⟨⟨⟨⟨hi, hj⟩, h1, _⟩, _, h2⟩, _⟩
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      refine ⟨⟨b, a⟩, ?_, rfl⟩
      simp only [T, Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨⟨b, a⟩, hx, h⟩
      simp only [T, Finset.mem_sigma, Finset.mem_range] at hx
      simp only [e, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : (a : ℤ) ≤ n1 + c * (b : ℤ) := by omega
      have h2 : (b : ℤ) ≤ n2 := by omega
      have h3 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      have h4 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
      exact ⟨⟨⟨⟨h3, h4⟩, h1, h4⟩, h3, h2⟩, h1, h2⟩
  have hdim : Module.finrank k (H0 k c n1 n2) = (T.image e).card := by
    rw [hH, (Finsupp.supportedEquivFinsupp (R := k) (M := k)
      ((T.image e : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).finrank_eq, Module.finrank_finsupp_self]
    simp
  refine ⟨?_, ?_⟩
  · rw [hdim, Finset.card_image_of_injective _ he]
    simp [T, Finset.card_sigma]
  constructor
  · intro h
    rw [Ne, Submodule.eq_bot_iff] at h
    push_neg at h
    obtain ⟨f, hf, hf0⟩ := h
    rw [hH, Finsupp.mem_supported] at hf
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hf0
    have := hf hm
    rw [Finset.coe_image, Set.mem_image] at this
    obtain ⟨⟨b, a⟩, hx, _⟩ := this
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx
    have h2 : (b : ℤ) ≤ n2 := by omega
    have h3 : c * (b : ℤ) ≤ c * n2 := mul_le_mul_of_nonneg_left h2 hc
    omega
  · rintro ⟨h2, h1⟩ h
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h2
    have hmem : (⟨b, 0⟩ : Σ _ : ℕ, ℕ) ∈ T := by
      simp only [T, Finset.mem_sigma, Finset.mem_range]
      omega
    have : Finsupp.single (e ⟨b, 0⟩) (1 : k) ∈ H0 k c n1 (b : ℤ) := by
      rw [hH]
      exact Finsupp.single_mem_supported k 1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hmem))
    rw [h, Submodule.mem_bot, Finsupp.single_eq_zero] at this
    exact one_ne_zero this
