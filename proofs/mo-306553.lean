import OMAStatements.S_mo_306553

open OMA.S_mo_306553

theorem OMA.solution : type_of% @OMA.S_mo_306553.main := by
  constructor
  · intro A B C A' B' C' _ _ _ _ _ _ L L' φ hB hC i
    have hbij : ∀ j : ℤ, Function.Bijective (φ.mA (j + 1)) := by
      intro j
      constructor
      · -- Injectivity of φ.mA (j + 1)
        rw [injective_iff_map_eq_zero]
        intro a ha
        have hfa : φ.mB (j + 1) (L.f (j + 1) a) = 0 := by
          rw [φ.comm_f, ha, map_zero]
        have hf0 : L.f (j + 1) a = 0 := (hB (j + 1)).1 (by rwa [map_zero])
        obtain ⟨c, hc⟩ := (L.exact_A j a).mp hf0
        have hdc : L'.d j (φ.mC j c) = 0 := by
          rw [← φ.comm_d, hc, ha]
        obtain ⟨b', hb'⟩ := (L'.exact_C j (φ.mC j c)).mp hdc
        obtain ⟨b, hb⟩ := (hB j).2 b'
        have hgb : L.g j b = c := by
          apply (hC j).1
          rw [φ.comm_g, hb, hb']
        rw [← hc, ← hgb]
        exact (L.exact_C j (L.g j b)).mpr ⟨b, rfl⟩
      · -- Surjectivity of φ.mA (j + 1)
        intro a'
        obtain ⟨b, hb⟩ := (hB (j + 1)).2 (L'.f (j + 1) a')
        have hgb : φ.mC (j + 1) (L.g (j + 1) b) = 0 := by
          rw [φ.comm_g, hb]
          exact (L'.exact_B (j + 1) (L'.f (j + 1) a')).mpr ⟨a', rfl⟩
        have hg0 : L.g (j + 1) b = 0 := (hC (j + 1)).1 (by rwa [map_zero])
        obtain ⟨a₁, ha₁⟩ := (L.exact_B (j + 1) b).mp hg0
        have hdiff : L'.f (j + 1) (a' - φ.mA (j + 1) a₁) = 0 := by
          rw [map_sub, ← φ.comm_f, ha₁, hb, sub_self]
        obtain ⟨c', hc'⟩ := (L'.exact_A j (a' - φ.mA (j + 1) a₁)).mp hdiff
        obtain ⟨c, hc⟩ := (hC j).2 c'
        refine ⟨a₁ + L.d j c, ?_⟩
        rw [map_add, φ.comm_d, hc, hc', add_sub_cancel]
    have hidx : i - 1 + 1 = i := by omega
    rw [← hidx]
    exact hbij (i - 1)
  · -- Euler characteristic vanishing for a bounded exact sequence of finite-dim vector spaces
    intro k _ n V _ _ _ δ hinj hex hsurj
    have hker : ∀ i, i < n →
        Module.finrank k (LinearMap.ker (δ (i + 1))) =
        Module.finrank k (LinearMap.range (δ i)) := by
      intro i hi
      have hsub : LinearMap.range (δ i) = LinearMap.ker (δ (i + 1)) := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact (hex i hi (δ i y)).mpr ⟨y, rfl⟩
        · intro hx
          exact (hex i hi x).mp hx
      rw [hsub]
    have hker0 : Module.finrank k (LinearMap.ker (δ 0)) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    have hrang_n : Module.finrank k (LinearMap.range (δ n)) =
        Module.finrank k (V (n + 1)) := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    have hrank_null : ∀ i,
        (Module.finrank k (V i) : ℤ) =
        (Module.finrank k (LinearMap.ker (δ i)) : ℤ) +
        (Module.finrank k (LinearMap.range (δ i)) : ℤ) := by
      intro i
      have := LinearMap.finrank_range_add_finrank_ker (δ i)
      omega
    have htelescope : ∀ m : ℕ, m ≤ n →
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Module.finrank k (V i) : ℤ) =
        (-1 : ℤ) ^ m * (Module.finrank k (LinearMap.range (δ m)) : ℤ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [hrank_null 0, hker0]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), hrank_null (m + 1), hker m (by omega)]
        ring
    have hsum : ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i * (Module.finrank k (V i) : ℤ) =
        (-1 : ℤ) ^ n * (Module.finrank k (LinearMap.range (δ n)) : ℤ) +
        (-1 : ℤ) ^ (n + 1) * (Module.finrank k (V (n + 1)) : ℤ) := by
      rw [Finset.sum_range_succ, htelescope n le_rfl]
    rw [hsum, hrang_n]
    ring
