import OMAStatements.S_mo_381323

open OMA.S_mo_381323

theorem OMA.solution : type_of% @OMA.S_mo_381323.main := by
  intro n s hs
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have sumOn : ∀ (f : Fin (n + 1) → ℝ), (∀ k, k ∉ s → f k = 0) → ∑ k, f k = ∑ k ∈ s, f k := by
    intro f hf
    exact (Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => hf k hk)).symm
  have baryOff : ∀ k, k ∉ s → bary n s k = 0 := fun k hk => by simp [bary, hk]
  have barySum : ∑ k, bary n s k = 1 := by
    rw [sumOn _ baryOff, Finset.sum_congr rfl (g := fun _ => (s.card : ℝ)⁻¹) (fun k hk => by simp [bary, hk])]
    simp [hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_stdSimplex ℝ (Fin (n + 1)) hx.1 hy.1 ha hb hab, fun i hi k => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 i hi k) ha)
      (mul_le_mul_of_nonneg_left (hy.2 i hi k) hb)
  · ext l
    constructor
    · rintro ⟨⟨hl, hmax⟩, hz⟩
      obtain ⟨i0, hi0⟩ := hs
      have heq : ∀ i ∈ s, l i = l i0 := fun i hi =>
        le_antisymm (hmax i0 hi0 i) (hmax i hi i0)
      have h1 : (s.card : ℝ) * l i0 = 1 := by
        have := hl.2
        rw [sumOn l hz, Finset.sum_congr rfl heq] at this
        simpa using this
      have h2 : l i0 = (s.card : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [Set.mem_singleton_iff]
      funext k
      by_cases hk : k ∈ s
      · simp [bary, hk, heq k hk, h2]
      · rw [baryOff k hk, hz k hk]
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨⟨⟨fun k => ?_, barySum⟩, fun i hi k => ?_⟩, baryOff⟩
      · unfold bary
        split_ifs
        · positivity
        · exact le_refl _
      · unfold bary
        rw [if_pos hi]
        split_ifs
        · exact le_refl _
        · positivity
  · intro t hst l hl
    exact ⟨hl.1, fun i hi k => hl.2 i (hst hi) k⟩
  · intro v _
    let m : ℝ := (s.card : ℝ)⁻¹ * ∑ k ∈ s, v k
    let a : Fin (n + 1) → ℝ := fun k => if k ∈ s then v k - m else 0
    have aoff : ∀ k, k ∉ s → a k = 0 := fun k hk => by simp [a, hk]
    have aon : ∀ k ∈ s, a k = v k - m := fun k hk => by simp [a, hk]
    refine ⟨a, ⟨aoff, ?_, ?_⟩, ?_⟩
    · rw [sumOn a aoff, Finset.sum_congr rfl aon, Finset.sum_sub_distrib]
      simp [m, hc]
    · intro i hi j hj
      rw [aon i hi, aon j hj]
      ring
    · rintro b ⟨boff, bsum, bconst⟩
      funext k
      by_cases hk : k ∈ s
      · have h1 : ∑ j ∈ s, (v j - b j) = ∑ j ∈ s, (v k - b k) :=
          Finset.sum_congr rfl (fun j hj => bconst j hj k hk)
        rw [Finset.sum_sub_distrib, ← sumOn b boff, bsum, sub_zero] at h1
        simp only [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 : m = v k - b k := by
          simp only [m]
          rw [h1]
          field_simp
        rw [aon k hk, h2]
        ring
      · rw [boff k hk, aoff k hk]
  · intro l hl
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
    refine ⟨i, hl, fun j hj k => ?_⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    exact hi k (Finset.mem_univ _)
