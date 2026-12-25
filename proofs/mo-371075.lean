import OMAStatements.S_mo_371075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371075.main := by
  intro N _ _ _ B hsymm H K hH hodge hK ι C meet ample hKC p adj
  classical
  -- the orthogonal complement of K is negative definite
  have negK : ∀ D, B K D = 0 → D ≠ 0 → B D D < 0 := by
    intro D hKD hD
    set a := B H K with ha
    set b := B H D with hb
    have hE : B H (a • D - b • K) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← ha, ← hb]
      ring
    have hEE : B (a • D - b • K) (a • D - b • K) = a ^ 2 * B D D + b ^ 2 * B K K := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm D K, hKD]
      ring
    by_cases h0 : a • D - b • K = 0
    · have h1 := congrArg (B K) h0
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hKD, map_zero] at h1
      have hb0 : b = 0 := by
        have : b * B K K = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp this).resolve_right hK.ne'
      exact hodge D (by rw [← hb, hb0]) hD
    · have h1 := hodge _ hE h0
      rw [hEE] at h1
      have h2 : 0 ≤ b ^ 2 * B K K := mul_nonneg (sq_nonneg _) hK.le
      have h3 : a ^ 2 * B D D < 0 := by omega
      by_contra h4
      exact absurd h3 (not_lt.mpr (mul_nonneg (sq_nonneg _) (not_lt.mp h4)))
  have hC0 : ∀ i, C i ≠ 0 := by
    intro i hi
    have := ample i
    rw [hi, map_zero] at this
    exact lt_irrefl _ this
  have hsq : ∀ i, B (C i) (C i) = -2 ∧ p i = 0 := by
    intro i
    have h1 := negK _ (hKC i) (hC0 i)
    have h2 := adj i
    rw [hKC, add_zero] at h2
    omega
  have hmeet : ∀ i j, i ≠ j → B (C i) (C j) = 0 ∨ B (C i) (C j) = 1 := by
    intro i j hij
    have h0 := meet i j hij
    have hne : C i + C j ≠ 0 := by
      intro h
      have h1 := congrArg (B H) h
      rw [map_add, map_zero] at h1
      have := ample i
      have := ample j
      omega
    have h1 := negK (C i + C j) (by rw [map_add, hKC, hKC, add_zero]) hne
    simp only [map_add, LinearMap.add_apply] at h1
    rw [(hsq i).1, (hsq j).1, hsymm (C j) (C i)] at h1
    omega
  have hind : LinearIndependent ℤ C := by
    rw [linearIndependent_iff']
    intro s a hsum i hi
    set P := s.filter fun i => 0 < a i with hP
    set Q := s.filter fun i => a i < 0 with hQ
    set x := ∑ i ∈ P, a i • C i with hx
    set y := ∑ i ∈ Q, (-a i) • C i with hy
    have hxy : x = y := by
      have h1 : ∑ i ∈ s, a i • C i = x - y := by
        rw [hx, hy, hP, hQ, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy (a j) 0 with h | h | h
        · rw [if_neg (by omega), if_pos h, neg_smul, sub_neg_eq_add, zero_add]
        · simp [h]
        · rw [if_pos h, if_neg (by omega), sub_zero]
      rw [hsum] at h1
      exact sub_eq_zero.mp h1.symm
    have hKx : B K x = 0 := by
      rw [hx, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hKC, smul_zero]
    have hpos : 0 ≤ B x y := by
      rw [hy, map_sum]
      refine Finset.sum_nonneg fun l hl => ?_
      rw [hx, map_sum, LinearMap.sum_apply]
      refine Finset.sum_nonneg fun j hj => ?_
      rw [hP, Finset.mem_filter] at hj
      rw [hQ, Finset.mem_filter] at hl
      have hjl : j ≠ l := by
        rintro rfl
        omega
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (by omega) (mul_nonneg hj.2.le (meet j l hjl))
    have hx0 : x = 0 := by
      by_contra h
      have h1 := negK x hKx h
      rw [← hxy] at hpos
      omega
    have key : ∀ (T : Finset ι) (b : ι → ℤ), (∀ j ∈ T, 0 < b j) →
        ∑ j ∈ T, b j • C j = 0 → ∀ j, j ∉ T := by
      intro T b hb h j hj
      have h1 := congrArg (B H) h
      rw [map_sum, map_zero] at h1
      have h2 : 0 < ∑ l ∈ T, B H (b l • C l) := by
        refine Finset.sum_pos (fun l hl => ?_) ⟨j, hj⟩
        rw [map_smul, smul_eq_mul]
        exact mul_pos (hb l hl) (ample l)
      omega
    have hPe := key P a (fun j hj => (Finset.mem_filter.mp hj).2) (hx ▸ hx0) i
    have hQe := key Q (fun j => -a j)
      (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega) (hy ▸ hxy ▸ hx0) i
    rw [hP, Finset.mem_filter] at hPe
    rw [hQ, Finset.mem_filter] at hQe
    have h1 : ¬0 < a i := fun h => hPe ⟨hi, h⟩
    have h2 : ¬a i < 0 := fun h => hQe ⟨hi, h⟩
    omega
  have horth : ∀ D ∈ Submodule.span ℤ (Set.range C), B K D = 0 := by
    intro D hD
    have : Submodule.span ℤ (Set.range C) ≤ LinearMap.ker (B K) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hKC i
    exact this hD
  have hcard : Finite ι ∧ Nat.card ι + 1 ≤ Module.finrank ℤ N := by
    have hK0 : K ≠ 0 := by
      intro h
      rw [h, map_zero] at hK
      exact lt_irrefl _ hK
    have hopt : LinearIndependent ℤ (Sum.elim C fun _ : Unit => K) := by
      refine LinearIndependent.sum_type hind ?_ ?_
      · exact LinearIndependent.of_subsingleton () hK0
      · rw [Submodule.disjoint_def]
        intro D hD hDK
        rw [Set.range_const, Submodule.mem_span_singleton] at hDK
        obtain ⟨a, rfl⟩ := hDK
        have h1 := horth _ hD
        rw [map_smul, smul_eq_mul] at h1
        rw [(mul_eq_zero.mp h1).resolve_right hK.ne', zero_smul]
    have hfin : Finite ι := by
      have := hopt.finite
      exact Finite.of_injective (Sum.inl : ι → ι ⊕ Unit) Sum.inl_injective
    refine ⟨hfin, ?_⟩
    have := Fintype.ofFinite ι
    have h1 := hopt.fintype_card_le_finrank
    rwa [Fintype.card_sum, Fintype.card_unit, ← Nat.card_eq_fintype_card] at h1
  exact ⟨hsq, hmeet, hind, hcard, fun D hD hD0 => negK D (horth D hD) hD0⟩
