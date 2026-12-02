import OMAStatements.S_mo_33767
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Sylow

private theorem mem_of_coprime_order_index {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {g : G} (h : (orderOf g).Coprime N.index) : g ∈ N := by
  let q := QuotientGroup.mk' N
  have hdvd : orderOf (q g) ∣ Nat.gcd (orderOf g) N.index :=
    Nat.dvd_gcd (orderOf_map_dvd q g) (orderOf_dvd_natCard (q g))
  rw [h.gcd_eq_one] at hdvd
  exact (QuotientGroup.eq_one_iff g).mp
    (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd))

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  constructor
  · intro G _ _ k hG
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 3 (hG ▸ dvd_mul_right (3 ^ k) 2)
    have hindex : H.index = 2 := by
      apply mul_left_cancel₀ (pow_ne_zero k (by decide : (3 : ℕ) ≠ 0))
      rw [← hH, H.card_mul_index, hH, hG]
    exact ⟨H, H.normal_of_index_eq_two hindex, hH⟩
  · rintro ⟨N, hN, hcard⟩
    let : N.Normal := hN
    have hS : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide
    have hindex := N.card_mul_index.trans hS
    rcases hcard with h8 | h3
    · have hindex3 : N.index = 3 := by
        rw [h8] at hindex
        omega
      have htop : N = ⊤ := by
        rw [← top_le_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
        intro g (hg : g.IsSwap)
        apply mem_of_coprime_order_index N
        rw [hg.orderOf, hindex3]
        decide
      simp [htop] at hindex3
    · have hindex8 : N.index = 8 := by
        rw [h3] at hindex
        omega
      have hle : alternatingGroup (Fin 4) ≤ N := by
        rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
        intro g (hg : g.IsThreeCycle)
        apply mem_of_coprime_order_index N
        rw [hg.orderOf, hindex8]
        decide
      have hdvd := Subgroup.card_dvd_of_le hle
      rw [h3, nat_card_alternatingGroup, Nat.card_fin] at hdvd
      exact (by decide : ¬ (12 ∣ 3)) hdvd
