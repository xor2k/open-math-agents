import OMAStatements.S_oeis_a081053

open OMA.S_oeis_a081053

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081053.main := by
  intro k hk
  have hkmax : k ≤ 108 := (Finset.mem_Icc.mp hk).2
  have hcheck : ∀ n : Fin 109,
      (∃ p : Fin 11, p.val.Prime ∧ p.val ^ 2 ≤ n.val ∧
        (n.val - p.val ^ 2).Prime) ↔ n.val ∈ terms := by
    decide
  have hsearch := hcheck ⟨k, by omega⟩
  change (∃ p : Fin 11, p.val.Prime ∧ p.val ^ 2 ≤ k ∧
    (k - p.val ^ 2).Prime) ↔ k ∈ terms at hsearch
  rw [← hsearch]
  constructor
  · rintro ⟨p, q, hp, hq, heq⟩
    have hple : p < 11 := by
      by_contra hn
      have h11 : 11 ≤ p := by omega
      have hsq : 11 * 11 ≤ p * p := Nat.mul_le_mul h11 h11
      rw [pow_two] at heq
      omega
    refine ⟨⟨p, hple⟩, hp, ?_, ?_⟩
    · change p ^ 2 ≤ k
      omega
    · change (k - p ^ 2).Prime
      rwa [show k - p ^ 2 = q by omega]
  · rintro ⟨p, hp, hle, hq⟩
    exact ⟨p.val, k - p.val ^ 2, hp, hq, by omega⟩
