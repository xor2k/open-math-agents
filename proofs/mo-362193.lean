import OMAStatements.S_mo_362193

open OMA.S_mo_362193

lemma mo362193_bounded_representation {p c : ℕ} (hp : p < 500) (hc : 27 ≤ c) :
    (∃ (x : Fin 23) (y : Fin 5), p = x.val ^ 2 + c * y.val ^ 2) ↔
      (∃ x y : ℕ, p = x ^ 2 + c * y ^ 2) := by
  constructor
  · rintro ⟨x, y, heq⟩
    exact ⟨x.val, y.val, heq⟩
  · rintro ⟨x, y, heq⟩
    have hx : x < 23 := by
      by_cases h : 23 ≤ x
      · have hs : 529 ≤ x ^ 2 := Nat.pow_le_pow_left h 2
        omega
      · omega
    have hy : y < 5 := by
      by_cases h : 5 ≤ y
      · have hs : 25 ≤ y ^ 2 := Nat.pow_le_pow_left h 2
        have ht : 675 ≤ c * y ^ 2 := Nat.mul_le_mul hc hs
        omega
      · omega
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, heq⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma mo362193_cubic_check :
    ∀ p : Fin 500, p.val % 3 = 1 → p.val.Prime →
      (2 ^ ((p.val - 1) / 3) % p.val = 1 ↔
        ∃ (x : Fin 23) (y : Fin 5), p.val = x.val ^ 2 + 27 * y.val ^ 2) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma mo362193_biquadratic_check :
    ∀ p : Fin 500, p.val % 4 = 1 → p.val.Prime →
      (2 ^ ((p.val - 1) / 4) % p.val = 1 ↔
        ∃ (x : Fin 23) (y : Fin 5), p.val = x.val ^ 2 + 64 * y.val ^ 2) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  constructor
  · intro p hp hprime hmod
    exact (mo362193_cubic_check ⟨p, hp⟩ hmod hprime).trans
      (mo362193_bounded_representation hp (by decide : 27 ≤ 27))
  · intro p hp hprime hmod
    exact (mo362193_biquadratic_check ⟨p, hp⟩ hmod hprime).trans
      (mo362193_bounded_representation hp (by decide : 27 ≤ 64))
