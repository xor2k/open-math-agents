import OMAStatements.S_oeis_a389638

namespace OMA.A389638H

def L : List Nat := [2,3,5,7,11,13,17,19]

lemma fwd : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, ∀ s ∈ L, p^2+q^2+r^2+s^2 ≤ 396 →
    (p^2+q^2+r^2+s^2) / 2 ∈ OMA.S_oeis_a389638.terms ∨ (p^2+q^2+r^2+s^2) % 2 = 1 := by
  decide +kernel

lemma bwd : ∀ k ∈ OMA.S_oeis_a389638.terms, ∃ p ∈ L, ∃ q ∈ L, ∃ r ∈ L, ∃ s ∈ L,
    2 * k = p^2+q^2+r^2+s^2 := by
  decide +kernel

lemma memL {p : Nat} (hp : p.Prime) (h : p ^ 2 ≤ 396) : p ∈ L := by
  have : p ≤ 19 := by nlinarith
  interval_cases p <;> first | (simp [L]; done) | (exfalso; norm_num at hp)

lemma primeL {p : Nat} (h : p ∈ L) : p.Prime := by
  simp [L] at h; rcases h with h|h|h|h|h|h|h|h <;> subst h <;> norm_num

end OMA.A389638H

open OMA.A389638H in
theorem OMA.solution : type_of% @OMA.S_oeis_a389638.main := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  constructor
  · rintro ⟨p, q, r, s, hp, hq, hr, hs, h⟩
    have := fwd p (memL hp (by nlinarith [sq_nonneg q])) q (memL hq (by nlinarith))
      r (memL hr (by nlinarith)) s (memL hs (by nlinarith)) (by omega)
    rw [← h, Nat.mul_div_cancel_left _ (by norm_num)] at this
    rcases this with h1 | h1
    · exact h1
    · omega
  · intro h
    obtain ⟨p, hp, q, hq, r, hr, s, hs, e⟩ := bwd k h
    exact ⟨p, q, r, s, primeL hp, primeL hq, primeL hr, primeL hs, e⟩
