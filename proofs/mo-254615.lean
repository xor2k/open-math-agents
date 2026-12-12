import OMAStatements.S_mo_254615
import Mathlib.Tactic

namespace OMA.HyperbolicCount

private def natPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 * p.2 = n

private noncomputable def intPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    fun p => p.1 * p.2 = (n : ℤ)

private theorem mem_natPairs {n : ℕ} (hn : 0 < n) (p : ℕ × ℕ) :
    p ∈ natPairs n ↔ p.1 * p.2 = n := by
  simp only [natPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hp
  have ha : p.1 ∣ n := ⟨p.2, hp.symm⟩
  have hb : p.2 ∣ n := ⟨p.1, by simpa [mul_comm] using hp.symm⟩
  have hne : p.1 * p.2 ≠ 0 := by simpa only [hp] using hn.ne'
  obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hne
  exact ⟨⟨Nat.pos_of_ne_zero ha', Nat.le_of_dvd hn ha⟩,
    ⟨Nat.pos_of_ne_zero hb', Nat.le_of_dvd hn hb⟩⟩

private theorem card_natPairs {n : ℕ} (hn : 0 < n) :
    (natPairs n).card = n.divisors.card := by
  have heq : natPairs n = n.divisorsAntidiagonal := by
    ext p
    rw [mem_natPairs hn, Nat.mem_divisorsAntidiagonal, and_iff_left hn.ne']
  let e : ℕ ↪ ℕ × ℕ := ⟨fun d => (d, n / d), fun _ _ h => congrArg Prod.fst h⟩
  have hmap : n.divisors.map e = n.divisorsAntidiagonal := Nat.map_div_right_divisors
  rw [heq, ← hmap, Finset.card_map]

private def signedPair : Bool × (ℕ × ℕ) → ℤ × ℤ
  | (false, a, b) => ((a : ℤ), (b : ℤ))
  | (true, a, b) => (-(a : ℤ), -(b : ℤ))

private theorem card_intPairs {n : ℕ} (hn : 0 < n) :
    (intPairs n).card = 2 * (natPairs n).card := by
  let s := (Finset.univ : Finset Bool) ×ˢ natPairs n
  have hcard : s.card = (intPairs n).card := by
    apply Finset.card_bij (s := s) (fun p _ => signedPair p)
    · rintro ⟨sign, a, b⟩ hp
      have hm := (Finset.mem_product.mp hp).2
      simp only [natPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
      obtain ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hab⟩ := hm
      have hmul : (a : ℤ) * (b : ℤ) = (n : ℤ) := by exact_mod_cast hab
      cases sign <;>
        simp only [signedPair, intPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, neg_mul_neg, hmul, and_true] <;> omega
    · rintro ⟨sign, a, b⟩ hp ⟨sign', c, d⟩ hq he
      have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      have hc := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1
      have ha' := (Finset.mem_Icc.mp (Finset.mem_product.mp ha).1).1
      have hc' := (Finset.mem_Icc.mp (Finset.mem_product.mp hc).1).1
      change 1 ≤ a at ha'
      change 1 ≤ c at hc'
      change signedPair (sign, a, b) = signedPair (sign', c, d) at he
      cases sign <;> cases sign' <;> simp only [signedPair, Prod.mk.injEq] at he
      all_goals
        first
        | exfalso
          omega
        | have hac : a = c := by omega
          have hbd : b = d := by omega
          subst c
          subst d
          rfl
    · rintro ⟨x, y⟩ hp
      have hmul : x * y = (n : ℤ) := (Finset.mem_filter.mp hp).2
      have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
      have hs := Int.mul_pos_iff.mp (hmul.symm ▸ hn')
      have hab : x.natAbs * y.natAbs = n := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
      have hm : (x.natAbs, y.natAbs) ∈ natPairs n := (mem_natPairs hn _).2 hab
      rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine ⟨(false, x.natAbs, y.natAbs), Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
        simp only [signedPair, Prod.mk.injEq]
        omega
      · refine ⟨(true, x.natAbs, y.natAbs), Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
        simp only [signedPair, Prod.mk.injEq]
        omega
  rw [← hcard, Finset.card_product]
  rfl

end OMA.HyperbolicCount

open OMA.HyperbolicCount in
theorem OMA.solution : type_of% @OMA.S_mo_254615.main := by
  intro n hn
  exact ⟨card_natPairs hn, (card_intPairs hn).trans (congrArg (2 * ·) (card_natPairs hn))⟩
