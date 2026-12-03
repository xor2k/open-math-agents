import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1
import Mathlib

/-!
For `x ≤ y`, the primes up to `y + x` split into the primes up to `y` and those in
`(y, y + x]`. Commutativity of addition handles the other ordering of `x` and `y`.
-/

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h x y hx hy
  have card_primes (n : ℕ) : ((Finset.Ioc 0 n).filter Nat.Prime).card = Nat.primeCounting n := by
    have hfinset : (Finset.Ioc 0 n).filter Nat.Prime = Nat.primesLE n := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hpn⟩, hp⟩ => ⟨hpn, hp⟩, fun ⟨hpn, hp⟩ => ⟨⟨hp.pos, hpn⟩, hp⟩⟩
    rw [hfinset, Nat.primesLE_card_eq_primeCounting]
  have ordered (a b : ℕ) (ha : 27 ≤ a) (hab : a ≤ b) :
      HardyLittlewood.SecondHardyLittlewoodConjectureFor a b := by
    have hdisjoint : Disjoint ((Finset.Ioc 0 b).filter Nat.Prime)
        ((Finset.Ioc b (b + a)).filter Nat.Prime) :=
      Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le (le_refl b))
    have hsplit : Nat.primeCounting (b + a) =
        Nat.primeCounting b + ((Finset.Ioc b (b + a)).filter Nat.Prime).card := by
      rw [← card_primes (b + a), ← card_primes b,
        ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le b) (Nat.le_add_right b a),
        Finset.filter_union, Finset.card_union_of_disjoint hdisjoint]
    have hwindow := h a b ha hab
    rw [card_primes] at hwindow
    rw [HardyLittlewood.SecondHardyLittlewoodConjectureFor, add_comm a b, hsplit,
      add_comm (Nat.primeCounting a) (Nat.primeCounting b)]
    exact Nat.add_le_add_left hwindow _
  rcases le_total x y with hxy | hyx
  · exact ordered x y hx hxy
  · simpa only [HardyLittlewood.SecondHardyLittlewoodConjectureFor, add_comm] using
      ordered y x hy hyx
