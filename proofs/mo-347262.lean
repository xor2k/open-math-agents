import OMAStatements.S_mo_347262

namespace OMA_mo_347262

open OMA.S_mo_347262

private lemma eq_zero_of_last_eq_zero {M : ℕ} {x : Triple}
    (hx : Balanced M x) (hc : x.2.2 = 0) : x = 0 := by
  obtain ⟨a, b, c⟩ := x
  change c = 0 at hc
  subst c
  change a + b = M * 0 at hx
  rw [Nat.mul_zero] at hx
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hx
  rfl

private lemma atom_iff_balanced_and_last_eq_one (M : ℕ) (x : Triple) :
    Atom M x ↔ Balanced M x ∧ x.2.2 = 1 := by
  constructor
  · rintro ⟨hx, hne, hatom⟩
    refine ⟨hx, ?_⟩
    obtain ⟨a, b, c⟩ := x
    change c = 1
    change a + b = M * c at hx
    have hc : c ≠ 0 := fun h => hne (eq_zero_of_last_eq_zero hx h)
    by_contra h
    have hc' : (c - 1).succ = c := by omega
    have hmul : M * c = M * (c - 1) + M := by
      rw [← Nat.mul_succ, hc']
    rw [hmul] at hx
    -- Take as much of the first coordinate as possible in a summand of height one.
    let d := min a M
    have hda : d ≤ a := min_le_left _ _
    have hdM : d ≤ M := min_le_right _ _
    have hdb : M - d ≤ b := by
      dsimp [d]
      omega
    have hu : Balanced M (d, M - d, 1) := by
      change d + (M - d) = M * 1
      rw [Nat.mul_one]
      omega
    have hv : Balanced M (a - d, b - (M - d), c - 1) := by
      change (a - d) + (b - (M - d)) = M * (c - 1)
      omega
    have huv : (d, M - d, 1) + (a - d, b - (M - d), c - 1) = ((a, b, c) : Triple) := by
      change (d + (a - d), M - d + (b - (M - d)), 1 + (c - 1)) = (a, b, c)
      simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega⟩
    rcases hatom _ _ hu hv huv with hu0 | hv0
    · have hlast := congrArg (fun y : Triple => y.2.2) hu0
      change 1 = 0 at hlast
      omega
    · have hlast := congrArg (fun y : Triple => y.2.2) hv0
      change c - 1 = 0 at hlast
      omega
  · rintro ⟨hx, hc⟩
    refine ⟨hx, ?_, ?_⟩
    · intro h
      rw [h] at hc
      exact Nat.zero_ne_one hc
    · intro u v hu hv huv
      have hlast : u.2.2 + v.2.2 = 1 := by
        change (u + v).2.2 = 1
        rw [huv, hc]
      have hzero : u.2.2 = 0 ∨ v.2.2 = 0 := by omega
      exact hzero.imp (eq_zero_of_last_eq_zero hu) (eq_zero_of_last_eq_zero hv)

end OMA_mo_347262

open OMA.S_mo_347262 OMA_mo_347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  constructor
  · intro x
    rw [atom_iff_balanced_and_last_eq_one, generators, Finset.mem_image]
    constructor
    · obtain ⟨a, b, c⟩ := x
      rintro ⟨hab, hc⟩
      change c = 1 at hc
      subst c
      change a + b = M * 1 at hab
      rw [Nat.mul_one] at hab
      have hb : M - a = b := by omega
      exact ⟨a, Finset.mem_range.mpr (by omega), by rw [hb]⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i ≤ M := Finset.mem_range_succ_iff.mp hi
      refine ⟨?_, rfl⟩
      change i + (M - i) = M * 1
      rw [Nat.mul_one, Nat.add_sub_of_le hi']
  · unfold generators
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    exact congrArg Prod.fst h
