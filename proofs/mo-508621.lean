import OMAStatements.S_mo_508621

namespace OMA.Mo508621

/-- Eliminating the square root of `-1` gives the quartic
`(t² + 7)² + 16 = t⁴ + 14t² + 65`. -/
private lemma quartic_iff {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s)) ↔
      ∃ t : ZMod p, (t ^ 2 + 7) ^ 2 + 16 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨s, hs, t, ht⟩
    refine ⟨t, ?_⟩
    have h : t ^ 2 + 7 = 4 * s := by
      rw [pow_two, ← ht]
      ring
    rw [h, mul_pow, hs]
    ring
  · rintro ⟨t, ht⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      exact h₂ (le_antisymm hle hp.two_le)
    have hfour : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by ring]
      exact mul_ne_zero htwo htwo
    refine ⟨(t ^ 2 + 7) / 4, ?_, t, ?_⟩
    · rw [div_pow, div_eq_iff (pow_ne_zero 2 hfour)]
      calc
        (t ^ 2 + 7) ^ 2 = -16 := eq_neg_of_add_eq_zero_left ht
        _ = -1 * (4 : ZMod p) ^ 2 := by ring
    · rw [mul_comm (4 : ZMod p), div_mul_cancel₀ _ hfour]
      ring

private def represents (p : ℕ) : Bool :=
  (List.range 23).any fun x =>
    (List.range 3).any fun y => p == x ^ 2 + 65 * y ^ 2

private lemma represents_iff {p : ℕ} (hp : p < 500) :
    represents p = true ↔ ∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2 := by
  simp only [represents, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨x, _, y, _, h⟩
    exact ⟨x, y, h⟩
  · rintro ⟨x, y, h⟩
    have hx : x < 23 := by
      by_contra! hx
      have hxx : 23 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      omega
    have hy : y < 3 := by
      by_contra! hy
      have hyy : 3 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
      omega
    exact ⟨x, hx, y, hy, h⟩

private def hasResidue (p : ℕ) (f : ℕ → ℕ) (a : ℕ) : Bool :=
  (List.range p).any fun t => f t % p == a % p

private lemma hasResidue_iff {p a : ℕ} [NeZero p] {f : ℕ → ℕ} {g : ZMod p → ZMod p}
    (hfg : ∀ t : ℕ, (f t : ZMod p) = g t) :
    hasResidue p f a = true ↔ ∃ t : ZMod p, g t = a := by
  simp only [hasResidue, List.any_eq_true, List.mem_range, beq_iff_eq,
    ← ZMod.natCast_eq_natCast_iff', hfg]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.val, t.val_lt, by simpa only [ZMod.natCast_zmod_val] using ht⟩

private def residueConditions (p : ℕ) : Bool :=
  hasResidue p (· ^ 2) 5 && hasResidue p (· ^ 2) 13 &&
    hasResidue p (fun t => (t ^ 2 + 7) ^ 2 + 16) 0

private lemma residueConditions_iff {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    residueConditions p = true ↔
      IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧
        ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have square (a : ℕ) : hasResidue p (· ^ 2) a = true ↔ IsSquare (a : ZMod p) := by
    rw [hasResidue_iff (g := fun t => t ^ 2) (by simp), IsSquare]
    simp only [pow_two, eq_comm]
  have quartic :
      hasResidue p (fun t => (t ^ 2 + 7) ^ 2 + 16) 0 = true ↔
        ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s) := by
    rw [quartic_iff hp h₂]
    simpa only [Nat.cast_zero] using
      (hasResidue_iff (p := p) (a := 0) (g := fun t => (t ^ 2 + 7) ^ 2 + 16)
        (by intro t; push_cast; rfl))
  simp only [residueConditions, Bool.and_eq_true, square, quartic, and_assoc]
  rfl

private def agrees (p : ℕ) : Bool :=
  if p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 13 then represents p == residueConditions p else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma all_agree : (List.range 500).all agrees = true := by
  decide +kernel

-- adapted from `coeff_polyOfIntList_mul_sparse_lt` in proofs/mo-134137.lean
private lemma agrees_of_lt {p : ℕ} (hp : p < 500) : agrees p = true :=
  List.all_eq_true.mp all_agree p (List.mem_range.mpr hp)

end OMA.Mo508621

theorem OMA.solution : type_of% @OMA.S_mo_508621.main := by
  intro p hp hlt h₂ h₅ h₁₃
  have h := OMA.Mo508621.agrees_of_lt hlt
  have heq : OMA.Mo508621.represents p = OMA.Mo508621.residueConditions p := by
    simpa [OMA.Mo508621.agrees, hp, h₂, h₅, h₁₃] using h
  rw [← OMA.Mo508621.represents_iff hlt, ← OMA.Mo508621.residueConditions_iff hp h₂, heq]
