import OMAStatements.S_mo_327547

namespace OMA.S_mo_327547.Helper

private lemma binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [binom, binom_eq_zero_of_lt n k h1, binom_eq_zero_of_lt n (k + 1) h2]

private lemma binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

private lemma gaSeries_eq (m : Nat) (x : Int) : gaSeries m x = (m : Int) * x := by
  induction m with
  | zero => simp [gaSeries]
  | succ m ih =>
    simp [gaSeries, ih]
    ring

private lemma gmSeries_eq (m : Nat) (x : Int) : 1 + gmSeries m x = (1 + x) ^ m := by
  induction m with
  | zero => simp [gmSeries]
  | succ m ih =>
    calc
      1 + gmSeries (m + 1) x
          = 1 + (gmSeries m x + x + gmSeries m x * x) := rfl
      _ = (1 + gmSeries m x) * (1 + x) := by ring
      _ = (1 + x) ^ m * (1 + x) := by rw [ih]
      _ = (1 + x) ^ (m + 1) := by ring

end OMA.S_mo_327547.Helper

theorem OMA.solution : type_of% @OMA.S_mo_327547.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_mo_327547.weierDelta OMA.S_mo_327547.weierC4 OMA.S_mo_327547.weierC6
      ring
    · unfold OMA.S_mo_327547.weierC4 OMA.S_mo_327547.weierC6
      constructor
      · rintro ⟨h1, h2⟩
        omega
      · rintro ⟨rfl, rfl⟩
        constructor <;> rfl
    · unfold OMA.S_mo_327547.weierC4 OMA.S_mo_327547.weierDelta
      constructor
      · rintro ⟨h1, h2⟩
        have hA : A = 0 := by omega
        subst hA
        have hB2 : B * B = 0 := by
          have : -432 * (B * B) = 0 := by
            calc
              -432 * (B * B) = -16 * (4 * 0 ^ 3 + 27 * B ^ 2) := by ring
              _ = 0 := h2
          omega
        exact ⟨rfl, mul_self_eq_zero.mp hB2⟩
      · rintro ⟨rfl, rfl⟩
        constructor <;> rfl
  · intro m x
    exact ⟨OMA.S_mo_327547.Helper.gaSeries_eq m x, OMA.S_mo_327547.Helper.gmSeries_eq m x⟩
  · intro p hp
    constructor
    · refine ⟨1, le_refl 1, ?_⟩
      simp only [pow_one, OMA.S_mo_327547.gmPSeriesCoeff]
      have hp0 : p ≠ 0 := by omega
      rw [if_neg hp0, OMA.S_mo_327547.Helper.binom_self p]
      intro hdvd
      have hnat : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hnat
      omega
    · rintro ⟨k, _, hndvd⟩
      apply hndvd
      unfold OMA.S_mo_327547.gaPSeriesCoeff
      split
      · exact dvd_refl (p : Int)
      · exact dvd_zero (p : Int)
