import OMAStatements.S_mo_396643
import Mathlib.Tactic

open OMA.S_mo_396643

namespace OMA.S_mo_396643

private lemma cofactor_mul_gcd {n g : ℕ} (h : g ∣ n) :
    ((n / g : ℕ) : ℝ) * (g : ℝ) = (n : ℝ) := by
  exact_mod_cast Nat.div_mul_cancel h

-- adapted from `div_gcd_mul_right` in Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H1.lean
private lemma gcd_cofactors_mul_right (a b c : ℕ) (hc : 0 < c) :
    (a * c) / (a * c).gcd (b * c) = a / a.gcd b ∧
      (b * c) / (a * c).gcd (b * c) = b / a.gcd b := by
  rw [Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hc, Nat.mul_div_mul_right _ _ hc]
  exact ⟨rfl, rfl⟩

private lemma k1_cofactors {a b : ℕ} (ha : 0 < a) :
    k1 a b = 2 / (((a / a.gcd b : ℕ) : ℝ) + (b / a.gcd b : ℕ)) := by
  have hg : (a.gcd b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne'
  unfold k1
  conv_lhs =>
    rw [← cofactor_mul_gcd (Nat.gcd_dvd_left a b),
      ← cofactor_mul_gcd (Nat.gcd_dvd_right a b), ← add_mul]
  rw [mul_div_mul_right _ _ hg]

private lemma k2_cofactors {a b : ℕ} (ha : 0 < a) :
    k2 a b = 1 / (((a / a.gcd b : ℕ) : ℝ) * (b / a.gcd b : ℕ)) := by
  have hg : (a.gcd b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne'
  unfold k2
  conv_lhs =>
    rw [← cofactor_mul_gcd (Nat.gcd_dvd_left a b),
      ← cofactor_mul_gcd (Nat.gcd_dvd_right a b)]
  rw [mul_mul_mul_comm, ← pow_two]
  simpa only [one_mul] using mul_div_mul_right (1 : ℝ)
    (((a / a.gcd b : ℕ) : ℝ) * (b / a.gcd b : ℕ)) (pow_ne_zero 2 hg)

-- Distinct inputs have distinct positive cofactors, so their sum exceeds two
-- and their product is at least their sum minus one.
private lemma gcd_cofactor_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 < (((a / a.gcd b : ℕ) : ℝ) + (b / a.gcd b : ℕ)) ∧
      1 < (((a / a.gcd b : ℕ) : ℝ) * (b / a.gcd b : ℕ)) := by
  let u := a / a.gcd b
  let v := b / a.gcd b
  change 2 < (u : ℝ) + v ∧ 1 < (u : ℝ) * v
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have huv : u ≠ v := by
    intro h
    apply hab
    simpa only [u, v, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] using
      congrArg (fun x => x * a.gcd b) h
  have hsum : 2 < u + v := by omega
  have hsum' : (2 : ℝ) < (u : ℝ) + v := by exact_mod_cast hsum
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  refine ⟨hsum', ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv')]

private lemma similarity_of_strict {k : ℕ → ℕ → ℝ}
    (hnonneg : ∀ a b, 0 < a → 0 < b → 0 ≤ k a b)
    (hsymm : ∀ a b, 0 < a → 0 < b → k a b = k b a)
    (hdiag : ∀ a, 0 < a → k a a = 1)
    (hlt : ∀ a b, 0 < a → 0 < b → a ≠ b → k a b < 1)
    (hscale : ∀ a b c, 0 < a → 0 < b → 0 < c → k (a * c) (b * c) = k a b) :
    ScaleSimilarity k := by
  refine ⟨hnonneg, hsymm, ?_, ?_, hdiag, hscale⟩
  · intro a b ha hb
    rcases eq_or_ne a b with rfl | hab
    · exact le_rfl
    · rw [hdiag a ha]
      exact (hlt a b ha hb hab).le
  · intro a b ha hb
    constructor
    · intro heq
      by_contra hab
      rw [hdiag a ha] at heq
      exact (hlt a b ha hb hab).ne heq
    · rintro rfl
      rfl

end OMA.S_mo_396643

theorem OMA.solution : type_of% @OMA.S_mo_396643.main := by
  constructor
  · apply similarity_of_strict
    · intro a b _ _
      unfold k1
      positivity
    · intro a b _ _
      unfold k1
      rw [Nat.gcd_comm a b, add_comm (a : ℝ)]
    · intro a ha
      rw [k1_cofactors ha, Nat.gcd_self, Nat.div_self ha]
      norm_num
    · intro a b ha hb hab
      have hsum := (gcd_cofactor_bounds ha hb hab).1
      rw [k1_cofactors ha, div_lt_one₀ (lt_trans (by norm_num) hsum)]
      exact hsum
    · intro a b c ha _ hc
      obtain ⟨hu, hv⟩ := gcd_cofactors_mul_right a b c hc
      rw [k1_cofactors (Nat.mul_pos ha hc), k1_cofactors ha, hu, hv]
  · apply similarity_of_strict
    · intro a b _ _
      unfold k2
      positivity
    · intro a b _ _
      unfold k2
      rw [Nat.gcd_comm a b, mul_comm (a : ℝ)]
    · intro a ha
      rw [k2_cofactors ha, Nat.gcd_self, Nat.div_self ha]
      norm_num
    · intro a b ha hb hab
      have hprod := (gcd_cofactor_bounds ha hb hab).2
      rw [k2_cofactors ha, div_lt_one₀ (lt_trans zero_lt_one hprod)]
      exact hprod
    · intro a b c ha _ hc
      obtain ⟨hu, hv⟩ := gcd_cofactors_mul_right a b c hc
      rw [k2_cofactors (Nat.mul_pos ha hc), k2_cofactors ha, hu, hv]
