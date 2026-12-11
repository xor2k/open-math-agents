import OMAStatements.S_mo_153994
open Polynomial

namespace OMA.Helper

lemma natDegree_compNeg (P : ℝ[X]) : (P.comp (-X)).natDegree = P.natDegree := by
  simp [natDegree_comp]

lemma eraseLead_compNeg (P : ℝ[X]) : (P.comp (-X)).eraseLead = P.eraseLead.comp (-X) := by
  have hsplit : P = P.eraseLead + monomial P.natDegree P.leadingCoeff :=
    (eraseLead_add_monomial_natDegree_leadingCoeff P).symm
  have hQd : P.eraseLead.natDegree < P.natDegree ∨ P.eraseLead = 0 :=
    eraseLead_natDegree_lt_or_eraseLead_eq_zero P
  have hc : (P.eraseLead.comp (-X)).coeff P.natDegree = 0 := by
    rcases hQd with h | h
    · apply coeff_eq_zero_of_natDegree_lt; rw [natDegree_compNeg]; exact h
    · simp [h]
  have key : P.comp (-X) = P.eraseLead.comp (-X) + C ((-1) ^ P.natDegree * P.leadingCoeff) * X ^ P.natDegree := by
    conv_lhs => rw [hsplit]
    rw [add_comp, monomial_comp, neg_pow, C_mul, C_pow, C_neg, C_1]; ring
  ext i
  rw [eraseLead_coeff, natDegree_compNeg]
  split_ifs with hi
  · subst hi; exact hc.symm
  · rw [key, coeff_add, coeff_C_mul_X_pow, if_neg hi, add_zero]

lemma key (n : ℕ) : ∀ P : ℝ[X], P.support.card = n →
    P.signVariations + (P.comp (-X)).signVariations + P.natTrailingDegree ≤ P.natDegree := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn
  by_cases hP : P = 0
  · simp [hP, signVariations_zero]
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hPm : P.comp (-X) ≠ 0 := by
    intro h
    have := comp_neg_X_leadingCoeff_eq P
    rw [h, leadingCoeff_zero] at this
    exact hc (by simpa using this.symm)
  rw [signVariations_eq_eraseLead_add_ite hP, signVariations_eq_eraseLead_add_ite hPm,
    eraseLead_compNeg, comp_neg_X_leadingCoeff_eq, comp_neg_X_leadingCoeff_eq]
  by_cases hQ : P.eraseLead = 0
  · have := natTrailingDegree_le_natDegree P
    simp [hQ, signVariations_zero, hc]
    omega
  have hlt : P.eraseLead.natDegree < P.natDegree := by
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · exact h
    · exact absurd h hQ
  have IH := ih _ (hn ▸ eraseLead_support_card_lt hP) P.eraseLead rfl
  have ht : P.natTrailingDegree ≤ P.eraseLead.natTrailingDegree := by
    apply natTrailingDegree_le_of_ne_zero
    have h1 := natTrailingDegree_le_natDegree P.eraseLead
    rw [← eraseLead_coeff_of_ne (f := P) _ (by omega)]
    exact mt trailingCoeff_eq_zero.mp hQ
  have hc' : P.eraseLead.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  set d := P.natDegree
  set e := P.eraseLead.natDegree
  have hs : SignType.sign P.leadingCoeff ≠ 0 := by simpa using hc
  have hs' : SignType.sign P.eraseLead.leadingCoeff ≠ 0 := by simpa using hc'
  rcases Nat.lt_or_ge (e + 1) d with h2 | h2
  · split_ifs <;> omega
  · have hd : d = e + 1 := by omega
    rw [hd, sign_mul, sign_mul]
    generalize SignType.sign P.leadingCoeff = s at hs ⊢
    generalize SignType.sign P.eraseLead.leadingCoeff = s' at hs' ⊢
    rcases Nat.even_or_odd e with he | he
    · simp only [he.neg_one_pow, (he.add_one).neg_one_pow, sign_one]
      cases s <;> cases s' <;> simp_all <;> omega
    · simp only [he.neg_one_pow, (he.add_one).neg_one_pow, sign_one]
      cases s <;> cases s' <;> simp_all <;> omega

lemma card_split (s : Multiset ℝ) :
    Multiset.card s = s.countP (0 < ·) + s.countP (· < 0) + s.count 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    rcases lt_trichotomy a 0 with h | h | h
    · simp [h, h.not_gt, h.ne']; omega
    · subst h; simp; omega
    · simp [h, h.not_gt, h.ne]; omega

lemma exact (P : ℝ[X]) (hP : P.Splits) : P.roots.countP (0 < ·) = P.signVariations := by
  have h1 := roots_countP_pos_le_signVariations P
  have h2 := roots_countP_pos_le_signVariations (P.comp (-X))
  rw [roots_comp_neg_X, Multiset.countP_map, ← Multiset.countP_eq_card_filter] at h2
  have h3 := key _ P rfl
  have h4 := card_split P.roots
  rw [splits_iff_card_roots.mp hP, count_roots, rootMultiplicity_eq_natTrailingDegree'] at h4
  have h5 : Multiset.countP (fun x => 0 < -x) P.roots = Multiset.countP (· < 0) P.roots :=
    Multiset.countP_congr rfl (fun x _ => by simp)
  rw [h5] at h2
  omega

end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_153994.main := by
  intro n G _ p
  have hherm : (G.adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  have hsp : p.Splits := hherm.splits_charpoly
  have hq : (p.comp (X + C 2)).Splits := hsp.comp_X_add_C 2
  have hroots : (p.comp (X + C 2)).roots = p.roots.map (fun x => x - 2) := by
    simpa using roots_comp_C_mul_X_add_C p 1 2 isUnit_one
  rw [← exact _ hq, hroots, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  have : Multiset.countP (fun x => 2 < x) p.roots = Multiset.countP (fun x => 0 < x - 2) p.roots :=
    Multiset.countP_congr rfl (fun x _ => by simp)
  rw [this]
