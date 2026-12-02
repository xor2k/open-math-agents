import OMAStatements.S_arxiv_1809_09461

open scoped Function

namespace OMA.S_arxiv_1809_09461

private def shiftPoly (c : ℤ) (x : ℚ) : ℚ := x ^ 2 + c

private def shiftPolyZ (c : ℤ) (x : ℤ) : ℤ := x ^ 2 + c

private lemma shiftPoly_cast (c : ℤ) (n : ℕ) :
    ((shiftPoly c)^[n]) 0 = (((shiftPolyZ c)^[n]) 0 : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, shiftPoly, shiftPolyZ]
    push_cast
    ring

private lemma iterate_quadratic_even (a d : ℤ) (n : ℕ) :
    ((quadratic (2 * a) d)^[n]) (-((2 * a : ℤ) : ℚ) / 2) =
      ((shiftPoly (d + a - a ^ 2))^[n]) 0 - a := by
  have h0 : -(2 * a : ℤ) / (2 : ℚ) = (0 : ℚ) - a := by
    push_cast
    ring
  rw [h0]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, quadratic, shiftPoly]
    push_cast
    ring

private lemma finite_range_of_c_mem (c : ℤ) (hc : c = 0 ∨ c = -1 ∨ c = -2) :
    (Set.range (fun n : ℕ => ((shiftPoly c)^[n]) 0)).Finite := by
  have hcast : Set.range (fun n : ℕ => ((shiftPoly c)^[n]) 0) =
      (fun x : ℤ => (x : ℚ)) '' Set.range (fun n : ℕ => ((shiftPolyZ c)^[n]) 0) := by
    ext y
    simp [shiftPoly_cast]
  rw [hcast]
  apply Set.Finite.image
  rcases hc with rfl | rfl | rfl
  · refine Set.Finite.subset (Set.finite_singleton 0) ?_
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply', Set.mem_singleton_iff] at ih ⊢
      simp [shiftPolyZ, ih]
  · refine Set.Finite.subset ({0, -1} : Set ℤ).toFinite ?_
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply', Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
      rcases ih with h | h <;> simp [shiftPolyZ, h]
  · refine Set.Finite.subset ({0, -2, 2} : Set ℤ).toFinite ?_
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply', Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
      rcases ih with h | h | h <;> simp [shiftPolyZ, h]

private lemma infinite_range_of_c_pos (c : ℤ) (hc : 1 ≤ c) :
    ¬ (Set.range (fun n : ℕ => ((shiftPoly c)^[n]) 0)).Finite := by
  have hinj : Function.Injective (fun n : ℕ => ((shiftPoly c)^[n]) 0) := by
    intro i j hij
    have hijZ : ((shiftPolyZ c)^[i]) 0 = ((shiftPolyZ c)^[j]) 0 := by
      dsimp only at hij
      rw [shiftPoly_cast, shiftPoly_cast] at hij
      exact Int.cast_injective hij
    have hmono : StrictMono (fun n : ℕ => ((shiftPolyZ c)^[n]) 0) := by
      apply strictMono_nat_of_lt_succ
      intro n
      simp only [Function.iterate_succ_apply', shiftPolyZ]
      have hsq : 0 ≤ (2 * (((shiftPolyZ c)^[n]) 0) - 1) ^ 2 := sq_nonneg _
      nlinarith
    exact hmono.injective hijZ
  exact Set.infinite_range_of_injective hinj

private lemma infinite_range_of_c_le_neg3 (c : ℤ) (hc : c ≤ -3) :
    ¬ (Set.range (fun n : ℕ => ((shiftPoly c)^[n]) 0)).Finite := by
  have hgt : ∀ n : ℕ, -c < ((shiftPolyZ c)^[n + 2]) 0 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_succ_apply', Function.iterate_zero_apply,
        shiftPolyZ]
      nlinarith
    | succ n ih =>
      simp only [Nat.succ_add, Function.iterate_succ_apply', shiftPolyZ] at ih ⊢
      nlinarith
  have hmono : StrictMono (fun n : ℕ => ((shiftPolyZ c)^[n + 2]) 0) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hlt := hgt n
    change ((shiftPolyZ c)^[n + 2]) 0 < ((shiftPolyZ c)^[(n + 2) + 1]) 0
    conv_rhs => rw [Function.iterate_succ_apply', shiftPolyZ]
    nlinarith
  have hinj : Function.Injective (fun n : ℕ => ((shiftPoly c)^[n + 2]) 0) := by
    intro i j hij
    dsimp only at hij
    rw [shiftPoly_cast, shiftPoly_cast] at hij
    exact hmono.injective (Int.cast_injective hij)
  intro hfin
  have hsub : (Set.range (fun n : ℕ => ((shiftPoly c)^[n + 2]) 0)).Finite :=
    hfin.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 2, rfl⟩)
  exact Set.infinite_range_of_injective hinj hsub

private lemma odd_quadratic_rep (b d : ℤ) (hb : Odd b) (n : ℕ) :
    ∃ m : ℤ, Odd m ∧
      ((quadratic b d)^[n]) (-(b : ℚ) / 2) = (m : ℚ) / (2 : ℚ) ^ (2 ^ n) := by
  induction n with
  | zero =>
    refine ⟨-b, hb.neg, ?_⟩
    simp only [Function.iterate_zero_apply]
    push_cast
    ring
  | succ n ih =>
    rcases ih with ⟨m, hm, hxn⟩
    refine ⟨m ^ 2 + b * m * (2 : ℤ) ^ (2 ^ n) + d * (2 : ℤ) ^ (2 ^ (n + 1)), ?_, ?_⟩
    · have h2n : Even ((2 : ℤ) ^ (2 ^ n)) :=
        even_iff_two_dvd.mpr (dvd_pow_self 2 (pow_ne_zero _ (by norm_num)))
      have h2n1 : Even ((2 : ℤ) ^ (2 ^ (n + 1))) :=
        even_iff_two_dvd.mpr (dvd_pow_self 2 (pow_ne_zero _ (by norm_num)))
      have h1 : Even (b * m * (2 : ℤ) ^ (2 ^ n)) := h2n.mul_left _
      have h2 : Even (d * (2 : ℤ) ^ (2 ^ (n + 1))) := h2n1.mul_left _
      exact ((hm.pow).add_even h1).add_even h2
    · rw [Function.iterate_succ_apply', hxn, quadratic]
      have hpow : (2 : ℚ) ^ (2 ^ (n + 1)) = ((2 : ℚ) ^ (2 ^ n)) ^ 2 := by
        rw [Nat.pow_succ, pow_mul]
      have hne : (2 : ℚ) ^ (2 ^ n) ≠ 0 := by positivity
      have hne1 : (2 : ℚ) ^ (2 ^ (n + 1)) ≠ 0 := by positivity
      push_cast
      field_simp
      rw [hpow]
      ring

private lemma infinite_range_of_odd (b d : ℤ) (hb : Odd b) :
    ¬ (Set.range (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2))).Finite := by
  have hlt_ne : ∀ {i j : ℕ}, i < j →
      ((quadratic b d)^[i]) (-(b : ℚ) / 2) ≠ ((quadratic b d)^[j]) (-(b : ℚ) / 2) := by
    intro i j hlt hij
    rcases odd_quadratic_rep b d hb i with ⟨mi, hmi, hxi⟩
    rcases odd_quadratic_rep b d hb j with ⟨mj, hmj, hxj⟩
    rw [hxi, hxj] at hij
    have hpow_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hlt
    have hpow_le : 2 ^ i ≤ 2 ^ j := hpow_lt.le
    have hdiv : (2 : ℚ) ^ (2 ^ j) = (2 : ℚ) ^ (2 ^ i) * (2 : ℚ) ^ (2 ^ j - 2 ^ i) := by
      rw [← pow_add, Nat.add_sub_cancel' hpow_le]
    have heqQ : (mi : ℚ) * (2 : ℚ) ^ (2 ^ j - 2 ^ i) = (mj : ℚ) := by
      have h1 : (2 : ℚ) ^ (2 ^ i) ≠ 0 := by positivity
      have h2 : (2 : ℚ) ^ (2 ^ j) ≠ 0 := by positivity
      field_simp at hij
      rw [hdiv] at hij
      exact mul_right_cancel₀ h1 (by linarith)
    have heqZ : mi * (2 : ℤ) ^ (2 ^ j - 2 ^ i) = mj := by
      exact_mod_cast heqQ
    have heven : Even mj := by
      rw [← heqZ]
      refine Even.mul_left ?_ mi
      refine even_iff_two_dvd.mpr (dvd_pow_self 2 ?_)
      omega
    exact (Int.not_even_iff_odd.mpr hmj) heven
  have hinj : Function.Injective (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2)) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact absurd hij (hlt_ne hlt)
    · rfl
    · exact absurd hij.symm (hlt_ne hlt)
  exact Set.infinite_range_of_injective hinj

end OMA.S_arxiv_1809_09461

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_09461.main := by
  intro b d
  constructor
  · intro hfin
    rcases Int.even_or_odd b with ⟨a, rfl⟩ | hb
    · have h2a : a + a = 2 * a := by ring
      rw [h2a] at hfin ⊢
      set c : ℤ := d + a - a ^ 2
      have hfin_shift : (Set.range (fun n : ℕ =>
          ((OMA.S_arxiv_1809_09461.shiftPoly c)^[n]) 0)).Finite := by
        have himg : Set.range (fun n : ℕ => ((OMA.S_arxiv_1809_09461.shiftPoly c)^[n]) 0) =
            (fun y : ℚ => y + a) '' Set.range (fun n : ℕ =>
              ((OMA.S_arxiv_1809_09461.quadratic (2 * a) d)^[n]) (-((2 * a : ℤ) : ℚ) / 2)) := by
          ext y
          simp only [Set.mem_range, Set.mem_image]
          constructor
          · rintro ⟨n, rfl⟩
            refine ⟨_, ⟨n, rfl⟩, ?_⟩
            rw [OMA.S_arxiv_1809_09461.iterate_quadratic_even]
            ring
          · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
            refine ⟨n, ?_⟩
            rw [OMA.S_arxiv_1809_09461.iterate_quadratic_even]
            ring
        rw [himg]
        exact hfin.image _
      have hc : c = 0 ∨ c = -1 ∨ c = -2 := by
        by_contra hnot
        have hcases : 1 ≤ c ∨ c ≤ -3 := by omega
        rcases hcases with hpos | hneg
        · exact OMA.S_arxiv_1809_09461.infinite_range_of_c_pos c hpos hfin_shift
        · exact OMA.S_arxiv_1809_09461.infinite_range_of_c_le_neg3 c hneg hfin_shift
      refine ⟨a, c, hc, ?_⟩
      intro x
      simp only [OMA.S_arxiv_1809_09461.quadratic, c]
      push_cast
      ring
    · exfalso
      exact OMA.S_arxiv_1809_09461.infinite_range_of_odd b d hb hfin
  · rintro ⟨a, c, hc, hconj⟩
    have hb_eq : b = 2 * a := by
      have h0 := hconj 0
      have h1 := hconj 1
      simp only [OMA.S_arxiv_1809_09461.quadratic] at h0 h1
      have hq : (b : ℚ) = 2 * (a : ℚ) := by linarith
      exact_mod_cast hq
    have hc_eq : c = d + a - a ^ 2 := by
      have h0 := hconj 0
      simp only [OMA.S_arxiv_1809_09461.quadratic, hb_eq] at h0
      push_cast at h0
      have hq : (c : ℚ) = (d : ℚ) + (a : ℚ) - (a : ℚ) ^ 2 := by linarith
      exact_mod_cast hq
    subst hb_eq
    have hfin_shift := OMA.S_arxiv_1809_09461.finite_range_of_c_mem c hc
    have himg : Set.range (fun n : ℕ =>
        ((OMA.S_arxiv_1809_09461.quadratic (2 * a) d)^[n]) (-((2 * a : ℤ) : ℚ) / 2)) =
        (fun y : ℚ => y - a) '' Set.range (fun n : ℕ =>
          ((OMA.S_arxiv_1809_09461.shiftPoly c)^[n]) 0) := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨_, ⟨n, rfl⟩, ?_⟩
        rw [OMA.S_arxiv_1809_09461.iterate_quadratic_even, hc_eq]
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        refine ⟨n, ?_⟩
        rw [OMA.S_arxiv_1809_09461.iterate_quadratic_even, hc_eq]
    rw [himg]
    exact hfin_shift.image _
