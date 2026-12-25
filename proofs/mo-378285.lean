import OMAStatements.S_mo_378285

open OMA.S_mo_378285

namespace OMA.P378285

lemma uc {z : ℂ} (h : ‖z‖ = 1) : z * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

lemma no_two {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hbc : b ≠ c)
    (h : a + a + b + c = 0) : False := by
  have hA := uc ha
  have hB := uc hb
  have hC := uc hc
  have hcj : (starRingEnd ℂ) a + (starRingEnd ℂ) a + (starRingEnd ℂ) b + (starRingEnd ℂ) c = 0 := by
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have key : (b - c) * (starRingEnd ℂ) (b - c) = 0 := by
    rw [map_sub]
    linear_combination 2 * hB + 2 * hC - ((starRingEnd ℂ) b + (starRingEnd ℂ) c) * h
      + 2 * a * hcj - 4 * hA
  rcases mul_eq_zero.1 key with h1 | h1
  · exact hbc (sub_eq_zero.1 h1)
  · rw [map_eq_zero] at h1
    exact hbc (sub_eq_zero.1 h1)

lemma four {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : a + b + c + d = 0) :
    (b = -a ∧ d = -c) ∨ (c = -a ∧ d = -b) ∨ (c = -b ∧ d = -a) := by
  by_cases hs : a + b = 0
  · left
    exact ⟨by linear_combination hs, by linear_combination h - hs⟩
  · right
    have hA := uc ha
    have hB := uc hb
    have hC := uc hc
    have hD := uc hd
    have hcj : (starRingEnd ℂ) a + (starRingEnd ℂ) b + (starRingEnd ℂ) c
        + (starRingEnd ℂ) d = 0 := by
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    have k1 : ((starRingEnd ℂ) a + (starRingEnd ℂ) b) * (c * d - a * b) = 0 := by
      linear_combination c * d * hcj - d * hC - c * hD - b * hA - a * hB - h
    have hs' : (starRingEnd ℂ) a + (starRingEnd ℂ) b ≠ 0 := by
      rw [← map_add]
      exact (map_ne_zero _).2 hs
    have hp : c * d = a * b := by
      have := (mul_eq_zero.1 k1).resolve_left hs'
      linear_combination this
    have k2 : (c + a) * (c + b) = 0 := by linear_combination c * h - hp
    rcases mul_eq_zero.1 k2 with h1 | h1
    · left
      exact ⟨by linear_combination h1, by linear_combination h - h1⟩
    · right
      exact ⟨by linear_combination h1, by linear_combination h - h1⟩

lemma parity (n : ℕ) (θ : Fin n → ℕ) : PhaseCompatible θ ↔ Even (∑ j, θ j) :=
  (Finset.even_sum_iff_even_card_odd θ).symm

lemma classify (n : ℕ) (e : Fin n → ℂ) (θ : Fin n → ℕ) (hadm : IsAdmissible e θ)
    (hbal : IsBalanced e θ) (hpar : PhaseCompatible θ) (htot : ∑ j, θ j ≤ 4) :
    IsLocallyImmersed e θ := by
  obtain ⟨hinj, hu, hθ⟩ := hadm
  rw [parity] at hpar
  unfold IsBalanced at hbal
  have hn : ∑ _j : Fin n, (1 : ℕ) ≤ ∑ j, θ j := Finset.sum_le_sum (fun j _ => hθ j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hn
  obtain ⟨r, hr⟩ := hpar
  have hn4 : n ≤ 4 := by omega
  interval_cases n
  · intro j; exact j.elim0
  · exfalso
    simp only [Fin.sum_univ_one] at hbal
    have h0 := hθ 0
    have : e 0 = 0 := by
      rcases mul_eq_zero.1 hbal with h1 | h1
      · exact absurd (by exact_mod_cast h1) (Nat.pos_iff_ne_zero.1 h0)
      · exact h1
    have := hu 0
    simp_all
  · simp only [Fin.sum_univ_two] at hbal
    have hnorm : ‖(θ 0 : ℂ) * e 0‖ = ‖(θ 1 : ℂ) * e 1‖ := by
      rw [show (θ 0 : ℂ) * e 0 = -((θ 1 : ℂ) * e 1) by linear_combination hbal, norm_neg]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, hu 0, hu 1] at hnorm
    have heq : θ 0 = θ 1 := by exact_mod_cast (by simpa using hnorm)
    have hne : (θ 0 : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 (hθ 0))
    have he : e 1 = -e 0 := by
      have : (θ 0 : ℂ) * (e 0 + e 1) = 0 := by rw [heq] at hbal ⊢; linear_combination hbal
      have := (mul_eq_zero.1 this).resolve_left hne
      linear_combination this
    intro j
    fin_cases j
    · exact ⟨1, he, heq.symm⟩
    · exact ⟨0, by simp [he], heq⟩
  · exfalso
    simp only [Fin.sum_univ_three] at hbal hr htot
    have h0 := hθ 0
    have h1 := hθ 1
    have h2 := hθ 2
    have n01 : e 0 ≠ e 1 := fun h => absurd (hinj h) (by decide)
    have n02 : e 0 ≠ e 2 := fun h => absurd (hinj h) (by decide)
    have n12 : e 1 ≠ e 2 := fun h => absurd (hinj h) (by decide)
    rcases (show (θ 0 = 2 ∧ θ 1 = 1 ∧ θ 2 = 1) ∨ (θ 0 = 1 ∧ θ 1 = 2 ∧ θ 2 = 1) ∨
        (θ 0 = 1 ∧ θ 1 = 1 ∧ θ 2 = 2) by omega) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [a, b, c] at hbal; push_cast at hbal
      exact no_two (hu 0) (hu 1) (hu 2) n12 (by linear_combination hbal)
    · rw [a, b, c] at hbal; push_cast at hbal
      exact no_two (hu 1) (hu 0) (hu 2) n02 (by linear_combination hbal)
    · rw [a, b, c] at hbal; push_cast at hbal
      exact no_two (hu 2) (hu 0) (hu 1) n01 (by linear_combination hbal)
  · simp only [Fin.sum_univ_four] at hbal htot
    have h0 := hθ 0
    have h1 := hθ 1
    have h2 := hθ 2
    have h3 := hθ 3
    have a0 : θ 0 = 1 := by omega
    have a1 : θ 1 = 1 := by omega
    have a2 : θ 2 = 1 := by omega
    have a3 : θ 3 = 1 := by omega
    rw [a0, a1, a2, a3] at hbal
    push_cast at hbal
    have hsum : e 0 + e 1 + e 2 + e 3 = 0 := by linear_combination hbal
    have hθall : ∀ j k : Fin 4, θ k = θ j := by
      intro j k; fin_cases j <;> fin_cases k <;> simp [a0, a1, a2, a3]
    rcases four (hu 0) (hu 1) (hu 2) (hu 3) hsum with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · intro j
      fin_cases j
      · exact ⟨1, p, hθall _ _⟩
      · exact ⟨0, by simp [p], hθall _ _⟩
      · exact ⟨3, q, hθall _ _⟩
      · exact ⟨2, by simp [q], hθall _ _⟩
    · intro j
      fin_cases j
      · exact ⟨2, p, hθall _ _⟩
      · exact ⟨3, q, hθall _ _⟩
      · exact ⟨0, by simp [p], hθall _ _⟩
      · exact ⟨1, by simp [q], hθall _ _⟩
    · intro j
      fin_cases j
      · exact ⟨3, q, hθall _ _⟩
      · exact ⟨2, p, hθall _ _⟩
      · exact ⟨1, by simp [p], hθall _ _⟩
      · exact ⟨0, by simp [q], hθall _ _⟩

lemma s3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

lemma norm_mk (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [h]

/-- The three cube roots of unity. -/
noncomputable def tri : Fin 3 → ℂ :=
  ![⟨1, 0⟩, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩]

/-- Cube roots of unity together with their rotations by a right angle. -/
noncomputable def hex : Fin 6 → ℂ :=
  ![⟨1, 0⟩, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩,
    ⟨0, 1⟩, ⟨-(Real.sqrt 3 / 2), -1 / 2⟩, ⟨Real.sqrt 3 / 2, -1 / 2⟩]

lemma tri_inj : Function.Injective tri := by
  intro i j h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> simp [tri] at h1 h2 ⊢ <;> nlinarith [s3pos, s3sq]

lemma hex_inj : Function.Injective hex := by
  intro i j h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> simp [hex] at h1 h2 ⊢ <;> nlinarith [s3pos, s3sq]

lemma tri_norm (j : Fin 3) : ‖tri j‖ = 1 := by
  fin_cases j <;> simp only [tri] <;> apply norm_mk <;> nlinarith [s3sq]

lemma hex_norm (j : Fin 6) : ‖hex j‖ = 1 := by
  fin_cases j <;> simp only [hex] <;> apply norm_mk <;> nlinarith [s3sq]

lemma tri_sum : tri 0 + tri 1 + tri 2 = 0 := by
  apply Complex.ext <;> simp [tri] <;> ring

lemma hex_sum : hex 0 + hex 1 + hex 2 + hex 3 + hex 4 + hex 5 = 0 := by
  apply Complex.ext <;> simp [hex] <;> ring

lemma tri_not (θ : Fin 3 → ℕ) : ¬ IsLocallyImmersed tri θ := by
  intro h
  obtain ⟨k, hk, -⟩ := h 0
  have := congrArg Complex.re hk
  fin_cases k <;> simp [tri] at this <;> norm_num at this

lemma hex_not (θ : Fin 6 → ℕ) : ¬ IsLocallyImmersed hex θ := by
  intro h
  obtain ⟨k, hk, -⟩ := h 0
  have h1 := congrArg Complex.re hk
  have h2 := congrArg Complex.im hk
  fin_cases k <;> simp [hex] at h1 h2 <;> nlinarith [s3pos, s3sq]

end OMA.P378285

open OMA.P378285 in
theorem OMA.solution : type_of% @OMA.S_mo_378285.main := by
  refine ⟨parity, classify, ?_, ?_, ?_⟩
  · refine ⟨tri, ⟨tri_inj, tri_norm, fun _ => by norm_num⟩, ?_, ?_, tri_not _⟩
    · unfold IsBalanced
      simp only [Fin.sum_univ_three, Nat.cast_one, one_mul]
      exact tri_sum
    · rw [parity]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; decide
  · refine ⟨tri, ⟨tri_inj, tri_norm, fun _ => by norm_num⟩, ?_, ?_, by simp, tri_not _⟩
    · unfold IsBalanced
      simp only [Fin.sum_univ_three]
      push_cast
      linear_combination 2 * tri_sum
    · rw [parity]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; decide
  · refine ⟨hex, ⟨hex_inj, hex_norm, fun _ => by norm_num⟩, ?_, ?_, hex_not _⟩
    · unfold IsBalanced
      simp only [Fin.sum_univ_six, Nat.cast_one, one_mul]
      exact hex_sum
    · rw [parity]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; decide
