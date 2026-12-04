import OMAStatements.S_mo_149734
open OMA.S_mo_149734
open LaurentPolynomial

noncomputable def moInc : Sec 1 →ₗ[L] Sec 2 where
  toFun a := ![a 0, T 1 * a 0]
  map_add' a b := by
    funext j
    fin_cases j <;> simp [mul_add]
  map_smul' c a := by
    funext j
    fin_cases j
    · rfl
    · change T (R := ℚ) 1 * (c * a 0) = c * (T 1 * a 0)
      ring

noncomputable def moProj : Sec 2 →ₗ[L] Sec 1 where
  toFun b := fun _ => T 1 * b 0 - b 1
  map_add' a b := by
    funext j
    change T (R := ℚ) 1 * (a 0 + b 0) - (a 1 + b 1) =
      (T 1 * a 0 - a 1) + (T 1 * b 0 - b 1)
    ring
  map_smul' c a := by
    funext j
    change T (R := ℚ) 1 * (c * a 0) - c * a 1 = c * (T 1 * a 0 - a 1)
    ring

lemma moInc_zero (a : Sec 1) : moInc a 0 = a 0 := rfl
lemma moInc_one (a : Sec 1) : moInc a 1 = T 1 * a 0 := rfl
lemma moProj_apply (b : Sec 2) (j : Fin 1) : moProj b j = T 1 * b 0 - b 1 := rfl

lemma mo_one_eq (j : Fin 1) : j = 0 := Subsingleton.elim _ _

lemma moInj : Function.Injective moInc := by
  intro a b h
  funext j
  rw [mo_one_eq j]
  exact congrFun h 0

lemma moShift (a : L) (n k : ℤ) : (T (R := ℚ) n * a).coeff k = a.coeff (k - n) := by
  change (AddMonoidAlgebra.single n 1 * a).coeff k = _
  have h := AddMonoidAlgebra.coeff_single_mul_add a (1 : ℚ) n (k - n)
  have he : n + (k - n) = k := by omega
  rw [he, one_mul] at h
  exact h

lemma moCoeffSub (a b : L) (k : ℤ) :
    (a - b).coeff k = a.coeff k - b.coeff k := rfl

lemma moSes :
    SES (fun _ : Fin 1 => -2) (fun _ : Fin 2 => -1) (fun _ : Fin 1 => 0)
      moInc moProj := by
  intro t v
  refine ⟨?_, ?_, moInj, ?_, ?_⟩
  · intro a ha j k hk
    fin_cases j
    · change (moInc a 0).coeff k = 0
      rw [moInc_zero]
      apply ha 0 k
      cases v <;> simp at hk ⊢ <;> omega
    · change (moInc a 1).coeff k = 0
      rw [moInc_one, moShift]
      apply ha 0 (k - 1)
      cases v <;> simp at hk ⊢ <;> omega
  · intro b hb j k hk
    rw [moProj_apply, moCoeffSub, moShift]
    have h₀ := hb 0 (k - 1) (by cases v <;> simp at hk ⊢ <;> omega)
    have h₁ := hb 1 k (by cases v <;> simp at hk ⊢ <;> omega)
    rw [h₀, h₁, sub_self]
  · intro b hb
    constructor
    · intro h
      have hh : T (R := ℚ) 1 * b 0 = b 1 := sub_eq_zero.mp (congrFun h 0)
      refine ⟨fun _ => b 0, ?_, ?_⟩
      · intro j k hk
        change (b 0).coeff k = 0
        cases v
        · exact hb 0 k hk
        · have hz := hb 1 (k + 1) (by
            change (-1 : ℤ) + t < k + 1
            change (-2 : ℤ) + t < k at hk
            omega)
          have he : k + 1 - 1 = k := by omega
          simpa only [← hh, moShift, he] using hz
      · funext j
        fin_cases j
        · exact moInc_zero _
        · exact hh
    · rintro ⟨a, ha, rfl⟩
      funext j
      change T (R := ℚ) 1 * a 0 - T 1 * a 0 = 0
      exact sub_self _
  · intro c hc
    cases v
    · refine ⟨![0, -c 0], ?_, ?_⟩
      · intro j k hk
        fin_cases j
        · rfl
        · change -(c 0).coeff k = 0
          rw [hc 0 k hk, neg_zero]
      · funext j
        rw [mo_one_eq j]
        change T (R := ℚ) 1 * 0 - (-c 0) = c 0
        simp
    · refine ⟨![T (-1) * c 0, 0], ?_, ?_⟩
      · intro j k hk
        fin_cases j
        · change (T (R := ℚ) (-1) * c 0).coeff k = 0
          rw [moShift]
          apply hc 0 (k - (-1))
          change (-1 : ℤ) + t < k at hk
          change (0 : ℤ) + t < k - (-1)
          omega
        · rfl
      · funext j
        rw [mo_one_eq j]
        change T (R := ℚ) 1 * (T (-1) * c 0) - 0 = c 0
        rw [sub_zero, ← mul_assoc, ← T_add]
        norm_num

lemma moReg {r : ℕ} (d : Fin r → ℤ) (m : ℤ)
    (h : ∀ j, -1 ≤ d j + (m - 1)) : reg d m := by
  intro a
  let b : Sec r := fun j => ⟨Finsupp.filter (fun k : ℤ => 0 ≤ k) (a j).coeff⟩
  have hb (j : Fin r) (k : ℤ) : (b j).coeff k = if 0 ≤ k then (a j).coeff k else 0 := by
    change (Finsupp.filter (fun k : ℤ => 0 ≤ k) (a j).coeff) k = _
    simp [Finsupp.filter_apply]
  refine ⟨b, a - b, ?_, ?_, ?_⟩
  · intro j k hk
    change k < 0 at hk
    rw [hb, if_neg (by omega)]
  · intro j k hk
    change d j + (m - 1) < k at hk
    have hh := h j
    change ((a j) - (b j)).coeff k = 0
    rw [moCoeffSub, hb, if_pos (by omega), sub_self]
  · abel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro h
  have hf : reg (fun _ : Fin 1 => 0) ((1 : ℤ) - 1) := by
    apply moReg
    intro j
    norm_num
  have he : reg (fun _ : Fin 2 => -1) 1 := by
    apply moReg
    intro j
    norm_num
  have hd := h (fun _ : Fin 1 => -2) (fun _ : Fin 2 => -1) (fun _ : Fin 1 => 0)
    moInc moProj 1 moSes hf he
  obtain ⟨b, c, hb, hc, hh⟩ := hd (fun _ => T (-1))
  have hb' : (b 0).coeff (-1) = 0 := hb 0 (-1) (by norm_num)
  have hc' : (c 0).coeff (-1) = 0 := hc 0 (-1) (by norm_num)
  have hh' := congrArg (fun x : Sec 1 => (x 0).coeff (-1)) hh
  change (T (R := ℚ) (-1)).coeff (-1) = (b 0).coeff (-1) + (c 0).coeff (-1) at hh'
  have hone : (T (R := ℚ) (-1)).coeff (-1) = 1 := by
    change (Finsupp.single (-1 : ℤ) (1 : ℚ)) (-1) = 1
    simp
  rw [hone, hb', hc'] at hh'
  norm_num at hh'
