import OMAStatements.S_mo_283088
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

namespace OMA.Mo283088Helper

open OMA.S_mo_283088 Polynomial

private lemma numComponents_pos (F : KodairaFiber) : 1 ≤ numComponents F := by
  cases F <;> simp [numComponents] <;> omega

private lemma invariantRank_le_one (F : KodairaFiber) : invariantRank F ≤ 1 := by
  cases F <;> simp [invariantRank]

private lemma euler_sub_comp_add_inv (F : KodairaFiber) :
    (eulerNum F : ℤ) - (numComponents F : ℤ) + (invariantRank F : ℤ) = 1 := by
  cases F <;> simp [eulerNum, numComponents, invariantRank] <;> omega

private lemma chiY_fiber_eq (F : KodairaFiber) :
    chiY_fiber F =
      C ((1 - invariantRank F : ℕ) : ℤ) +
        C ((eulerNum F : ℤ) - ((1 - invariantRank F : ℕ) : ℤ)) * X := by
  cases F with
  | I m =>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum] <;> ring
  | IStar m =>
    have hsub : m + 5 - 1 = m + 4 := by omega
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents, hsub] <;> ring
  | II | III | IV | IVStar | IIIStar | IIStar =>
    norm_num [chiY_fiber, chiY_P1, chiY_pt, invariantRank, eulerNum, numComponents] <;> ring

private lemma invSum_add_additiveCount (fibers : List KodairaFiber) :
    fibers.foldr (fun F acc => invariantRank F + acc) 0 + additiveCount fibers =
      fibers.length := by
  induction fibers with
  | nil => simp [additiveCount]
  | cons F fs ih =>
    have hle := invariantRank_le_one F
    simp only [List.foldr_cons, additiveCount, List.length_cons] at ih ⊢
    omega

private lemma extraVert_eq (fibers : List KodairaFiber) :
    ((fibers.foldr (fun F acc => (numComponents F - 1) + acc) 0 : ℕ) : ℤ) =
      (totalFiberEuler fibers : ℤ) +
        ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ) -
        2 * (fibers.length : ℤ) := by
  induction fibers with
  | nil => simp [totalFiberEuler]
  | cons F fs ih =>
    have hpos := numComponents_pos F
    have heul := euler_sub_comp_add_inv F
    simp only [List.foldr_cons, totalFiberEuler, List.length_cons] at ih ⊢
    push_cast [hpos]
    linarith

private lemma naiveSum_eq (fibers : List KodairaFiber) :
    fibers.foldr (fun F acc => chiY_fiber F + acc) 0 =
      C (additiveCount fibers : ℤ) +
        C ((totalFiberEuler fibers : ℤ) - (additiveCount fibers : ℤ)) * X := by
  induction fibers with
  | nil => simp [additiveCount, totalFiberEuler]
  | cons F fs ih =>
    simp only [List.foldr_cons, additiveCount, totalFiberEuler] at ih ⊢
    rw [chiY_fiber_eq F, ih]
    push_cast
    simp only [map_add, map_sub]
    ring

private lemma chiY_leray_eq (n : ℕ) (fibers : List KodairaFiber)
    (h : totalFiberEuler fibers = 12 * n) :
    chiY_leray n fibers = C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
  have hh : (totalFiberEuler fibers : ℤ) = 12 * (n : ℤ) := by exact_mod_cast h
  simp only [chiY_leray, chiY_IC_VHS, chiY_P1, chiO_P1]
  rw [extraVert_eq, hh]
  simp only [map_add, map_sub, map_neg, map_mul, map_one, map_ofNat]
  ring

private lemma chiYc_smoothLocus_eq (n : ℕ) (fibers : List KodairaFiber) :
    chiYc_smoothLocus n fibers =
      (1 - X) * (C (n : ℤ) * (1 - X) - C (additiveCount fibers : ℤ)) := by
  have hinv := invSum_add_additiveCount fibers
  have hinvZ : ((fibers.foldr (fun F acc => invariantRank F + acc) 0 : ℕ) : ℤ) =
      (fibers.length : ℤ) - (additiveCount fibers : ℤ) := by omega
  simp only [chiYc_smoothLocus, chiYc_puncturedP1, chiYc_VHS, chiY_IC_VHS,
    chiY_P1, chiY_pt, chiO_P1]
  rw [hinvZ]
  simp only [map_add, map_sub, map_neg, map_mul, map_one, map_ofNat]
  ring

private lemma chiY_naive_eq (n : ℕ) (fibers : List KodairaFiber)
    (h : totalFiberEuler fibers = 12 * n) :
    chiY_naive fibers =
      C (additiveCount fibers : ℤ) +
        C (12 * (n : ℤ) - (additiveCount fibers : ℤ)) * X := by
  have hh : (totalFiberEuler fibers : ℤ) = 12 * (n : ℤ) := by exact_mod_cast h
  simp only [chiY_naive, chiY_ellipticCurve, mul_zero, zero_add]
  rw [naiveSum_eq, hh]

private lemma coeff_two_naive (n : ℕ) (fibers : List KodairaFiber)
    (h : totalFiberEuler fibers = 12 * n) :
    (chiY_naive fibers).coeff 2 = 0 := by
  rw [chiY_naive_eq n fibers h]
  simp only [coeff_add, coeff_C, coeff_C_mul_X]
  norm_num

private lemma coeff_two_quad (a b c : ℤ) :
    (C a + C b * X + C c * X ^ 2).coeff 2 = c := by
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

end OMA.Mo283088Helper

open OMA.S_mo_283088 OMA.Mo283088Helper Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_283088.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F
    refine ⟨?_, ?_, euler_sub_comp_add_inv F, ?_⟩
    · cases F <;> simp [monodromyMatrix, matDet]
    · cases F with
      | I m =>
        rintro ⟨x, y⟩
        change (1 * x + ((m : ℤ) + 1) * y, 0 * x + 1 * y) = (x, y) ↔ y = 0
        simp only [Prod.mk.injEq, one_mul, zero_mul, zero_add, and_true]
        constructor
        · intro h
          have hy : ((m : ℤ) + 1) * y = 0 := by omega
          exact (mul_eq_zero.mp hy).resolve_left (by omega)
        · intro h
          simp [h]
      | IStar m =>
        rintro ⟨x, y⟩
        change (-1 * x + (-(m : ℤ)) * y, 0 * x + -1 * y) = (x, y) ↔ (x, y) = (0, 0)
        simp only [Prod.mk.injEq, neg_one_mul, zero_mul, zero_add]
        constructor
        · rintro ⟨hx, hy⟩
          have hy' : y = 0 := by omega
          subst y
          simp only [mul_zero, add_zero] at hx
          exact ⟨by omega, rfl⟩
        · rintro ⟨rfl, rfl⟩
          simp
      | II | III | IV | IVStar | IIIStar | IIStar =>
        rintro ⟨x, y⟩
        simp only [monodromyMatrix, matMulVec, Prod.mk.injEq, one_mul, zero_mul,
          zero_add, add_zero, neg_one_mul]
        omega
    · rw [chiY_fiber_eq F]
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_one]
      ring
  · intro n fibers h
    have hleray := chiY_leray_eq n fibers h
    refine ⟨hleray, ?_, ?_, ?_, ?_⟩
    · rw [hleray]
      simp
    · rw [hleray]
      simp <;> ring
    · rw [hleray]
      simp <;> ring
    · intro k hk
      rw [hleray]
      interval_cases k <;>
        simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] <;> norm_num
  · intro n fibers h
    have hsm := chiYc_smoothLocus_eq n fibers
    have hleray := chiY_leray_eq n fibers h
    have hnaive := chiY_naive_eq n fibers h
    refine ⟨hsm, ?_, ?_, ?_⟩
    · rw [hsm]
      simp
    · rw [hleray, hsm, hnaive]
      simp only [map_sub, map_mul, map_ofNat]
      ring
    · intro hn heq
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff 2) heq
      change (chiY_naive fibers).coeff 2 = (chiY_leray n fibers).coeff 2 at hc
      rw [coeff_two_naive n fibers h, hleray, coeff_two_quad] at hc
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · have h := chiY_naive_eq 2 (List.replicate 24 (KodairaFiber.I 0)) (by decide)
      have hadd : additiveCount (List.replicate 24 (KodairaFiber.I 0)) = 0 := by decide
      rw [h, hadd]
      norm_num
    · have h := chiYc_smoothLocus_eq 2 (List.replicate 24 (KodairaFiber.I 0))
      have hadd : additiveCount (List.replicate 24 (KodairaFiber.I 0)) = 0 := by decide
      rw [h, hadd]
      simp <;> ring
    · exact chiY_leray_eq 2 (List.replicate 24 (KodairaFiber.I 0)) (by decide)
    · decide
    · rw [chiY_leray_eq 1 (List.replicate 12 (KodairaFiber.I 0)) (by decide)]
      norm_num [chiY_blowup, chiY_P2, chiY_P1, chiY_pt] <;> ring
    · rw [chiY_leray_eq 2 (List.replicate 24 (KodairaFiber.I 0)) (by decide),
        chiY_leray_eq 1 (List.replicate 12 (KodairaFiber.I 0)) (by decide)]
      norm_num <;> ring
  · intro n k fibers h hn
    have hleray := chiY_leray_eq n fibers h
    have hblow : chiY_blowup (chiY_leray n fibers) k =
        C (n : ℤ) + C (10 * (n : ℤ) + (k : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
      rw [hleray]
      simp only [chiY_blowup, chiY_P1, chiY_pt, map_add]
      ring
    refine ⟨hblow, ?_⟩
    intro heq
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 2) heq
    change (chiY_naive fibers).coeff 2 = (chiY_blowup (chiY_leray n fibers) k).coeff 2 at hc
    rw [coeff_two_naive n fibers h, hblow, coeff_two_quad] at hc
    omega
