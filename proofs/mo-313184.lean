import OMAStatements.S_mo_313184
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_313184_proof

open OMA.S_mo_313184

private lemma algebraFacts :
    (∀ a b c : Fin 3 → ℚ,
      algMul (algMul a b) c = algMul a (algMul b c) ∧
      algMul a b = algMul b a ∧ algMul algOne a = a) ∧
    (∀ a : Fin 3 → ℚ, a 0 ≠ 0 → ∃ b : Fin 3 → ℚ, algMul a b = algOne) ∧
    (∀ a b : Fin 3 → ℚ, a 0 = 0 → b 0 = 0 → algMul a b = 0) ∧
    isRadSqZeroMod 3 X_A Y_A ∧ isRadSqZeroMod 3 X_I Y_I := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    refine ⟨?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> simp [algMul, algOne] <;> ring)
  · intro a ha
    refine ⟨fun i => match i with
      | 0 => (a 0)⁻¹
      | 1 => -a 1 / (a 0)^2
      | 2 => -a 2 / (a 0)^2, ?_⟩
    funext i
    fin_cases i <;> simp [algMul, algOne] <;> field_simp [ha] <;> ring
  · intro a b ha hb
    funext i
    fin_cases i <;> simp [algMul, ha, hb]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, X_A, Y_A])
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, X_I, Y_I])

private lemma noLeftInverse (F G : Fin 3 → Fin 3 → ℚ)
    (hF : isModHom 3 3 X_A Y_A X_I Y_I F) :
    matMul 3 3 3 G F ≠ (fun i j => if i = j then 1 else 0) := by
  rcases hF with ⟨hFX, hFY⟩
  intro hGF
  have h11 : F 1 1 = 0 := by
    simpa [matMul, Fin.sum_univ_three, X_A, X_I] using congr_fun (congr_fun hFX 1) 0
  have h21 : F 2 1 = 0 := by
    simpa [matMul, Fin.sum_univ_three, X_A, X_I] using congr_fun (congr_fun hFX 2) 0
  have h12 : F 1 2 = 0 := by
    simpa [matMul, Fin.sum_univ_three, Y_A, Y_I] using congr_fun (congr_fun hFY 1) 0
  have h22 : F 2 2 = 0 := by
    simpa [matMul, Fin.sum_univ_three, Y_A, Y_I] using congr_fun (congr_fun hFY 2) 0
  have e11 : G 1 0 * F 0 1 = 1 := by
    simpa [matMul, Fin.sum_univ_three, h11, h21] using congr_fun (congr_fun hGF 1) 1
  have e22 : G 2 0 * F 0 2 = 1 := by
    simpa [matMul, Fin.sum_univ_three, h12, h22] using congr_fun (congr_fun hGF 2) 2
  have e12 : G 1 0 * F 0 2 = 0 := by
    simpa [matMul, Fin.sum_univ_three, h12, h22] using congr_fun (congr_fun hGF 1) 2
  have h : (1 : ℚ) = 0 := by
    calc
      1 = (G 1 0 * F 0 1) * (G 2 0 * F 0 2) := by rw [e11, e22, mul_one]
      _ = (G 1 0 * F 0 2) * (G 2 0 * F 0 1) := by ring
      _ = 0 := by rw [e12, zero_mul]
  exact one_ne_zero h

private lemma projective (n : ℕ) (X Y : Fin n → Fin n → ℚ) :
    Ext1Zero 3 n X_A Y_A X Y := by
  intro CX CY hxx hxy hyx hyy
  refine ⟨fun i j => match j with | 0 => 0 | 1 => CX i 0 | 2 => CY i 0, ?_, ?_⟩
  · funext i j
    fin_cases j
    · simp [matMul, Fin.sum_univ_three, X_A]
    · have h := congr_fun (congr_fun hxx i) 0
      simp [matMul, Fin.sum_univ_three, X_A] at h ⊢
      linarith
    · have h := congr_fun (congr_fun hxy i) 0
      simp [matMul, Fin.sum_univ_three, X_A, Y_A] at h ⊢
      linarith
  · funext i j
    fin_cases j
    · simp [matMul, Fin.sum_univ_three, Y_A]
    · have h := congr_fun (congr_fun hyx i) 0
      simp [matMul, Fin.sum_univ_three, X_A, Y_A] at h ⊢
      linarith
    · have h := congr_fun (congr_fun hyy i) 0
      simp [matMul, Fin.sum_univ_three, Y_A] at h ⊢
      linarith

private lemma injective (m : ℕ) (X Y : Fin m → Fin m → ℚ) :
    Ext1Zero m 3 X Y X_I Y_I := by
  intro CX CY hxx hxy hyx hyy
  refine ⟨fun i j => match i with | 0 => 0 | 1 => -CX 0 j | 2 => -CY 0 j, ?_, ?_⟩
  · funext i j
    fin_cases i
    · simp [matMul, Fin.sum_univ_three, X_I]
    · have h := congr_fun (congr_fun hxx 0) j
      simp [matMul, Fin.sum_univ_three, X_I, neg_mul, Finset.sum_neg_distrib] at h ⊢
      linarith
    · have h := congr_fun (congr_fun hyx 0) j
      simp [matMul, Fin.sum_univ_three, X_I, Y_I, neg_mul, Finset.sum_neg_distrib] at h ⊢
      linarith
  · funext i j
    fin_cases i
    · simp [matMul, Fin.sum_univ_three, Y_I]
    · have h := congr_fun (congr_fun hxy 0) j
      simp [matMul, Fin.sum_univ_three, X_I, Y_I, neg_mul, Finset.sum_neg_distrib] at h ⊢
      linarith
    · have h := congr_fun (congr_fun hyy 0) j
      simp [matMul, Fin.sum_univ_three, Y_I, neg_mul, Finset.sum_neg_distrib] at h ⊢
      linarith

private lemma nonSplit : ¬ Ext1Zero 3 3 X_I Y_I X_A Y_A := by
  intro hExt
  let CX : Fin 3 → Fin 3 → ℚ := fun i j => if i = 1 ∧ j = 1 then 1 else 0
  obtain ⟨S, hX, hY⟩ := hExt CX 0 (by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, X_A, X_I, CX]) (by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, X_A, Y_I, CX]) (by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, Y_A, X_I, CX]) (by
    funext i j
    simp [matMul])
  have e11 := congr_fun (congr_fun hX 1) 1
  have e12 := congr_fun (congr_fun hY 1) 2
  have e21 := congr_fun (congr_fun hY 2) 1
  simp [CX, matMul, Fin.sum_univ_three, X_I, X_A, Y_I, Y_A] at e11 e12 e21
  linarith

private abbrev mm {m n p : ℕ} (A : Fin m → Fin n → ℚ) (B : Fin n → Fin p → ℚ) :
    Fin m → Fin p → ℚ := matMul m n p A B

private lemma mm_assoc {m n p q : ℕ} (A : Fin m → Fin n → ℚ)
    (B : Fin n → Fin p → ℚ) (C : Fin p → Fin q → ℚ) :
    mm (mm A B) C = mm A (mm B C) :=
  Matrix.mul_assoc (A : Matrix (Fin m) (Fin n) ℚ) B C

private lemma mm_add {m n p : ℕ} (A : Fin m → Fin n → ℚ)
    (B C : Fin n → Fin p → ℚ) :
    mm A (B + C) = mm A B + mm A C :=
  Matrix.mul_add (A : Matrix (Fin m) (Fin n) ℚ) B C

private lemma add_mm {m n p : ℕ} (A B : Fin m → Fin n → ℚ)
    (C : Fin n → Fin p → ℚ) :
    mm (A + B) C = mm A C + mm B C :=
  Matrix.add_mul (A : Matrix (Fin m) (Fin n) ℚ) B C

private lemma mm_sub {m n p : ℕ} (A : Fin m → Fin n → ℚ)
    (B C : Fin n → Fin p → ℚ) :
    mm A (B - C) = mm A B - mm A C :=
  Matrix.mul_sub (A : Matrix (Fin m) (Fin n) ℚ) B C

private lemma sub_mm {m n p : ℕ} (A B : Fin m → Fin n → ℚ)
    (C : Fin n → Fin p → ℚ) :
    mm (A - B) C = mm A C - mm B C :=
  Matrix.sub_mul (A : Matrix (Fin m) (Fin n) ℚ) B C

private lemma extOfRetracts
    {m n t : ℕ} {XM YM : Fin m → Fin m → ℚ} {XN YN : Fin n → Fin n → ℚ}
    {XT YT : Fin t → Fin t → ℚ}
    (hM : isDirectSummand m t XM YM XT YT)
    (hN : isDirectSummand n t XN YN XT YT)
    (hT : Ext1Zero t t XT YT XT YT) : Ext1Zero m n XM YM XN YN := by
  rcases hM with ⟨iM, pM, ⟨hiMX, hiMY⟩, ⟨hpMX, hpMY⟩, hM⟩
  rcases hN with ⟨iN, pN, ⟨hiNX, hiNY⟩, ⟨hpNX, hpNY⟩, hN⟩
  intro CX CY hxx hxy hyx hyy
  let lift (C : Fin n → Fin m → ℚ) := mm (mm iN C) pM
  let restrict (D : Fin t → Fin t → ℚ) := mm (mm pN D) iM
  have cocycle (AN : Fin n → Fin n → ℚ) (BM : Fin m → Fin m → ℚ)
      (AT BT : Fin t → Fin t → ℚ) (C D : Fin n → Fin m → ℚ)
      (hA : mm AT iN = mm iN AN) (hB : mm pM BT = mm BM pM)
      (hC : mm AN C + mm D BM = 0) : mm AT (lift C) + mm (lift D) BT = 0 := by
    calc
      mm AT (lift C) + mm (lift D) BT =
          mm (mm (mm AT iN) C) pM + mm (mm iN D) (mm pM BT) := by
            simp only [lift, mm_assoc]
      _ = lift (mm AN C + mm D BM) := by
            rw [hA, hB]
            simp only [lift, mm_add, add_mm, mm_assoc]
      _ = 0 := by
            rw [hC]
            funext i j
            simp [lift, mm, matMul]
  obtain ⟨S, hSX, hSY⟩ := hT (lift CX) (lift CY)
    (cocycle XN XM XT XT CX CX hiNX.symm hpMX hxx)
    (cocycle XN YM XT YT CY CX hiNX.symm hpMY hxy)
    (cocycle YN XM YT XT CX CY hiNY.symm hpMX hyx)
    (cocycle YN YM YT YT CY CY hiNY.symm hpMY hyy)
  have cancel (C : Fin n → Fin m → ℚ) : restrict (lift C) = C := by
    have hN' : mm pN iN = (1 : Matrix (Fin n) (Fin n) ℚ) := hN
    have hM' : mm pM iM = (1 : Matrix (Fin m) (Fin m) ℚ) := hM
    calc
      restrict (lift C) = mm (mm (mm pN iN) C) (mm pM iM) := by
        simp only [restrict, lift, mm_assoc]
      _ = C := by
        rw [hN', hM']
        funext i j
        simp [mm, matMul, Matrix.one_apply]
  have descend (AN : Fin n → Fin n → ℚ) (AM : Fin m → Fin m → ℚ)
      (AT : Fin t → Fin t → ℚ) (C : Fin n → Fin m → ℚ)
      (hi : mm iM AM = mm AT iM) (hp : mm pN AT = mm AN pN)
      (h : lift C = mm S AT - mm AT S) :
      C = mm (restrict S) AM - mm AN (restrict S) := by
    calc
      C = restrict (lift C) := (cancel C).symm
      _ = restrict (mm S AT - mm AT S) := congrArg restrict h
      _ = mm (restrict S) AM - mm AN (restrict S) := by
        unfold restrict
        rw [mm_sub, sub_mm]
        congr 1
        · simp only [mm_assoc, hi]
        · simp only [← mm_assoc, hp]
  exact ⟨restrict S, descend XN XM XT CX hiMX hpNX hSX,
    descend YN YM YT CY hiMY hpNY hSY⟩

end OMA.S_mo_313184_proof

theorem OMA.solution : type_of% @OMA.S_mo_313184.main := by
  open OMA.S_mo_313184_proof in
  refine ⟨algebraFacts, noLeftInverse, fun n X Y _ => projective n X Y,
    fun m X Y _ => injective m X Y, nonSplit, ?_⟩
  intro t XT YT hA hI hT
  exact nonSplit (extOfRetracts hI hA hT)
