import OMAStatements.S_mo_139026
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace OMA.S_mo_139026.Helpers

open scoped BigOperators

private theorem sumQ (n : ℕ) (f : Fin n → ℚ) :
    finSumQ n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, Fin.sum_univ_castSucc, ih]

private theorem sumC (n : ℕ) (f : Fin n → ℚ × ℚ) :
    finSumC n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumC]
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

private theorem sumC_fst (n : ℕ) (f : Fin n → ℚ × ℚ) :
    (finSumC n f).1 = finSumQ n (fun i => (f i).1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumC, finSumQ, cAdd, ih]

private theorem sumC_snd (n : ℕ) (f : Fin n → ℚ × ℚ) :
    (finSumC n f).2 = finSumQ n (fun i => (f i).2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumC, finSumQ, cAdd, ih]

private theorem sumC_add (n : ℕ) (f g : Fin n → ℚ × ℚ) :
    finSumC n (fun i => cAdd (f i) (g i)) = cAdd (finSumC n f) (finSumC n g) := by
  rw [sumC, sumC, sumC]
  exact Finset.sum_add_distrib

private theorem sumC_sub (n : ℕ) (f g : Fin n → ℚ × ℚ) :
    finSumC n (fun i => cSub (f i) (g i)) = cSub (finSumC n f) (finSumC n g) := by
  rw [sumC, sumC, sumC]
  exact Finset.sum_sub_distrib f g

private theorem sumC_scale (n : ℕ) (c : ℚ × ℚ) (f : Fin n → ℚ × ℚ) :
    finSumC n (fun i => cMul c (f i)) = cMul c (finSumC n f) := by
  induction n with
  | zero => apply Prod.ext <;> simp [finSumC, cMul]
  | succ n ih =>
    simp only [finSumC, ih]
    apply Prod.ext <;> dsimp only [cAdd, cMul] <;> ring

private theorem sumC_conj (n : ℕ) (f : Fin n → ℚ × ℚ) :
    finSumC n (fun i => cConj (f i)) = cConj (finSumC n f) := by
  induction n with
  | zero => simp [finSumC, cConj]
  | succ n ih =>
    simp only [finSumC, ih]
    apply Prod.ext
    · rfl
    · dsimp only [cAdd, cConj]
      ring

private theorem tr_add (r : ℕ) (X Y : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matAdd r X Y) = cAdd (matTr r X) (matTr r Y) :=
  sumC_add r (fun i => X i i) (fun i => Y i i)

private theorem tr_sub (r : ℕ) (X Y : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matSub r X Y) = cSub (matTr r X) (matTr r Y) :=
  sumC_sub r (fun i => X i i) (fun i => Y i i)

private theorem tr_scale (r : ℕ) (c : ℚ × ℚ) (X : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matScale r c X) = cMul c (matTr r X) :=
  sumC_scale r c (fun i => X i i)

private theorem tr_adj (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matAdj r X) = cConj (matTr r X) :=
  sumC_conj r (fun i => X i i)

private theorem tr_id (r : ℕ) : matTr r (matId r) = ((r : ℚ), 0) := by
  apply Prod.ext <;> simp [matTr, matId, sumC_fst, sumC_snd, sumQ]

private theorem mul_id_left (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matMul r (matId r) X = X := by
  funext i j
  change finSumC r (fun k => cMul (matId r i k) (X k j)) = X i j
  have h (k : Fin r) : cMul (matId r i k) (X k j) =
      if k = i then X k j else 0 := by
    by_cases e : k = i
    · simp [matId, e, cMul]
    · simp [matId, e, Ne.symm e, cMul]
  simp [h, sumC]

private theorem mul_id_right (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matMul r X (matId r) = X := by
  funext i j
  change finSumC r (fun k => cMul (X i k) (matId r k j)) = X i j
  have h (k : Fin r) : cMul (X i k) (matId r k j) =
      if k = j then X i k else 0 := by
    by_cases e : k = j <;> simp [matId, e, cMul]
  simp [h, sumC]

private theorem mul_sub_left (r : ℕ) (X Y Z : Fin r → Fin r → ℚ × ℚ) :
    matMul r (matSub r X Y) Z = matSub r (matMul r X Z) (matMul r Y Z) := by
  funext i j
  simp only [matMul, matSub, ← sumC_sub]
  apply congrArg (finSumC r)
  funext k
  apply Prod.ext <;> dsimp only [cSub, cMul] <;> ring

private theorem mul_sub_right (r : ℕ) (X Y Z : Fin r → Fin r → ℚ × ℚ) :
    matMul r X (matSub r Y Z) = matSub r (matMul r X Y) (matMul r X Z) := by
  funext i j
  simp only [matMul, matSub, ← sumC_sub]
  apply congrArg (finSumC r)
  funext k
  apply Prod.ext <;> dsimp only [cSub, cMul] <;> ring

private theorem mul_scale_left (r : ℕ) (c : ℚ × ℚ) (X Y : Fin r → Fin r → ℚ × ℚ) :
    matMul r (matScale r c X) Y = matScale r c (matMul r X Y) := by
  funext i j
  simp only [matMul, matScale, ← sumC_scale]
  apply congrArg (finSumC r)
  funext k
  apply Prod.ext <;> dsimp only [cMul] <;> ring

private theorem mul_scale_right (r : ℕ) (c : ℚ × ℚ) (X Y : Fin r → Fin r → ℚ × ℚ) :
    matMul r X (matScale r c Y) = matScale r c (matMul r X Y) := by
  funext i j
  simp only [matMul, matScale, ← sumC_scale]
  apply congrArg (finSumC r)
  funext k
  apply Prod.ext <;> dsimp only [cMul] <;> ring

private theorem cast_rank_ne_zero (r : ℕ) (hr : 1 ≤ r) : (r : ℚ) ≠ 0 := by
  exact_mod_cast (show r ≠ 0 by omega)

private theorem tr_free (r : ℕ) (hr : 1 ≤ r) (X : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matTraceFree r X) = (0, 0) := by
  have hn := cast_rank_ne_zero r hr
  unfold matTraceFree
  rw [tr_sub, tr_scale, tr_id]
  apply Prod.ext <;> dsimp only [cSub, cMul] <;> field_simp [hn] <;> ring

private theorem adj_free (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matAdj r (matTraceFree r X) = matTraceFree r (matAdj r X) := by
  funext i j
  change cConj (matTraceFree r X j i) = matTraceFree r (matAdj r X) i j
  unfold matTraceFree
  rw [tr_adj]
  by_cases e : i = j
  · subst j
    apply Prod.ext
    · simp [matAdj, matSub, matScale, matId, cConj, cSub, cMul]
    · simp [matAdj, matSub, matScale, matId, cConj, cSub, cMul]
      ring
  · apply Prod.ext <;>
      simp [matAdj, matSub, matScale, matId, cConj, cSub, cMul, e, Ne.symm e]

private theorem tr_mul_free (r : ℕ) (hr : 1 ≤ r) (X Y : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matMul r (matTraceFree r X) (matTraceFree r Y)) =
      cSub (matTr r (matMul r X Y))
        (cMul (1 / (r : ℚ), 0) (cMul (matTr r X) (matTr r Y))) := by
  have hn := cast_rank_ne_zero r hr
  simp only [matTraceFree, mul_sub_left, mul_sub_right, mul_scale_left, mul_scale_right,
    mul_id_left, mul_id_right, tr_sub, tr_scale, tr_id]
  apply Prod.ext <;> dsimp only [cSub, cMul] <;> field_simp [hn] <;> ring

private theorem disc_eq (r : ℕ) (hr : 1 ≤ r) (A D B : Fin r → Fin r → ℚ × ℚ) :
    bogomolovDisc r A D B =
      cMul (2 * (r : ℚ), 0)
        (cSub (matTr r (matMul r (matTraceFree r B) (matAdj r (matTraceFree r B))))
          (matTr r (matMul r (matTraceFree r A) (matTraceFree r D)))) := by
  have hn := cast_rank_ne_zero r hr
  simp only [adj_free, bogomolovDisc, chern2, chern1Sq, tr_mul_free r hr]
  apply Prod.ext <;> dsimp only [cSub, cMul] <;> field_simp [hn] <;> ring

private theorem tr_mul_adj (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matTr r (matMul r X (matAdj r X)) = (matFrobSq r X, 0) := by
  have h (z : ℚ × ℚ) : cMul z (cConj z) = (cNormSq z, 0) := by
    apply Prod.ext <;> dsimp only [cMul, cConj, cNormSq] <;> ring
  simp only [matTr, matMul, matAdj, h]
  apply Prod.ext
  · simp only [sumC_fst, matFrobSq]
  · simp [sumC_snd, sumQ]

private theorem norm_nonneg (z : ℚ × ℚ) : 0 ≤ cNormSq z :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem norm_zero (z : ℚ × ℚ) : cNormSq z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    change z.1 * z.1 + z.2 * z.2 = 0 at h
    have h₁ : z.1 * z.1 = 0 := by linarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
    have h₂ : z.2 * z.2 = 0 := by linarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
    exact Prod.ext ((mul_eq_zero.mp h₁).elim id id) ((mul_eq_zero.mp h₂).elim id id)
  · rintro rfl
    norm_num [cNormSq]

private theorem sumQ_nonneg (r : ℕ) (f : Fin r → ℚ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSumQ r f := by
  rw [sumQ]
  exact Finset.sum_nonneg (fun i _ => hf i)

private theorem sumQ_zero (r : ℕ) (f : Fin r → ℚ) (hf : ∀ i, 0 ≤ f i) :
    finSumQ r f = 0 ↔ ∀ i, f i = 0 := by
  rw [sumQ]
  simpa only [Finset.mem_univ, true_implies] using
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => hf i))

private theorem frob_nonneg (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    0 ≤ matFrobSq r X :=
  sumQ_nonneg r _ (fun i => sumQ_nonneg r _ (fun j => norm_nonneg (X i j)))

private theorem frob_zero (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matFrobSq r X = 0 ↔ ∀ i j, X i j = (0, 0) := by
  have h (i : Fin r) : finSumQ r (fun j => cNormSq (X i j)) = 0 ↔
      ∀ j, X i j = (0, 0) := by
    rw [sumQ_zero r _ (fun j => norm_nonneg (X i j))]
    simp only [norm_zero]
  rw [matFrobSq, sumQ_zero r _ (fun i => sumQ_nonneg r _ (fun j => norm_nonneg (X i j)))]
  simp only [h]

private theorem free_add (r : ℕ) (X Y : Fin r → Fin r → ℚ × ℚ) :
    matTraceFree r (matAdd r X Y) = matAdd r (matTraceFree r X) (matTraceFree r Y) := by
  funext i j
  unfold matTraceFree
  rw [tr_add]
  apply Prod.ext <;> simp only [matAdd, matSub, matScale, matId, cAdd, cSub, cMul] <;> ring

private theorem free_scalar (r : ℕ) (hr : 1 ≤ r) (c : ℚ × ℚ) (i j : Fin r) :
    matTraceFree r (matScale r c (matId r)) i j = (0, 0) := by
  have hn := cast_rank_ne_zero r hr
  unfold matTraceFree
  rw [tr_scale, tr_id]
  apply Prod.ext <;> dsimp only [matSub, matScale, cSub, cMul] <;> field_simp [hn] <;> ring

private theorem free_twist (r : ℕ) (hr : 1 ≤ r) (X : Fin r → Fin r → ℚ × ℚ) (c : ℚ × ℚ) :
    matTraceFree r (matAdd r X (matScale r c (matId r))) = matTraceFree r X := by
  funext i j
  rw [free_add]
  simp [matAdd, free_scalar r hr, cAdd]

private theorem disc_he (r : ℕ) (hr : 1 ≤ r) (A D B : Fin r → Fin r → ℚ × ℚ) (lam : ℚ)
    (hA : matAdj r A = A) (hAD : matAdd r A D = matScale r (lam, 0) (matId r)) :
    bogomolovDisc r A D B =
      (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) ∧
    0 ≤ (bogomolovDisc r A D B).1 ∧
    ((bogomolovDisc r A D B).1 = 0 ↔
      (∀ i j, matTraceFree r A i j = (0, 0)) ∧
      (∀ i j, matTraceFree r D i j = (0, 0)) ∧
      (∀ i j, matTraceFree r B i j = (0, 0))) := by
  have hD : matTraceFree r D = matScale r (-1, 0) (matTraceFree r A) := by
    funext i j
    have h : matAdd r (matTraceFree r A) (matTraceFree r D) i j = (0, 0) := by
      rw [← free_add, hAD, free_scalar r hr]
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext
    · simp [matAdd, cAdd] at h₁
      simp only [matScale, cMul]
      linarith
    · simp [matAdd, cAdd] at h₂
      simp only [matScale, cMul]
      linarith
  have hAh : matAdj r (matTraceFree r A) = matTraceFree r A := by rw [adj_free, hA]
  have hAA : matTr r (matMul r (matTraceFree r A) (matTraceFree r A)) =
      (matFrobSq r (matTraceFree r A), 0) := by
    simpa only [hAh] using tr_mul_adj r (matTraceFree r A)
  have hdisc : bogomolovDisc r A D B =
      (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) := by
    rw [disc_eq r hr, tr_mul_adj, hD, mul_scale_right, tr_scale, hAA]
    apply Prod.ext <;> dsimp only [cMul, cSub] <;> ring
  refine ⟨hdisc, ?_, ?_⟩
  · rw [hdisc]
    exact mul_nonneg (by positivity) (add_nonneg (frob_nonneg r _) (frob_nonneg r _))
  · rw [hdisc]
    have hp : (0 : ℚ) < 2 * (r : ℚ) := by
      have hpos : 0 < r := hr
      positivity
    have hnA := frob_nonneg r (matTraceFree r A)
    have hnB := frob_nonneg r (matTraceFree r B)
    constructor
    · intro hz
      have hs : matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B) = 0 :=
        (mul_eq_zero.mp hz).resolve_left hp.ne'
      have hAz := (frob_zero r _).mp (show matFrobSq r (matTraceFree r A) = 0 by linarith)
      have hBz := (frob_zero r _).mp (show matFrobSq r (matTraceFree r B) = 0 by linarith)
      refine ⟨hAz, ?_, hBz⟩
      intro i j
      simp [hD, matScale, hAz i j, cMul]
    · rintro ⟨hAz, _, hBz⟩
      change 2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)) = 0
      rw [(frob_zero r _).mpr hAz, (frob_zero r _).mpr hBz]
      ring

end OMA.S_mo_139026.Helpers

open OMA.S_mo_139026.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_139026.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr A D B
    exact ⟨tr_free r hr A, disc_eq r hr A D B⟩
  · intro r hr A D B lam hA _ hAD
    exact disc_he r hr A D B lam hA hAD
  · intro r hr A D B alpha delta beta
    dsimp only
    constructor
    · intro i j
      rw [free_twist r hr A alpha]
    · rw [disc_eq r hr, disc_eq r hr A D B,
        free_twist r hr A alpha, free_twist r hr D delta, free_twist r hr B beta]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
