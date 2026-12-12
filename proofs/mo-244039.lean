import OMAStatements.S_mo_244039
import Mathlib.Tactic.Ring

namespace OMA.Mo244039Helper

open OMA.S_mo_244039
open scoped BigOperators

variable {K : Type} [CommRing K] {m n r s : ℕ}

private lemma left_comp (A G : Fin m → Fin m → K)
    (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp A (leftOp G X) i j =
      ∑ k : Fin m, (∑ l : Fin m, A i l * G l k) * X k j := by
  simp only [leftOp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma commute (A : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (X : Fin m → Fin n → K) :
    leftOp A (rightOp B X) = rightOp B (leftOp A X) := by
  funext i j
  simp only [leftOp, rightOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma left_add (A : Fin m → Fin m → K) (X Y : Fin m → Fin n → K)
    (i : Fin m) (j : Fin n) :
    leftOp A (fun k l => X k l + Y k l) i j = leftOp A X i j + leftOp A Y i j := by
  simp only [leftOp, mul_add, Finset.sum_add_distrib]

private lemma right_add (B : Fin n → Fin n → K) (X Y : Fin m → Fin n → K) :
    rightOp B (fun k l => X k l + Y k l) =
      fun i j => rightOp B X i j + rightOp B Y i j := by
  funext i j
  simp only [rightOp, mul_add, Finset.sum_add_distrib]

private lemma left_inv (G : Fin m → Fin m → K)
    (hG : ∀ i k, (∑ l : Fin m, G i l * G l k) = if i = k then 1 else 0)
    (X : Fin m → Fin n → K) :
    leftOp G (leftOp G X) = X := by
  funext i j
  rw [left_comp]
  simp_rw [hG, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma left_anti (A G : Fin m → Fin m → K)
    (h : ∀ i k, (∑ l : Fin m, A i l * G l k) + (∑ l : Fin m, G i l * A l k) = 0)
    (X : Fin m → Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp A (leftOp G X) i j + leftOp G (leftOp A X) i j = 0 := by
  rw [left_comp, left_comp, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ => by rw [← add_mul, h, zero_mul]

private lemma dirac_sq (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hG : ∀ i k, (∑ l : Fin m, G i l * G l k) = if i = k then 1 else 0)
    (h : ∀ i k, (∑ l : Fin m, A i l * G l k) + (∑ l : Fin m, G i l * A l k) = 0)
    (X : Fin m → Fin n → K) :
    prodDirac A G B (prodDirac A G B X) =
      fun i j => leftOp A (leftOp A X) i j + rightOp B (rightOp B X) i j := by
  funext i j
  change leftOp A (fun k l => leftOp A X k l + leftOp G (rightOp B X) k l) i j +
    leftOp G (rightOp B (fun k l => leftOp A X k l + leftOp G (rightOp B X) k l)) i j = _
  rw [left_add, right_add, left_add, ← commute A B X,
    ← commute G B (rightOp B X), left_inv G hG]
  rw [← add_assoc, add_assoc (leftOp A (leftOp A X) i j), left_anti A G h, add_zero]

private lemma dot_adj (A : Fin m → Fin m → K) (hA : ∀ i k, A i k = A k i)
    (x y : Fin m → K) :
    (∑ i : Fin m, applyMat A x i * y i) = ∑ i : Fin m, x i * applyMat A y i := by
  simp only [applyMat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hA k i]
  ring

private lemma left_adj (A : Fin m → Fin m → K) (hA : ∀ i k, A i k = A k i)
    (X Y : Fin m → Fin n → K) :
    innerProd (leftOp A X) Y = innerProd X (leftOp A Y) := by
  unfold innerProd
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => leftOp A X i j * Y i j),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => X i j * leftOp A Y i j)]
  exact Finset.sum_congr rfl fun j _ => dot_adj A hA (fun i => X i j) (fun i => Y i j)

private lemma right_adj (B : Fin n → Fin n → K) (hB : ∀ j l, B j l = B l j)
    (X Y : Fin m → Fin n → K) :
    innerProd (rightOp B X) Y = innerProd X (rightOp B Y) :=
  Finset.sum_congr rfl fun i _ => dot_adj B hB (X i) (Y i)

private lemma inner_add_left (X Y Z : Fin m → Fin n → K) :
    innerProd (fun i j => X i j + Y i j) Z = innerProd X Z + innerProd Y Z := by
  simp only [innerProd, add_mul, Finset.sum_add_distrib]

private lemma inner_add_right (X Y Z : Fin m → Fin n → K) :
    innerProd X (fun i j => Y i j + Z i j) = innerProd X Y + innerProd X Z := by
  simp only [innerProd, mul_add, Finset.sum_add_distrib]

private lemma dirac_norm (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hA : ∀ i k, A i k = A k i) (hB : ∀ j l, B j l = B l j)
    (hGs : ∀ i k, G i k = G k i)
    (hG : ∀ i k, (∑ l : Fin m, G i l * G l k) = if i = k then 1 else 0)
    (h : ∀ i k, (∑ l : Fin m, A i l * G l k) + (∑ l : Fin m, G i l * A l k) = 0)
    (X : Fin m → Fin n → K) :
    innerProd (prodDirac A G B X) (prodDirac A G B X) =
      innerProd (leftOp A X) (leftOp A X) + innerProd (rightOp B X) (rightOp B X) := by
  have adj (Y Z : Fin m → Fin n → K) :
      innerProd (prodDirac A G B Y) Z = innerProd Y (prodDirac A G B Z) := by
    unfold prodDirac
    rw [inner_add_left, inner_add_right, left_adj A hA, left_adj G hGs, right_adj B hB, commute]
  rw [adj, dirac_sq A G B hG h, inner_add_right, ← left_adj A hA, ← right_adj B hB]

private lemma inner_nonneg [LinearOrder K] [IsStrictOrderedRing K] (X : Fin m → Fin n → K) :
    0 ≤ innerProd X X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma inner_zero [LinearOrder K] [IsStrictOrderedRing K] {X : Fin m → Fin n → K}
    (h : innerProd X X = 0) : X = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j))).mp h
  funext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (X i k))).mp
    (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hj

private lemma dirac_zero [LinearOrder K] [IsStrictOrderedRing K]
    (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hA : ∀ i k, A i k = A k i) (hB : ∀ j l, B j l = B l j)
    (hGs : ∀ i k, G i k = G k i)
    (hG : ∀ i k, (∑ l : Fin m, G i l * G l k) = if i = k then 1 else 0)
    (h : ∀ i k, (∑ l : Fin m, A i l * G l k) + (∑ l : Fin m, G i l * A l k) = 0)
    (X : Fin m → Fin n → K) :
    prodDirac A G B X = 0 ↔ leftOp A X = 0 ∧ rightOp B X = 0 := by
  constructor
  · intro hz
    have hs := (dirac_norm A G B hA hB hGs hG h X).symm
    rw [hz] at hs
    have hs' : innerProd (leftOp A X) (leftOp A X) +
        innerProd (rightOp B X) (rightOp B X) = 0 := by simpa [innerProd] using hs
    rcases (add_eq_zero_iff_of_nonneg (inner_nonneg _) (inner_nonneg _)).mp hs' with ⟨hl, hr⟩
    exact ⟨inner_zero hl, inner_zero hr⟩
  · rintro ⟨hl, hr⟩
    funext i j
    change leftOp A X i j + leftOp G (rightOp B X) i j = 0
    rw [hl, hr]
    simp [leftOp]

private def combine (u : Fin r → Fin m → K) (c : Fin r → K) (i : Fin m) : K :=
  ∑ a : Fin r, c a * u a i

private lemma apply_combine (A : Fin m → Fin m → K) (u : Fin r → Fin m → K)
    (c : Fin r → K) (i : Fin m) :
    applyMat A (combine u c) i = combine (fun a => applyMat A (u a)) c i := by
  simp only [applyMat, combine, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma combine_injective (u : Fin r → Fin m → K)
    (hu : ∀ c : Fin r → K, (∀ i, combine u c i = 0) → c = 0) :
    Function.Injective (combine u) := by
  intro c d h
  have hz : (fun a => c a - d a) = 0 := hu _ fun i => by
    simpa only [combine, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr (congrFun h i)
  exact funext fun a => sub_eq_zero.mp (congrFun hz a)

private lemma tensor_cols (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (C : Fin r → Fin s → K) (i : Fin m) (j : Fin n) :
    tensorBasisMap u v C i j = combine u (fun a => combine v (C a) j) i := by
  simp only [tensorBasisMap, combine, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma tensor_rows (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (C : Fin r → Fin s → K) (i : Fin m) (j : Fin n) :
    tensorBasisMap u v C i j = combine v (fun b => combine u (fun a => C a b) i) j := by
  simp only [tensorBasisMap, combine, Finset.sum_mul]
  exact Finset.sum_comm

private lemma left_tensor (A : Fin m → Fin m → K)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K) (C : Fin r → Fin s → K) :
    leftOp A (tensorBasisMap u v C) = tensorBasisMap (fun a => applyMat A (u a)) v C := by
  funext i j
  change applyMat A (fun k => tensorBasisMap u v C k j) i = _
  rw [show (fun k => tensorBasisMap u v C k j) = combine u (fun a => combine v (C a) j)
    from funext fun k => tensor_cols u v C k j, apply_combine, tensor_cols]

private lemma right_tensor (B : Fin n → Fin n → K)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K) (C : Fin r → Fin s → K) :
    rightOp B (tensorBasisMap u v C) = tensorBasisMap u (fun b => applyMat B (v b)) C := by
  funext i j
  change applyMat B (fun l => tensorBasisMap u v C i l) j = _
  rw [show (fun l => tensorBasisMap u v C i l) = combine v (fun b => combine u (fun a => C a b) i)
    from funext fun l => tensor_rows u v C i l, apply_combine, tensor_rows]

private lemma kernel_basis (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hk : ∀ X, prodDirac A G B X = 0 ↔ leftOp A X = 0 ∧ rightOp B X = 0)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (hu : ∀ a, applyMat A (u a) = 0)
    (hui : ∀ c : Fin r → K, (∀ i, combine u c i = 0) → c = 0)
    (hus : ∀ w, applyMat A w = 0 → ∃ c : Fin r → K, ∀ i, w i = combine u c i)
    (hv : ∀ b, applyMat B (v b) = 0)
    (hvi : ∀ d : Fin s → K, (∀ j, combine v d j = 0) → d = 0)
    (hvs : ∀ z, applyMat B z = 0 → ∃ d : Fin s → K, ∀ j, z j = combine v d j) :
    (∀ C, prodDirac A G B (tensorBasisMap u v C) = 0) ∧
    (∀ C₁ C₂, tensorBasisMap u v C₁ = tensorBasisMap u v C₂ → C₁ = C₂) ∧
    (∀ X, prodDirac A G B X = 0 → ∃ C, tensorBasisMap u v C = X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C
    rw [hk, left_tensor, right_tensor]
    constructor
    · funext i j
      simp [tensorBasisMap, hu]
    · funext i j
      simp [tensorBasisMap, hv]
  · intro C₁ C₂ he
    have hc (j : Fin n) : (fun a => combine v (C₁ a) j) = fun a => combine v (C₂ a) j := by
      apply combine_injective u hui
      funext i
      have hij := congrFun (congrFun he i) j
      simpa only [tensor_cols] using hij
    exact funext fun a => combine_injective v hvi (funext fun j => congrFun (hc j) a)
  · intro X hX
    obtain ⟨hl, hr⟩ := (hk X).mp hX
    have hcol (j : Fin n) : ∃ c : Fin r → K, ∀ i, X i j = combine u c i :=
      hus (fun i => X i j) (funext fun i => congrFun (congrFun hl i) j)
    choose c hc using hcol
    have hcoeff (j : Fin n) : (fun a => applyMat B (fun l => c l a) j) = 0 := by
      apply hui
      intro i
      calc
        combine u (fun a => applyMat B (fun l => c l a) j) i =
            combine (fun a => applyMat B (fun l => c l a)) (fun a => u a i) j := by
              simp only [combine, mul_comm]
        _ = applyMat B (combine (fun a l => c l a) (fun a => u a i)) j :=
          (apply_combine B (fun a l => c l a) (fun a => u a i) j).symm
        _ = applyMat B (X i) j := by
          congr 1
          funext l
          rw [hc l i]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = 0 := congrFun (congrFun hr i) j
    have hrow (a : Fin r) : ∃ d : Fin s → K, ∀ j, c j a = combine v d j :=
      hvs (fun j => c j a) (funext fun j => congrFun (hcoeff j) a)
    choose C hC using hrow
    refine ⟨C, funext fun i => funext fun j => ?_⟩
    rw [tensor_cols, hc j i]
    exact Finset.sum_congr rfl fun a _ => congrArg (fun z => z * u a i) (hC a j).symm

private lemma grading (G : Fin m → Fin m → K) (H : Fin n → Fin n → K)
    (u : Fin r → Fin m → K) (v : Fin s → Fin n → K)
    (e : Fin r → K) (f : Fin s → K)
    (hu : ∀ a i, applyMat G (u a) i = e a * u a i)
    (hv : ∀ b j, applyMat H (v b) j = f b * v b j)
    (C : Fin r → Fin s → K) :
    leftOp G (rightOp H (tensorBasisMap u v C)) =
      tensorBasisMap u v (fun a b => (e a * f b) * C a b) := by
  rw [right_tensor, left_tensor]
  funext i j
  simp only [tensorBasisMap, hu, hv]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma contrast [LinearOrder K] [IsStrictOrderedRing K]
    (A G : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (hG : ∀ i k, (∑ l : Fin m, G i l * G l k) = if i = k then 1 else 0)
    (u : Fin m → K) (v : Fin n → K)
    (hu : applyMat A u = 0) (hu' : u ≠ 0) (hv' : applyMat B v ≠ 0) :
    leftOp A (rightOp B (fun i j => u i * v j)) = 0 ∧
      prodDirac A G B (fun i j => u i * v j) ≠ 0 := by
  let X : Fin m → Fin n → K := fun i j => u i * v j
  change leftOp A (rightOp B X) = 0 ∧ prodDirac A G B X ≠ 0
  have hl : leftOp A X = 0 := by
    funext i j
    have he : leftOp A X i j = applyMat A u i * v j := by
      simp only [leftOp, X, applyMat, Finset.sum_mul, mul_assoc]
    simp [he, hu]
  constructor
  · funext i j
    rw [commute, hl]
    simp [rightOp]
  intro hz
  have hg : leftOp G (rightOp B X) = 0 := by
    funext i j
    have hij := congrFun (congrFun hz i) j
    change leftOp A X i j + leftOp G (rightOp B X) i j = 0 at hij
    simpa [hl] using hij
  have hr : rightOp B X = 0 := by
    funext i j
    rw [← left_inv G hG (rightOp B X), hg]
    simp [leftOp]
  have hi : ∃ i, u i ≠ 0 := by
    by_contra h
    exact hu' (funext fun i => by simpa using not_exists.mp h i)
  obtain ⟨i, hi⟩ := hi
  apply hv'
  funext j
  have he : rightOp B X i j = u i * applyMat B v j := by
    simp only [rightOp, X, applyMat, Finset.mul_sum, mul_left_comm]
  exact (mul_eq_zero.mp (he.symm.trans (congrFun (congrFun hr i) j))).resolve_left hi

end OMA.Mo244039Helper

open OMA.Mo244039Helper in
theorem OMA.solution : type_of% @OMA.S_mo_244039.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m n A G B hA hB hGs hG h
    exact ⟨dirac_sq A G B hG h, dirac_norm A G B hA hB hGs hG h,
      dirac_zero A G B hA hB hGs hG h⟩
  · intro K _ _ _ m n r s A G B H hA hB hGs hG h u v e f
      hu hui hus hv hvi hvs hug hvg
    obtain ⟨hker, hinj, hsurj⟩ :=
      kernel_basis A G B (dirac_zero A G B hA hB hGs hG h) u v hu hui hus hv hvi hvs
    exact ⟨hker, hinj, hsurj, grading G H u v e f hug hvg⟩
  · intro p₁ q₁ p₂ q₂
    ring
  · exact fun A G B hG u v hu hu' hv' => contrast A G B hG u v hu hu' hv'
  · intro K _ _ _ B₁ B₂ m n r s A G B hA hB hGs hG h u v hu hui hus hv hvi hvs x y
    exact kernel_basis (A x) (G x) (B y)
      (dirac_zero (A x) (G x) (B y) (hA x) (hB y) (hGs x) (hG x) (h x))
      (u x) (v y) (hu x) (hui x) (hus x) (hv y) (hvi y) (hvs y)
