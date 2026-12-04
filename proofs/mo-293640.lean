import OMAStatements.S_mo_293640
open OMA.S_mo_293640
open scoped MonoidAlgebra

private lemma contract_zero (a : G → ℚ) (h : G) :
    contraction (0 : ℚ[G]) a h = 0 := by
  simp [contraction]

private lemma contract_add (f g : ℚ[G]) (a : G → ℚ) (h : G) :
    contraction (f + g) a h = contraction f a h + contraction g a h := by
  classical
  simp only [contraction, MonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index <;> intros <;> simp [add_mul]

private lemma contract_single (g : G) (c : ℚ) (a : G → ℚ) (h : G) :
    contraction (MonoidAlgebra.single g c) a h = c * a (g * h) := by
  classical
  simp [contraction, MonoidAlgebra.coeff_single]

private lemma contract_add_fun (f : ℚ[G]) (a b : G → ℚ) (h : G) :
    contraction f (a + b) h = contraction f a h + contraction f b h := by
  classical
  simp [contraction, mul_add, Finsupp.sum_add]

private lemma contract_zero_fun (f : ℚ[G]) (h : G) :
    contraction f 0 h = 0 := by
  simp [contraction]

private lemma algebra_induction {P : ℚ[G] → Prop} (f : ℚ[G])
    (hz : P 0) (hs : ∀ x c, P (MonoidAlgebra.single x c))
    (ha : ∀ p q, P p → P q → P (p + q)) : P f := by
  classical
  have he : MonoidAlgebra.ofCoeff f.coeff = f := by simp
  rw [← he]
  generalize f.coeff = m
  induction m using Finsupp.induction with
  | zero => simpa using hz
  | single_add x c p hx hc ih =>
    simpa using ha _ _ (hs x c) ih

theorem OMA.solution : type_of% @OMA.S_mo_293640.main := by
  constructor
  · intro f g a
    induction f using algebra_induction generalizing g with
    | hz =>
      have hz : contraction (0 : ℚ[G]) a = 0 := funext (contract_zero a)
      rw [zero_mul, hz]
      exact funext (fun h => (contract_zero_fun g h).symm)
    | hs x c =>
      induction g using algebra_induction with
      | hz =>
        funext h
        simp [contract_zero]
      | hs y d =>
        funext h
        simp only [MonoidAlgebra.single_mul_single, contract_single, mul_assoc,
          mul_left_comm c d]
      | ha p q hp hq =>
        funext h
        rw [mul_add, contract_add, contract_add, congrFun hp h, congrFun hq h]
    | ha p q hp hq =>
      funext h
      rw [add_mul, contract_add, congrFun (hp g) h, congrFun (hq g) h]
      have he : contraction (p + q) a = contraction p a + contraction q a :=
        funext (contract_add p q a)
      rw [he, contract_add_fun]
  · classical
    let x : G := Equiv.swap 0 1
    let y : G := Equiv.swap 1 2
    let a : G → ℚ := fun t => if t = x * y then 1 else 0
    refine ⟨MonoidAlgebra.single x 1, MonoidAlgebra.single y 1, a, ?_⟩
    intro he
    have hh := congrFun he (1 : G)
    have hne : y * x ≠ x * y := by
      intro hxy
      have hh := congrArg (fun t : G => t 0) hxy
      simp [x, y, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hh
    simp [MonoidAlgebra.single_mul_single, contract_single, a, hne] at hh
