import OMAStatements.S_mo_248017

open scoped Matrix
open MvPolynomial OMA.S_mo_248017

namespace OMA_Helpers

private noncomputable def half : BaseRing := C ((2 : ℂ)⁻¹)

private theorem half_add_half : half + half = 1 := by
  rw [half, ← map_add, ← map_one C]
  congr 1
  norm_num

private noncomputable def pairMatrix (i j : Fin 3) (b : BaseRing) :
    Matrix (Fin 3) (Fin 3) BaseRing :=
  fun u v => if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then
    if i = j then b else half * b
  else 0

private theorem pair_symm (i j : Fin 3) (b : BaseRing) :
    (pairMatrix i j b)ᵀ = pairMatrix i j b := by
  apply Matrix.ext
  intro u v
  change pairMatrix i j b v u = pairMatrix i j b u v
  have h : ((v = i ∧ u = j) ∨ (v = j ∧ u = i)) ↔
      ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by tauto
  simp only [pairMatrix, h]

private theorem pair_hom (i j : Fin 3) (b : BaseRing)
    (hb : b.IsHomogeneous (1 + weight i + weight j)) (u v : Fin 3) :
    (pairMatrix i j b u v).IsHomogeneous (1 + weight u + weight v) := by
  have hh : half.IsHomogeneous 0 := isHomogeneous_C (Fin 3) _
  have hab : (half * b).IsHomogeneous (1 + weight i + weight j) := by
    simpa only [zero_add] using hh.mul hb
  by_cases h : (u = i ∧ v = j) ∨ (u = j ∧ v = i)
  · rw [pairMatrix, if_pos h]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split_ifs <;> assumption
    · rw [add_right_comm 1]
      split_ifs <;> assumption
  · rw [pairMatrix, if_neg h]
    exact isHomogeneous_zero (Fin 3) ℂ _

private theorem pair_quad (i j : Fin 3) (b : BaseRing) :
    quadratic (pairMatrix i j b) = C b * X i * X j := by
  have h : C (half * b) + C (half * b) = (C b : FiberRing) := by
    rw [← map_add, ← add_mul, half_add_half, one_mul]
  have cases₃ (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases₃ i with rfl | rfl | rfl <;> rcases cases₃ j with rfl | rfl | rfl <;>
    simp (disch := decide) only [quadratic, pairMatrix, Fin.sum_univ_three, if_pos, if_neg,
      map_zero, zero_mul, zero_add, add_zero] <;>
    first
    | linear_combination h * (X 0 : FiberRing) * X 1
    | linear_combination h * (X 0 : FiberRing) * X 2
    | linear_combination h * (X 1 : FiberRing) * X 2

private noncomputable def liftLine : MvPolynomial (Fin 2) ℂ →+* FiberRing :=
  eval₂Hom (C.comp C) (fun i => X (Fin.castLE (by decide : 2 ≤ 3) i))

private noncomputable def baseMonomial (d : Fin 5 →₀ ℕ) (c : ℂ) : BaseRing :=
  C c * X 0 ^ d 2 * X 1 ^ d 3 * X 2 ^ d 4

private theorem plane_monomial (d : Fin 5 →₀ ℕ) (c : ℂ) :
    restrictToPlane (monomial d c) =
      C (baseMonomial d c) * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ (d 2 + d 3 + d 4) := by
  rw [restrictToPlane, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_five]
  change C (C c) * ((X 0 : FiberRing) ^ d 0 * X 1 ^ d 1 *
    (X 2 * C (X 0 : BaseRing)) ^ d 2 * (X 2 * C (X 1 : BaseRing)) ^ d 3 *
    (X 2 * C (X 2 : BaseRing)) ^ d 4) = _
  simp only [baseMonomial, map_mul, map_pow, mul_pow, pow_add]
  ring

private theorem line_monomial (d : Fin 5 →₀ ℕ) (c : ℂ) :
    liftLine (restrictToLine (monomial d c)) =
      C (C c) * X 0 ^ d 0 * X 1 ^ d 1 * (0 : FiberRing) ^ (d 2 + d 3 + d 4) := by
  rw [restrictToLine, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_five]
  change liftLine (C c * ((X 0 : MvPolynomial (Fin 2) ℂ) ^ d 0 * X 1 ^ d 1 *
    0 ^ d 2 * 0 ^ d 3 * 0 ^ d 4)) = _
  simp only [map_mul, map_pow, map_zero, liftLine, eval₂Hom_C, eval₂Hom_X',
    RingHom.comp_apply, pow_add]
  change C (C c) * ((X 0 : FiberRing) ^ d 0 * X 1 ^ d 1 * 0 ^ d 2 * 0 ^ d 3 * 0 ^ d 4) = _
  ring

private def Represents (p : FiberRing) (Q : Matrix (Fin 3) (Fin 3) BaseRing) : Prop :=
  Qᵀ = Q ∧ p = X 2 * quadratic Q ∧
    ∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j)

private theorem monomial_rep (d : Fin 5 →₀ ℕ) (c : ℂ) (hd : d.degree = 3) :
    ∃ Q, Represents (restrictToPlane (monomial d c) -
      liftLine (restrictToLine (monomial d c))) Q := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_five] at hd
  let k := d 2 + d 3 + d 4
  have hd' : d 0 + d 1 + k = 3 := by dsimp [k]; omega
  have hb : (baseMonomial d c).IsHomogeneous k := by
    simpa only [k, baseMonomial, zero_add, one_mul] using
      ((((isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X ℂ (0 : Fin 3)).pow (d 2))).mul
        ((isHomogeneous_X ℂ (1 : Fin 3)).pow (d 3))).mul
        ((isHomogeneous_X ℂ (2 : Fin 3)).pow (d 4)))
  rw [plane_monomial, line_monomial]
  change ∃ Q, Represents
    (C (baseMonomial d c) * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ k -
      C (C c) * X 0 ^ d 0 * X 1 ^ d 1 * (0 : FiberRing) ^ k) Q
  by_cases hk : k = 0
  · have h2 : d 2 = 0 := by dsimp [k] at hk; omega
    have h3 : d 3 = 0 := by dsimp [k] at hk; omega
    have h4 : d 4 = 0 := by dsimp [k] at hk; omega
    refine ⟨0, rfl, ?_, fun _ _ => isHomogeneous_zero (Fin 3) ℂ _⟩
    simp [hk, baseMonomial, h2, h3, h4, quadratic]
  · rw [zero_pow hk, mul_zero, sub_zero]
    have make (i j : Fin 3) (hij : k = 1 + weight i + weight j)
        (he : C (baseMonomial d c) * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ k =
          X 2 * (C (baseMonomial d c) * X i * X j)) :
        ∃ Q, Represents
          (C (baseMonomial d c) * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ k) Q :=
      ⟨pairMatrix i j _, pair_symm i j _, by rw [pair_quad]; exact he,
        pair_hom i j _ (hij ▸ hb)⟩
    have hc :
        (d 0 = 2 ∧ d 1 = 0 ∧ k = 1) ∨ (d 0 = 1 ∧ d 1 = 1 ∧ k = 1) ∨
        (d 0 = 0 ∧ d 1 = 2 ∧ k = 1) ∨ (d 0 = 1 ∧ d 1 = 0 ∧ k = 2) ∨
        (d 0 = 0 ∧ d 1 = 1 ∧ k = 2) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ k = 3) := by omega
    rcases hc with h | h | h | h | h | h
    · exact make 0 0 (by simpa [weight] using h.2.2) (by rw [h.1, h.2.1, h.2.2]; ring)
    · exact make 0 1 (by simpa [weight] using h.2.2) (by rw [h.1, h.2.1, h.2.2]; ring)
    · exact make 1 1 (by simpa [weight] using h.2.2) (by rw [h.1, h.2.1, h.2.2]; ring)
    · exact make 0 2 (by simpa [weight] using h.2.2) (by rw [h.1, h.2.1, h.2.2]; ring)
    · exact make 1 2 (by simpa [weight] using h.2.2) (by rw [h.1, h.2.1, h.2.2]; ring)
    · exact make 2 2 (by simpa [weight] using h.2.2) (by rw [h.1, h.2.1, h.2.2]; ring)

private theorem sum_rep {α : Type*} (s : Finset α) (f : α → FiberRing)
    (h : ∀ a ∈ s, ∃ Q, Represents (f a) Q) : ∃ Q, Represents (∑ a ∈ s, f a) Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, rfl, by simp [quadratic], fun _ _ => isHomogeneous_zero (Fin 3) ℂ _⟩
  | insert a s ha ih =>
      obtain ⟨A, hA, hpA, hhA⟩ := h a (by simp)
      obtain ⟨B, hB, hpB, hhB⟩ := ih (fun i hi => h i (by simp [hi]))
      refine ⟨A + B, by rw [Matrix.transpose_add, hA, hB], ?_,
        fun i j => (hhA i j).add (hhB i j)⟩
      have hquad : quadratic (A + B) = quadratic A + quadratic B := by
        simp only [quadratic, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_insert ha, hpA, hpB, hquad, mul_add]

private theorem quadratic_injective_of_symm {Q P : Matrix (Fin 3) (Fin 3) BaseRing}
    (hQ : Qᵀ = Q) (hP : Pᵀ = P) (h : quadratic Q = quadratic P) : Q = P := by
  have sq (i j : Fin 3) : Q j i = Q i j := congrArg (fun M => M i j) hQ
  have sp (i j : Fin 3) : P j i = P i j := congrArg (fun M => M i j) hP
  let eval (i j : Fin 3) : FiberRing →+* BaseRing :=
    eval₂Hom (RingHom.id BaseRing) (fun k => if k = i ∨ k = j then 1 else 0)
  have ev (i j : Fin 3) : eval i j (quadratic Q) = eval i j (quadratic P) :=
    congrArg (eval i j) h
  simp only [eval] at ev
  simp only [quadratic, map_add, map_mul, eval₂Hom_C, RingHom.id_apply, eval₂Hom_X',
    Fin.sum_univ_three] at ev
  have e00 := ev 0 0
  have e11 := ev 1 1
  have e22 := ev 2 2
  have e01 := ev 0 1
  have e02 := ev 0 2
  have e12 := ev 1 2
  simp (disch := decide) only [if_pos, if_neg, mul_zero, mul_one, zero_add, add_zero]
    at e00 e11 e22 e01 e02 e12
  rw [sq 0 1, sp 0 1, e00, e11] at e01
  rw [sq 0 2, sp 0 2, e00, e22] at e02
  rw [sq 1 2, sp 1 2, e11, e22] at e12
  have cancel {a b : BaseRing} (hab : (2 : BaseRing) * a = 2 * b) : a = b :=
    mul_left_cancel₀ (by norm_num : (2 : BaseRing) ≠ 0) hab
  have h01 : Q 0 1 = P 0 1 := cancel (by linear_combination e01)
  have h02 : Q 0 2 = P 0 2 := cancel (by linear_combination e02)
  have h12 : Q 1 2 = P 1 2 := cancel (by linear_combination e12)
  have cases₃ (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  apply Matrix.ext
  intro i j
  rcases cases₃ i with rfl | rfl | rfl <;> rcases cases₃ j with rfl | rfl | rfl <;>
    first | assumption | (rw [sq, sp]; assumption)

private theorem exists_rep (F : MvPolynomial (Fin 5) ℂ)
    (hF : F.IsHomogeneous 3) (hl : restrictToLine F = 0) :
    ∃! Q, Represents (restrictToPlane F) Q := by
  let f (d : Fin 5 →₀ ℕ) :=
    restrictToPlane (monomial d (coeff d F)) - liftLine (restrictToLine (monomial d (coeff d F)))
  have hf : restrictToPlane F - liftLine (restrictToLine F) = ∑ d ∈ F.support, f d := by
    conv_lhs => rw [as_sum F]
    simp only [f, map_sum, Finset.sum_sub_distrib]
  rw [hl, map_zero, sub_zero] at hf
  obtain ⟨Q, hQ⟩ := sum_rep F.support f fun d hd =>
    monomial_rep d (coeff d F) (by rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hd))
  rw [← hf] at hQ
  refine ⟨Q, hQ, fun P hP => quadratic_injective_of_symm hP.1 hQ.1 ?_⟩
  exact mul_left_cancel₀ (X_ne_zero 2) (hP.2.1.symm.trans hQ.2.1)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_248017.main := by
  refine ⟨OMA_Helpers.exists_rep, ?_, ?_⟩
  · intro Q hQ
    have h (i j k : Fin 3)
        (hd : (1 + weight 0 + weight i) + (1 + weight 1 + weight j) +
          (1 + weight 2 + weight k) = 5) :
        (Q 0 i * Q 1 j * Q 2 k).IsHomogeneous 5 :=
      hd ▸ ((hQ 0 i).mul (hQ 1 j)).mul (hQ 2 k)
    have hdet : Q.det.IsHomogeneous 5 := by
      rw [Matrix.det_fin_three]
      repeat' first | apply IsHomogeneous.add | apply IsHomogeneous.sub
      all_goals exact h _ _ _ (by decide)
    exact ⟨hdet, hdet.totalDegree⟩
  · intro Q P t
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    simp only [Fintype.card_fin]
    ring
