import OMAStatements.S_mo_388958
open OMA.S_mo_388958

namespace Mo388958Proof

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

lemma rank_one (a x y z w : ℂ)
    (hx : x * z = a) (hy : y * w = a) (hu : x * w = 0) (hv : y * z = 0) :
    a = 0 := by
  have h : a * a = 0 := calc
    a * a = (x * z) * (y * w) := by rw [hx, hy]
    _ = (x * w) * (y * z) := by ring
    _ = 0 := by rw [hu, hv, zero_mul]
  exact (mul_eq_zero.mp h).elim id id

lemma diagonal_shape (h : Mat)
    (hc : ∀ X : Mat, h * X - X * h = 0 ↔ X ∈ levi) :
    h = Matrix.diagonal ![h 0 0, h 0 0, h 2 2] := by
  have hh := (hc h).mp (sub_self _)
  change h 0 2 = 0 ∧ h 1 2 = 0 ∧ h 2 0 = 0 ∧ h 2 1 = 0 at hh
  obtain ⟨h02, h12, h20, h21⟩ := hh
  let D : Mat := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  let E : Mat := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  have hD := (hc D).mpr (by simp [D, levi])
  have hE := (hc E).mpr (by simp [E, levi])
  have h01 : h 0 1 = 0 := by
    have H := congrArg (fun A : Mat => A 0 1) hD
    simp only [D, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at H
    simpa using H
  have h10 : h 1 0 = 0 := by
    have H := congrArg (fun A : Mat => A 1 0) hD
    simp only [D, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at H
    simpa using H
  have h11 : h 1 1 = h 0 0 := by
    have H : h 0 0 - h 1 1 = 0 := by
      have H := congrArg (fun A : Mat => A 0 1) hE
      simp only [E, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at H
      simpa using H
    exact (sub_eq_zero.mp H).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, h01, h10, h02, h12, h20, h21, h11]

lemma diagonal_zero (a b : ℂ) (e f : Mat)
    (h : Mat) (hd : h = Matrix.diagonal ![a, a, b])
    (he : h * e - e * h = 2 • e)
    (hf : h * f - f * h = -(2 • f))
    (hef : e * f - f * e = h) : h = 0 := by
  let d : Fin 3 → ℂ := ![a, a, b]
  change h = Matrix.diagonal d at hd
  have ep (i j : Fin 3) : (d i - d j - 2) * e i j = 0 := by
    have H := congrArg (fun A : Mat => A i j) he
    simp only [hd, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      two_smul, Matrix.add_apply] at H
    linear_combination H
  have fp (i j : Fin 3) : (d i - d j + 2) * f i j = 0 := by
    have H := congrArg (fun A : Mat => A i j) hf
    simp only [hd, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      two_smul, Matrix.add_apply, Matrix.neg_apply] at H
    linear_combination H
  have e_eq (i j : Fin 3) (hij : d i = d j) : e i j = 0 := by
    have H := ep i j
    rw [hij, sub_self] at H
    exact (mul_eq_zero.mp H).resolve_left (by norm_num)
  have f_eq (i j : Fin 3) (hij : d i = d j) : f i j = 0 := by
    have H := fp i j
    rw [hij, sub_self] at H
    exact (mul_eq_zero.mp H).resolve_left (by norm_num)
  have e00 := e_eq 0 0 rfl
  have e01 := e_eq 0 1 rfl
  have e10 := e_eq 1 0 rfl
  have e11 := e_eq 1 1 rfl
  have e22 := e_eq 2 2 rfl
  have f00 := f_eq 0 0 rfl
  have f01 := f_eq 0 1 rfl
  have f10 := f_eq 1 0 rfl
  have f11 := f_eq 1 1 rfl
  have f22 := f_eq 2 2 rfl
  have c (i j : Fin 3) :
      ∑ k : Fin 3, e i k * f k j - ∑ k : Fin 3, f i k * e k j =
        Matrix.diagonal d i j := by
    simpa only [Matrix.sub_apply, Matrix.mul_apply, hd] using
      congrArg (fun A : Mat => A i j) hef
  have c00 : e 0 2 * f 2 0 - f 0 2 * e 2 0 = a := by
    simpa [Fin.sum_univ_three, d, e00, e01, e10, f00, f01, f10] using c 0 0
  have c01 : e 0 2 * f 2 1 - f 0 2 * e 2 1 = 0 := by
    simpa [Fin.sum_univ_three, d, e00, e01, e11, f00, f01, f11] using c 0 1
  have c10 : e 1 2 * f 2 0 - f 1 2 * e 2 0 = 0 := by
    simpa [Fin.sum_univ_three, d, e00, e10, e11, f00, f10, f11] using c 1 0
  have c11 : e 1 2 * f 2 1 - f 1 2 * e 2 1 = a := by
    simpa [Fin.sum_univ_three, d, e01, e10, e11, f01, f10, f11] using c 1 1
  have c22 : e 2 0 * f 0 2 + e 2 1 * f 1 2 -
      (f 2 0 * e 0 2 + f 2 1 * e 1 2) = b := by
    simpa [Fin.sum_univ_three, d, e22, f22] using c 2 2
  have ha : a = 0 := by
    by_cases hab : a - b = 2
    · have h₁ : b - a - 2 ≠ 0 := by
        intro H
        have hfour : (4 : ℂ) = 0 := by linear_combination -hab - H
        norm_num at hfour
      have h₂ : a - b + 2 ≠ 0 := by rw [hab]; norm_num
      have e20 : e 2 0 = 0 := (mul_eq_zero.mp (ep 2 0)).resolve_left h₁
      have e21 : e 2 1 = 0 := (mul_eq_zero.mp (ep 2 1)).resolve_left h₁
      have f02 : f 0 2 = 0 := (mul_eq_zero.mp (fp 0 2)).resolve_left h₂
      have f12 : f 1 2 = 0 := (mul_eq_zero.mp (fp 1 2)).resolve_left h₂
      apply rank_one a (e 0 2) (e 1 2) (f 2 0) (f 2 1)
      · simpa [e20, f02] using c00
      · simpa [e21, f12] using c11
      · simpa [e21, f02] using c01
      · simpa [e20, f12] using c10
    · have h₁ : a - b - 2 ≠ 0 := by
        intro H
        exact hab (sub_eq_zero.mp H)
      have h₂ : b - a + 2 ≠ 0 := by
        intro H
        apply hab
        linear_combination -H
      have e02 : e 0 2 = 0 := (mul_eq_zero.mp (ep 0 2)).resolve_left h₁
      have e12 : e 1 2 = 0 := (mul_eq_zero.mp (ep 1 2)).resolve_left h₁
      have f20 : f 2 0 = 0 := (mul_eq_zero.mp (fp 2 0)).resolve_left h₂
      have f21 : f 2 1 = 0 := (mul_eq_zero.mp (fp 2 1)).resolve_left h₂
      apply rank_one a (-f 0 2) (-f 1 2) (e 2 0) (e 2 1)
      · simpa [e02, f20] using c00
      · simpa [e12, f21] using c11
      · simpa [e02, f21] using c01
      · simpa [e12, f20] using c10
  have hb : b = 0 := by
    linear_combination -c00 - c11 - c22 - 2 * ha
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d, ha, hb, Matrix.diagonal]

end Mo388958Proof

open Mo388958Proof

theorem OMA.solution : type_of% @OMA.S_mo_388958.main := by
  rintro ⟨e, h, f, P, he, hf, hef, hc⟩
  let p : Mat := ↑P
  let q : Mat := ↑(P⁻¹)
  have hpq : p * q = 1 := by simp [p, q]
  have hqp : q * p = 1 := by simp [p, q]
  let T (A : Mat) : Mat := q * A * p
  let S (A : Mat) : Mat := p * A * q
  have t_mul (A B : Mat) : T (A * B) = T A * T B := by
    simp only [T, mul_assoc]
    rw [← mul_assoc p q, hpq, one_mul]
  have t_sub (A B : Mat) : T (A - B) = T A - T B := by
    simp only [T, mul_sub, sub_mul]
  have t_add (A B : Mat) : T (A + B) = T A + T B := by
    simp only [T, mul_add, add_mul]
  have t_neg (A : Mat) : T (-A) = -T A := by
    simp only [T, mul_neg, neg_mul]
  have t_zero : T 0 = 0 := by simp [T]
  have ts (A : Mat) : T (S A) = A := by
    simp only [T, S, mul_assoc]
    rw [← mul_assoc q p, hqp, one_mul, mul_one]
  have st (A : Mat) : S (T A) = A := by
    simp only [T, S, mul_assoc]
    rw [← mul_assoc p q, hpq, one_mul, mul_one]
  have t_inj : Function.Injective T := by
    intro A B H
    simpa only [st] using congrArg S H
  have t_central (X : Mat) : T h * X - X * T h = 0 ↔ X ∈ levi := by
    have H : T (h * S X - S X * h) = T h * X - X * T h := by
      rw [t_sub, t_mul h (S X), t_mul (S X) h, ts]
    rw [← H, ← t_zero]
    constructor
    · intro hX
      have hSX := t_inj hX
      change S X ∈ {A : Mat | h * A - A * h = 0} at hSX
      rw [hc] at hSX
      obtain ⟨Y, hY, hXY⟩ := hSX
      change S X = S Y at hXY
      have : X = Y := by simpa only [ts] using congrArg T hXY
      exact this ▸ hY
    · intro hX
      have hSX : S X ∈ {A : Mat | h * A - A * h = 0} := by
        rw [hc]
        exact ⟨X, hX, rfl⟩
      exact congrArg T hSX
  have he' : T h * T e - T e * T h = 2 • T e := by
    simpa only [t_mul, t_sub, two_smul, t_add] using congrArg T he
  have hf' : T h * T f - T f * T h = -(2 • T f) := by
    simpa only [t_mul, t_sub, two_smul, t_add, t_neg] using congrArg T hf
  have hef' : T e * T f - T f * T e = T h := by
    simpa only [t_mul, t_sub] using congrArg T hef
  have hz := diagonal_zero _ _ (T e) (T f) (T h) (diagonal_shape (T h) t_central) he' hf' hef'
  let X : Mat := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  have hX : X ∈ levi := (t_central X).mp (by simp [hz])
  simp [X, levi] at hX
