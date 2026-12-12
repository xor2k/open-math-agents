import OMAStatements.S_mo_89075
import Mathlib

open OMA.S_mo_89075
open Matrix
open scoped Matrix

namespace OMA.Mo89075

private abbrev ringOf {R : Type} (r : CommRingData R) : CommRing R :=
  letI : Zero R := ⟨r.zero⟩
  letI : One R := ⟨r.one⟩
  letI : Add R := ⟨r.add⟩
  letI : Mul R := ⟨r.mul⟩
  letI : Neg R := ⟨r.neg⟩
  CommRing.ofMinimalAxioms r.add_assoc r.zero_add r.add_left_neg
    r.mul_assoc r.mul_comm r.one_mul r.left_distrib

private def data (R : Type) [CommRing R] : CommRingData R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

private theorem eq_data {R : Type} (r : CommRingData R) :
    letI := ringOf r
    data R = r := by
  cases r
  rfl

variable {R : Type} [CommRing R]

private abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R
private abbrev J : M R := J4 (data R)

private theorem sum_eq (f : Fin 4 → R) :
    sum4 (data R) f = ∑ i, f i := by
  simp [sum4, data, Fin.sum_univ_succ, add_assoc]

private theorem mul_eq (A B : M R) : mat4Mul (data R) A B = A * B := by
  ext i j
  exact sum_eq _

private theorem tr_eq (A : M R) : mat4Trace (data R) A = A.trace := sum_eq _

private theorem id_eq : mat4Id (data R) = (1 : M R) := by
  ext i j
  simp [mat4Id, data, Matrix.one_apply]

private theorem j_sq : (J : M R) * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data]

private theorem sp (A : M R) :
    InSp4 (data R) A ↔ Aᵀ * J = -(J * A) := by
  change (mat4Mul (data R) Aᵀ J = -(mat4Mul (data R) J A)) ↔ _
  rw [mul_eq, mul_eq]
  rfl

private theorem mp (A : M R) :
    InM5 (data R) A ↔ A.trace = 0 ∧ Aᵀ * J = J * A := by
  change (mat4Trace (data R) A = 0 ∧ mat4Mul (data R) Aᵀ J = mat4Mul (data R) J A) ↔ _
  rw [tr_eq, mul_eq, mul_eq]
  rfl

private theorem sl (A : M R) : InSl4 (data R) A ↔ A.trace = 0 := by
  simp only [InSl4, tr_eq]
  rfl

private theorem two_cancel (u : R) (hu : (1 + 1) * u = 1) {a b : R}
    (h : a + a = b + b) : a = b := by
  calc
    a = u * (a + a) := by linear_combination -a * hu
    _ = u * (b + b) := by rw [h]
    _ = b := by linear_combination b * hu

private theorem sp_make (c : Fin 10 → R) :
    InSp4 (data R) (sp4OfCoords (data R) c) := by
  let A : M R := sp4OfCoords (data R) c
  apply (sp A).mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply, Matrix.neg_apply]
  all_goals simp [J4, data, A, sp4OfCoords]

private theorem mp_make (c : Fin 5 → R) :
    InM5 (data R) (m5OfCoords (data R) c) := by
  let A : M R := m5OfCoords (data R) c
  apply (mp A).mpr
  constructor
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, data, A, m5OfCoords]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply]
    all_goals simp [J4, data, A, m5OfCoords]

private theorem sp_coords (A : M R) (h : InSp4 (data R) A) :
    ∃ c : Fin 10 → R, sp4OfCoords (data R) c = A := by
  rw [sp] at h
  refine ⟨![A 0 0, A 1 1, A 0 1, A 0 2, A 0 3, A 1 0, A 1 2, A 2 0, A 2 1, A 3 0], ?_⟩
  have H (i j : Fin 4) := congrArg (fun B : M R => B i j) h
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  · have e := H 3 2
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e
    simp [sp4OfCoords, data]
    first | linear_combination e | linear_combination -e
  · have e := H 2 1
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e
    simp [sp4OfCoords, data]
    first | linear_combination e | linear_combination -e
  · have e := H 3 1
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e
    simp [sp4OfCoords, data]
    first | linear_combination e | linear_combination -e
  · have e := H 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e
    simp [sp4OfCoords, data]
    first | linear_combination e | linear_combination -e
  · have e := H 2 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e
    simp [sp4OfCoords, data]
    first | linear_combination e | linear_combination -e
  · have e := H 3 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e
    simp [sp4OfCoords, data]
    first | linear_combination e | linear_combination -e

private theorem mp_coords (u : R) (hu : (1 + 1) * u = 1) (A : M R)
    (h : InM5 (data R) A) : ∃ c : Fin 5 → R, m5OfCoords (data R) c = A := by
  obtain ⟨ht, h⟩ := (mp A).mp h
  have H (i j : Fin 4) := congrArg (fun B : M R => B i j) h
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] at ht
  have e03 := H 3 3
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e03
  have e12 := H 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e12
  have e13 := H 3 2
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e13
  have e21 := H 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e21
  have e22 := H 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e22
  have e23 := H 3 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e23
  have e30 := H 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e30
  have e31 := H 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e31
  have e32 := H 2 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e32
  have e33 := H 3 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J4, data] at e33
  have hd : A 1 1 = -A 0 0 := by
    apply two_cancel u hu
    linear_combination ht - e22 - e33
  refine ⟨![A 0 0, A 0 1, A 0 2, A 1 0, A 2 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals simp [m5OfCoords, data]
  · apply two_cancel u hu
    linear_combination -e03
  · exact hd.symm
  · apply two_cancel u hu
    linear_combination -e12
  · exact e13.symm
  · apply two_cancel u hu
    linear_combination e21
  · exact (e22.trans hd).symm
  · exact e23.symm
  · apply two_cancel u hu
    linear_combination e30
  · linear_combination e31
  · exact e32.symm
  · exact e33.symm

private theorem sp_inj (c d : Fin 10 → R) (h : sp4OfCoords (data R) c = sp4OfCoords (data R) d) :
    c = d := by
  funext i
  fin_cases i
  · exact congrFun (congrFun h (0 : Fin 4)) (0 : Fin 4)
  · exact congrFun (congrFun h (1 : Fin 4)) (1 : Fin 4)
  · exact congrFun (congrFun h (0 : Fin 4)) (1 : Fin 4)
  · exact congrFun (congrFun h (0 : Fin 4)) (2 : Fin 4)
  · exact congrFun (congrFun h (0 : Fin 4)) (3 : Fin 4)
  · exact congrFun (congrFun h (1 : Fin 4)) (0 : Fin 4)
  · exact congrFun (congrFun h (1 : Fin 4)) (2 : Fin 4)
  · exact congrFun (congrFun h (2 : Fin 4)) (0 : Fin 4)
  · exact congrFun (congrFun h (2 : Fin 4)) (1 : Fin 4)
  · exact congrFun (congrFun h (3 : Fin 4)) (0 : Fin 4)

private theorem mp_inj (c d : Fin 5 → R) (h : m5OfCoords (data R) c = m5OfCoords (data R) d) :
    c = d := by
  funext i
  fin_cases i
  · exact congrFun (congrFun h (0 : Fin 4)) (0 : Fin 4)
  · exact congrFun (congrFun h (0 : Fin 4)) (1 : Fin 4)
  · exact congrFun (congrFun h (0 : Fin 4)) (2 : Fin 4)
  · exact congrFun (congrFun h (1 : Fin 4)) (0 : Fin 4)
  · exact congrFun (congrFun h (2 : Fin 4)) (0 : Fin 4)

private theorem j_trans : (J : M R)ᵀ = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, data]

private def adj (A : M R) : M R := -(J * Aᵀ * J)

private theorem j_adj (A : M R) : J * adj A = Aᵀ * J := by
  simp only [adj, mul_neg]
  rw [← mul_assoc J (J * Aᵀ), ← mul_assoc J J, j_sq]
  simp

private theorem j_inj {A B : M R} (h : J * A = J * B) : A = B := by
  have e := congrArg (fun C : M R => J * C) h
  simpa only [← mul_assoc, j_sq, neg_mul, one_mul, neg_inj] using e

private theorem adj_adj (A : M R) : adj (adj A) = A := by
  simp only [adj, transpose_neg, transpose_mul, j_trans, transpose_transpose,
    neg_mul, mul_neg, neg_neg]
  rw [← mul_assoc J J, j_sq]
  simp only [neg_mul, one_mul, neg_neg]
  rw [mul_assoc, j_sq]
  simp

private theorem adj_trace (A : M R) : (adj A).trace = A.trace := by
  rw [adj, trace_neg, trace_mul_comm (J * Aᵀ) J, ← mul_assoc, j_sq]
  simp

private theorem sp_adj (A : M R) : InSp4 (data R) A ↔ adj A = -A := by
  rw [sp, ← j_adj, ← mul_neg]
  exact ⟨j_inj, fun h => congrArg (fun B : M R => J * B) h⟩

private theorem mp_adj (A : M R) :
    InM5 (data R) A ↔ A.trace = 0 ∧ adj A = A := by
  rw [mp, ← j_adj]
  exact and_congr_right (fun _ => ⟨j_inj, fun h => congrArg (fun B : M R => J * B) h⟩)

private theorem adj_add (A B : M R) : adj (A + B) = adj A + adj B := by
  simp only [adj, transpose_add, mul_add, add_mul, neg_add]

private theorem adj_sub (A B : M R) : adj (A - B) = adj A - adj B := by
  simp only [adj, transpose_sub, mul_sub, sub_mul, neg_sub]
  abel

private theorem adj_smul (u : R) (A : M R) : adj (u • A) = u • adj A := by
  simp [adj, Matrix.mul_smul, Matrix.smul_mul]

private theorem square_sym (A : M R) (h : InSp4 (data R) A) :
    (A * A)ᵀ * J = J * (A * A) := by
  have h := (sp A).mp h
  rw [transpose_mul, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]

private theorem br_eq (A B : M R) :
    mat4Bracket (data R) A B = (A * B - B * A : M R) := by
  let C : M R := mat4Mul (data R) A B
  let D : M R := mat4Mul (data R) B A
  rw [sub_eq_add_neg]
  change C + -D = _
  rw [show C = A * B from mul_eq A B, show D = B * A from mul_eq B A]

private theorem bracket_mem (A B : M R) (ha : InSp4 (data R) A)
    (hb : InM5 (data R) B) : InM5 (data R) (mat4Bracket (data R) A B) := by
  rw [br_eq A B]
  apply (mp (A * B - B * A)).mpr
  have ha := (sp A).mp ha
  have hb := ((mp B).mp hb).2
  constructor
  · rw [trace_sub, trace_mul_comm A B, sub_self]
  · simp only [transpose_sub, transpose_mul, sub_mul, mul_sub]
    rw [mul_assoc, ha, mul_neg, ← mul_assoc, hb, mul_assoc]
    rw [mul_assoc Aᵀ, hb, ← mul_assoc Aᵀ J B, ha, neg_mul, mul_assoc J A B]
    abel

private theorem decompose (u : R) (hu : (1 + 1) * u = 1) (X : M R)
    (hx : InSl4 (data R) X) :
    ∃ A B : M R, InSp4 (data R) A ∧ InM5 (data R) B ∧ X = mat4Add (data R) A B ∧
      ∀ A' B' : M R, InSp4 (data R) A' → InM5 (data R) B' →
        X = mat4Add (data R) A' B' → A' = A ∧ B' = B := by
  refine ⟨u • (X - adj X), u • (X + adj X), ?_, ?_, ?_, ?_⟩
  · apply (sp_adj _).mpr
    rw [adj_smul, adj_sub, adj_adj, ← smul_neg, neg_sub]
  · apply (mp_adj _).mpr
    constructor
    · rw [trace_smul, trace_add, adj_trace, (sl X).mp hx]
      simp
    · rw [adj_smul, adj_add, adj_adj, add_comm]
  · change X = u • (X - adj X) + u • (X + adj X)
    ext i j
    change X i j = u * (X i j - adj X i j) + u * (X i j + adj X i j)
    linear_combination -(X i j) * hu
  · intro A B ha hb e
    change X = A + B at e
    have ea := (sp_adj A).mp ha
    have eb := ((mp_adj B).mp hb).2
    rw [e, adj_add, ea, eb]
    constructor <;> ext i j
    · change A i j = u * ((A i j + B i j) - (-A i j + B i j))
      linear_combination -(A i j) * hu
    · change B i j = u * ((A i j + B i j) + (-A i j + B i j))
      linear_combination -(B i j) * hu

private def diagM (c : R) : M R :=
  m5OfCoords (data R) (fun i => if i.val = 0 then c else 0)

private theorem levi_prime_alpha : InLeviPrime (data R) (alphaPrime (data R)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e : sp4OfCoords (data R) (![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → R) =
      alphaPrime (data R) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [sp4OfCoords, alphaPrime, alphaLevi, data]
  exact e ▸ sp_make _

private theorem levi_alpha : InLevi (data R) (alphaLevi (data R)) := by
  have e : sp4OfCoords (data R) (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 10 → R) =
      alphaLevi (data R) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [sp4OfCoords, alphaPrime, alphaLevi, data]
  refine ⟨e ▸ sp_make _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem comm_entry (X B : M R) (h : mat4Bracket (data R) X B = mat4Zero (data R))
    (i j : Fin 4) : (X * B) i j = (B * X) i j := by
  rw [br_eq X B] at h
  exact sub_eq_zero.mp (congrArg (fun A : M R => A i j) h)

private theorem prime_fixed (u : R) (hu : (1 + 1) * u = 1) (B : M R)
    (hb : InM5 (data R) B) :
    (∀ X : M R, InLeviPrime (data R) X → mat4Bracket (data R) X B = mat4Zero (data R)) ↔
      ∃ c : R, B = diagM c := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := mp_coords u hu B hb
    let B : M R := m5OfCoords (data R) c
    let X : M R := alphaPrime (data R)
    have hh := h X levi_prime_alpha
    have e1 := comm_entry X B hh 0 1
    have e2 := comm_entry X B hh 0 2
    have e3 := comm_entry X B hh 1 0
    have e4 := comm_entry X B hh 2 0
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] at e1 e2 e3 e4
    simp [X, B, alphaPrime, m5OfCoords, data] at e1 e2 e3 e4
    refine ⟨c 0, congrArg (m5OfCoords (data R)) ?_⟩
    funext i
    fin_cases i <;> simp [e1, e2, ← e3, ← e4]
  · rintro ⟨c, rfl⟩ X ⟨hx, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨d, rfl⟩ := sp_coords X hx
    change d 2 = 0 at h1
    change d 3 = 0 at h2
    change d 4 = 0 at h3
    change d 5 = 0 at h4
    change d 7 = 0 at h5
    change d 9 = 0 at h6
    let X : M R := sp4OfCoords (data R) d
    let B : M R := diagM c
    change mat4Bracket (data R) X B = _
    rw [br_eq X B]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    all_goals simp [X, B, diagM, sp4OfCoords, m5OfCoords, mat4Zero, data,
      h1, h2, h3, h4, h5, h6, mul_comm]

private theorem levi_fixed (u : R) (hu : (1 + 1) * u = 1) (B : M R) (hb : InM5 (data R) B)
    (h : ∀ X : M R, InLevi (data R) X → mat4Bracket (data R) X B = mat4Zero (data R)) :
    B = mat4Zero (data R) := by
  obtain ⟨c, rfl⟩ := mp_coords u hu B hb
  let B : M R := m5OfCoords (data R) c
  let X : M R := alphaLevi (data R)
  let Y : M R := sp4OfCoords (data R) ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  let Z : M R := sp4OfCoords (data R) ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  have hy : InLevi (data R) Y := ⟨sp_make _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hz : InLevi (data R) Z := ⟨sp_make _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e0 := comm_entry Y B (h Y hy) 0 1
  have e1 := comm_entry Z B (h Z hz) 0 0
  have e2 := comm_entry X B (h X levi_alpha) 0 2
  have e3 := comm_entry Y B (h Y hy) 0 0
  have e4 := comm_entry X B (h X levi_alpha) 2 0
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] at e0 e1 e2 e3 e4
  simp [X, Y, Z, B, alphaLevi, sp4OfCoords, m5OfCoords, data] at e0 e1 e2 e3 e4
  have h0 : c 0 = 0 := by
    apply two_cancel u hu
    linear_combination -e0
  have h2 : c 2 = 0 := by
    apply two_cancel u hu
    linear_combination e2
  have h4 : c 4 = 0 := by
    apply two_cancel u hu
    linear_combination -e4
  funext i j
  fin_cases i <;> fin_cases j <;> simp [m5OfCoords, mat4Zero, data, h0, ← e1, h2, e3, h4]

private def jw (w : Fin 4 → R) : Fin 4 → R := ![w 3, w 2, -w 1, -w 0]

private abbrev rank (v w : Fin 4 → R) : M R := rankOneMat (data R) v w
private abbrev pair (v w : Fin 4 → R) : R := sympPair (data R) v w

private theorem jw_eq (w : Fin 4 → R) (i : Fin 4) :
    sum4 (data R) (fun j => (data R).mul (J i j) (w j)) = jw w i := by
  fin_cases i <;> simp [sum4, J4, data, jw]

private theorem rank_apply' (v w : Fin 4 → R) (i j : Fin 4) :
    rank v w i j = v i * jw w j := by
  change v i * sum4 (data R) (fun k => (data R).mul (J j k) (w k)) = _
  rw [jw_eq]

private theorem pair_eq (v w : Fin 4 → R) :
    pair v w = ∑ i, v i * jw w i := by
  unfold pair sympPair
  rw [sum_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (jw_eq w i)

private theorem pair_skew (v w : Fin 4 → R) : pair v w = -pair w v := by
  simp [pair_eq, Fin.sum_univ_succ, jw]
  ring

private theorem rank_trace (v w : Fin 4 → R) : (rank v w).trace = pair v w := by
  simp [Matrix.trace, Matrix.diag, rank_apply', pair_eq]

private theorem rank_mul (v w x y : Fin 4 → R) (h : pair x w = 0) :
    rank v w * rank x y = 0 := by
  rw [pair_eq] at h
  ext i j
  simp only [Matrix.mul_apply, rank_apply', Matrix.zero_apply]
  calc
    _ = v i * (∑ k, x k * jw w k) * jw y j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [h, mul_zero, zero_mul]

private theorem rank_trans (v w : Fin 4 → R) : (rank v w)ᵀ * J = -(J * rank w v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.transpose_apply, Matrix.neg_apply, rank_apply'] <;>
    simp [J4, data, jw] <;> ring

private theorem cover (u : R) (hu : (1 + 1) * u = 1) (v w : Fin 4 → R)
    (h : pair v w = 0) :
    InSl4 (data R) (rank v w) ∧ mat4Mul (data R) (rank v w) (rank v w) = mat4Zero (data R) ∧
    InSp4 (data R) (coverProjSp4 (data R) u v w) ∧ InM5 (data R) (coverProjM5 (data R) u v w) ∧
    rank v w = mat4Add (data R) (coverProjSp4 (data R) u v w) (coverProjM5 (data R) u v w) ∧
    mat4Mul (data R) (coverProjSp4 (data R) u v w) (coverProjSp4 (data R) u v w) = mat4Zero (data R) ∧
    coverProjSp4 (data R) u w v = coverProjSp4 (data R) u v w ∧
    coverProjM5 (data R) u w v = mat4Neg (data R) (coverProjM5 (data R) u v w) := by
  let V : M R := rank v w
  let W : M R := rank w v
  let A : M R := u • (V + W)
  let B : M R := u • (V - W)
  have he : coverProjM5 (data R) u v w = B := by
    funext i j
    change u * (V i j + -W i j) = u * (V i j - W i j)
    rw [sub_eq_add_neg]
  have hf : coverProjM5 (data R) u w v = u • (W - V) := by
    funext i j
    change u * (W i j + -V i j) = u * (W i j - V i j)
    rw [sub_eq_add_neg]
  have hv : pair v v = 0 := by simp [pair_eq, Fin.sum_univ_succ, jw]; ring
  have hw : pair w w = 0 := by simp [pair_eq, Fin.sum_univ_succ, jw]; ring
  have hs : pair w v = 0 := by rw [pair_skew w v, h, neg_zero]
  have hVV : V * V = 0 := rank_mul v w v w h
  have hWW : W * W = 0 := rank_mul w v w v hs
  have hVW : V * W = 0 := rank_mul v w w v hw
  have hWV : W * V = 0 := rank_mul w v v w hv
  rw [hf, he]
  change InSl4 (data R) V ∧ mat4Mul (data R) V V = 0 ∧
    InSp4 (data R) A ∧ InM5 (data R) B ∧ V = A + B ∧
    mat4Mul (data R) A A = 0 ∧ u • (W + V) = A ∧ u • (W - V) = -B
  refine ⟨(sl V).mpr (rank_trace v w |>.trans h), (mul_eq V V).trans hVV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (sp A).mpr
    simp only [A, transpose_smul, transpose_add, Matrix.smul_mul, add_mul, Matrix.mul_smul, mul_add]
    rw [rank_trans v w, rank_trans w v, ← neg_add, add_comm, smul_neg]
  · apply (mp B).mpr
    constructor
    · simp [B, trace_smul, trace_sub, V, W, rank_trace, h, hs]
    · simp only [B, transpose_smul, transpose_sub, Matrix.smul_mul, sub_mul, Matrix.mul_smul, mul_sub]
      rw [rank_trans v w, rank_trans w v, neg_sub_neg]
  · ext i j
    change V i j = u * (V i j + W i j) + u * (V i j - W i j)
    linear_combination -(V i j) * hu
  · rw [mul_eq A A]
    simp [A, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, hVV, hVW, hWV, hWW] <;> rfl
  · exact congrArg (u • ·) (add_comm W V)
  · change u • (W - V) = -(u • (V - W))
    rw [← smul_neg, neg_sub]

private theorem cover_witness (u : R) (hu : (1 + 1) * u = 1) (h : (1 : R) ≠ 0) :
    ∃ v w : Fin 4 → R, pair v w = 0 ∧
      coverProjSp4 (data R) u v w ≠ mat4Zero (data R) ∧
      coverProjM5 (data R) u v w ≠ mat4Zero (data R) ∧
      rank v w ≠ rank w v ∧ coverProjSp4 (data R) u w v = coverProjSp4 (data R) u v w := by
  let v : Fin 4 → R := ![1, 0, 0, 0]
  let w : Fin 4 → R := ![0, 1, 0, 0]
  have hp : pair v w = 0 := by simp [pair_eq, Fin.sum_univ_succ, jw, v, w]
  have hu' : u ≠ 0 := by
    intro e
    apply h
    simpa [e] using hu.symm
  refine ⟨v, w, hp, ?_, ?_, ?_, (cover u hu v w hp).2.2.2.2.2.2.1⟩
  · intro e
    apply hu'
    have he := congrFun (congrFun e (0 : Fin 4)) (2 : Fin 4)
    change u * (rank v w 0 2 + rank w v 0 2) = 0 at he
    simpa [rank_apply', jw, v, w] using he
  · intro e
    apply hu'
    have he := congrFun (congrFun e (0 : Fin 4)) (2 : Fin 4)
    change u * (rank v w 0 2 + -rank w v 0 2) = 0 at he
    simpa [rank_apply', jw, v, w] using he
  · intro e
    apply h
    have he := congrFun (congrFun e (0 : Fin 4)) (2 : Fin 4)
    simpa [rank_apply', jw, v, w] using he

private theorem semisimple (t : R) (g k : M R) (h : IsSp4Group (data R) g k) :
    let X := mat4Mul (data R) (mat4Mul (data R) g (mat4Smul (data R) t (alphaPrime (data R)))) k
    InSp4 (data R) X ∧
    mat4Mul (data R) (mat4Mul (data R) X X) X = mat4Smul (data R) (t * t) X ∧
    mat4Trace (data R) (mat4Mul (data R) X X) = (1 + 1) * (t * t) := by
  let D : M R := t • (alphaPrime (data R) : M R)
  have hgk : g * k = 1 := by
    exact (mul_eq g k).symm.trans (h.1.trans id_eq)
  have hkg : k * g = 1 := by
    exact (mul_eq k g).symm.trans (h.2.1.trans id_eq)
  have hg : (gᵀ * J) * g = J := by
    exact ((mul_eq (gᵀ * J) g)).symm.trans
      ((congrArg (fun A : M R => mat4Mul (data R) A g) (mul_eq gᵀ J).symm).trans h.2.2)
  have hj : gᵀ * J = J * k := by
    calc
      gᵀ * J = ((gᵀ * J) * g) * k := by rw [mul_assoc, hgk, mul_one]
      _ = J * k := by rw [hg]
  have hk : kᵀ * J = J * g := by
    calc
      kᵀ * J = kᵀ * ((gᵀ * J) * g) := by rw [hg]
      _ = (g * k)ᵀ * J * g := by rw [transpose_mul]; simp only [mul_assoc]
      _ = J * g := by simp [hgk]
  have hd : Dᵀ * J = -(J * D) := by
    let P : M R := alphaPrime (data R)
    have e := (sp P).mp levi_prime_alpha.1
    change (t • P)ᵀ * J = -(J * (t • P))
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, e, smul_neg]
  have hcube : D * D * D = (t * t) • D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.smul_apply]
    all_goals simp [D, Matrix.smul_apply, alphaPrime, data] <;> ring
  have ht : (D * D).trace = (1 + 1) * (t * t) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [D, Matrix.smul_apply, alphaPrime, data]
    ring
  have conj_mul (A B : M R) : (g * A * k) * (g * B * k) = g * (A * B) * k := by
    calc
      _ = g * A * (k * g) * B * k := by simp only [mul_assoc]
      _ = _ := by simp only [hkg, mul_one, mul_assoc]
  let X : M R := mat4Mul (data R) (mat4Mul (data R) g D) k
  change InSp4 (data R) X ∧ _ ∧ _
  have hx : X = g * D * k :=
    (mul_eq (mat4Mul (data R) g D) k).trans (congrArg (fun A : M R => A * k) (mul_eq g D))
  change InSp4 (data R) X ∧ mat4Mul (data R) (mat4Mul (data R) X X) X = (t * t) • X ∧
    mat4Trace (data R) (mat4Mul (data R) X X) = _
  rw [mul_eq (mat4Mul (data R) X X) X, tr_eq (mat4Mul (data R) X X), mul_eq X X, hx]
  refine ⟨(sp _).mpr ?_, ?_, ?_⟩
  · calc
      (g * D * k)ᵀ * J = kᵀ * (Dᵀ * (gᵀ * J)) := by simp only [transpose_mul, mul_assoc]
      _ = -(kᵀ * J * D * k) := by
        rw [hj, ← mul_assoc Dᵀ J k, hd]
        simp only [neg_mul, mul_neg, mul_assoc]
      _ = -(J * (g * D * k)) := by rw [hk]; simp only [mul_assoc]
  · rw [conj_mul, conj_mul, hcube, Matrix.mul_smul, Matrix.smul_mul]
  · rw [conj_mul, trace_mul_comm (g * (D * D)), ← mul_assoc, hkg, one_mul, ht]

private theorem semisimple_nonzero (u : R) (hu : (1 + 1) * u = 1) (t : R) (ht : t * t ≠ 0) :
    let X := mat4Smul (data R) t (alphaPrime (data R))
    mat4Sub (data R) (mat4Smul (data R) ((1 + 1) * (1 + 1)) (mat4Mul (data R) X X))
      (mat4Smul (data R) (mat4Trace (data R) (mat4Mul (data R) X X)) (mat4Id (data R))) ≠
        mat4Zero (data R) := by
  dsimp only
  intro e
  have h := congrFun (congrFun e (1 : Fin 4)) (1 : Fin 4)
  simp [mat4Sub, CommRingData.sub, mat4Smul, mat4Mul, mat4Trace, sum4, alphaPrime,
    mat4Zero, mat4Id, data] at h
  apply ht
  apply two_cancel u hu
  linear_combination -h

private def dualData : CommRingData (DualNum R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.du + y.du⟩
  neg x := ⟨-x.re, -x.du⟩
  mul x y := ⟨x.re * y.re, x.re * y.du + x.du * y.re⟩
  add_assoc a b c := congrArg₂ DualNum.mk (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm a b := congrArg₂ DualNum.mk (add_comm _ _) (add_comm _ _)
  zero_add a := by cases a; simp [zero_add]
  add_left_neg a := by simp [neg_add_cancel]
  mul_assoc a b c := by apply congrArg₂ DualNum.mk <;> ring
  mul_comm a b := by apply congrArg₂ DualNum.mk <;> ring
  one_mul a := by cases a; simp
  left_distrib a b c := by apply congrArg₂ DualNum.mk <;> ring

private theorem dualData_ok :
    IsDualRing (data R) (dualData : CommRingData (DualNum R)) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem dual_witness (dr : CommRingData (DualNum R)) (hdr : IsDualRing (data R) dr)
    (hn : (1 : R) ≠ 0) :
    ∃ X : Mat4 (DualNum R), InSp4 dr X ∧
      mat4Mul dr (mat4Mul dr X X) X = mat4Zero dr ∧ mat4Trace dr (mat4Mul dr X X) = dr.zero ∧
      InM5 dr (mat4Mul dr X X) ∧ mat4Mul dr X X ≠ mat4Zero dr ∧
      mat4Mul dr (mat4Mul dr X X) (mat4Mul dr X X) = mat4Zero dr := by
  obtain ⟨hz, ho, ha, hn', hm⟩ := hdr
  let X : Mat4 (DualNum R) := fun i j =>
    match i.val, j.val with
    | 0, 3 => ⟨1, 0⟩
    | 1, 0 => ⟨0, 1⟩
    | 3, 2 => ⟨0, -1⟩
    | _, _ => ⟨0, 0⟩
  let S : Mat4 (DualNum R) := fun i j =>
    match i.val, j.val with
    | 0, 2 => ⟨0, -1⟩
    | 1, 3 => ⟨0, 1⟩
    | _, _ => ⟨0, 0⟩
  have sq : mat4Mul dr X X = S := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, X, S, hm, ha, data]
  refine ⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold InSp4
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat4Mul, mat4Trans, mat4Neg, sum4, J4, X, hz, ho, ha, hn', hm, data]
  · rw [sq]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Zero, sum4, X, S, hz, ha, hm, data]
  · rw [sq]
    simp [mat4Trace, sum4, S, hz, ha, data]
  · rw [sq]
    refine ⟨?_, ?_⟩
    · simp [InSl4, mat4Trace, sum4, S, hz, ha, data]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat4Mul, mat4Trans, sum4, J4, S, hz, ho, ha, hn', hm, data]
  · rw [sq]
    intro e
    apply hn
    have h := congrArg (fun A : Mat4 (DualNum R) => (A 1 3).du) e
    simpa [S, mat4Zero, hz, data] using h
  · rw [sq]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, mat4Zero, sum4, S, hz, ha, hm, data]

end OMA.Mo89075

open OMA.Mo89075 in
theorem OMA.solution : type_of% @OMA.S_mo_89075.main := by
  intro R r u hu
  letI : CommRing R := ringOf r
  have hr : r = data R := (eq_data r).symm
  rw [hr] at hu ⊢
  change (1 + 1) * u = 1 at hu
  refine ⟨?_, sp_make, sp_coords, sp_inj, mp_make, mp_coords u hu, mp_inj, bracket_mem, ?_,
    decompose u hu, ⟨levi_prime_alpha, levi_alpha⟩, prime_fixed u hu, levi_fixed u hu, cover u hu,
    cover_witness u hu, semisimple, semisimple_nonzero u hu, ⟨⟨dualData, dualData_ok⟩, dual_witness⟩⟩
  · intro X h
    obtain ⟨c, rfl⟩ := sp_coords X h
    apply (sl _).mpr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, sp4OfCoords, data]
  · intro A h
    change mat4Mul (data R) ((mat4Mul (data R) A A : M R)ᵀ) (J : M R) =
      mat4Mul (data R) (J : M R) (mat4Mul (data R) A A)
    rw [mul_eq (mat4Mul (data R) A A : M R)ᵀ J,
      mul_eq J (mat4Mul (data R) A A), mul_eq A A]
    exact square_sym A h
