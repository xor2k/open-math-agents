import OMAStatements.S_mo_431086
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.Basic

open OMA.S_mo_431086

namespace JetProof

lemma solve {R : Type} [CommRing R] {n i : R} (h : n * i = 1) (a x : R) :
    a + n * x = 0 ↔ x = i * (-a) := by
  constructor
  · intro hx
    have e : n * x = -a := by
      rw [← zero_add (n * x), ← neg_add_cancel a, add_assoc, hx, add_zero]
    rw [← e, ← mul_assoc, mul_comm i n, h, one_mul]
  · rintro rfl
    rw [← mul_assoc, h, one_mul, add_neg_cancel]

variable {V : Type} [AddCommGroup V]

lemma jac (F : NonCommFGL3 V) (x y z : V) :
    fglBracket F (fglBracket F x y) z +
    fglBracket F (fglBracket F y z) x +
    fglBracket F (fglBracket F z x) y = 0 := by
  have left (a b c : V) : F.B (a - b) c = F.B a c - F.B b c := by
    rw [eq_sub_iff_add_eq, ← F.B_add_left, sub_add_cancel]
  have right (a b c : V) : F.B a (b - c) = F.B a b - F.B a c := by
    rw [eq_sub_iff_add_eq, ← F.B_add_right, sub_add_cancel]
  let D := fun a b c => F.B (F.B a b) c - F.B a (F.B b c)
  calc
    _ = D x y z - D y x z + (D y z x - D z y x) + (D z x y - D x z y) := by
      simp only [D, fglBracket, left, right]
      abel
    _ = 0 := by
      simp only [D, F.assoc_111]
      rw [F.P21_symm x y z, F.P21_symm y z x, F.P21_symm z x y,
        F.P12_symm x y z, F.P12_symm y z x, F.P12_symm z x y]
      abel

variable {R : Type} [CommRing R] [Module R V]

lemma third {t : R} (ht : 3 * t = 1) (a b c : V) (h : a + b + c = 0) :
    t • ((a + -c) - (c + -b)) = a + b := by
  have e : (a + -c) - (c + -b) = (3 : R) • (a + b) := by
    have hc : c = -(a + b) := by
      rw [← zero_add c, ← neg_add_cancel (a + b), add_assoc, h, add_zero]
    rw [hc, show (3 : R) = 2 + 1 by norm_num, add_smul, two_smul R, one_smul]
    abel
  rw [e, smul_smul, mul_comm, ht, one_smul]

lemma bch {s t : R} (hs : 2 * s = 1) (ht : 3 * t = 1) (A : LieAlg R V) :
    ∃ F : NonCommFGL3 V,
      (∀ x y, fglBracket F x y = A.bracket x y) ∧
      ((∀ x y, A.bracket x y = 0) →
        (∀ x y, F.B x y = 0) ∧
        (∀ x y z, F.P21 x y z = 0) ∧
        (∀ x y z, F.P12 x y z = 0)) := by
  have skew (x y : V) : A.bracket y x = -A.bracket x y := by
    have h := A.alt (x + y)
    rw [A.add_left, A.add_right, A.add_right, A.alt, A.alt, zero_add, add_zero] at h
    rw [← zero_add (A.bracket y x), ← neg_add_cancel (A.bracket x y), add_assoc, h, add_zero]
  let T := fun x y z => A.bracket (A.bracket x y) z
  have flip (x y z : V) : T y x z = -T x y z := by
    unfold T
    rw [skew x y, ← neg_one_smul R (A.bracket x y), A.smul_left, neg_one_smul]
  refine ⟨{
    B := fun x y => s • A.bracket x y
    B_add_left := by intros; rw [A.add_left, smul_add]
    B_add_right := by intros; rw [A.add_right, smul_add]
    P21 := fun x y z => s • s • t • (T z x y + T z y x)
    P21_symm := by intros; rw [add_comm]
    P12 := fun x y z => s • s • t • (T x y z + T x z y)
    P12_symm := by intros; rw [add_comm]
    assoc_111 := ?_ }, ?_, ?_⟩
  · intro x y z
    rw [A.smul_left, A.smul_right, skew (A.bracket y z) x, flip z x y, flip y z x]
    simp only [← smul_sub, sub_neg_eq_add]
    exact congrArg (fun w : V => s • s • w) (third ht _ _ _ (A.jacobi x y z)).symm
  · intro x y
    change s • A.bracket x y - s • A.bracket y x = _
    rw [skew x y, ← smul_sub, sub_neg_eq_add, ← two_smul R, smul_smul,
      mul_comm, hs, one_smul]
  · intro h
    simp [T, h]

end JetProof

theorem OMA.solution : type_of% @OMA.S_mo_431086.main := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rintro R _ ⟨s, hs⟩ ⟨t, ht⟩ F
    let x := s * (-(1 * F.a))
    let y := t * (-(1 * F.b + 2 * F.a * x))
    refine ⟨x, y, ⟨⟨1, one_mul _⟩, (JetProof.solve hs _ _).mpr rfl,
      (JetProof.solve ht _ _).mpr rfl⟩, ?_⟩
    rintro u v ⟨_, hu, hv⟩
    have e : u = x := (JetProof.solve hs _ _).mp hu
    rw [e] at hv
    exact ⟨e, (JetProof.solve ht _ _).mp hv⟩
  · decide
  · rintro ⟨u, a, b, ⟨v, h⟩, e, _⟩
    change u * 1 + (2 : F2) * a = 0 at e
    rw [mul_one, show (2 : F2) = 0 by rfl, zero_mul, add_zero] at e
    rw [e, zero_mul] at h
    exact (by decide : (0 : F2) ≠ 1) h
  · decide
  · rintro ⟨u, a, b, ⟨v, h⟩, _, e⟩
    change u * 1 + (2 : F3) * 0 * a + 3 * b = 0 at e
    rw [mul_one, mul_zero, zero_mul, add_zero, show (3 : F3) = 0 by rfl,
      zero_mul, add_zero] at e
    rw [e, zero_mul] at h
    exact (by decide : (0 : F3) ≠ 1) h
  · intro V _ F
    refine ⟨?_, ?_, ?_, ?_, JetProof.jac F, ?_⟩
    · intros
      simp only [fglBracket, F.B_add_left, F.B_add_right]
      abel
    · intros
      simp only [fglBracket, F.B_add_left, F.B_add_right]
      abel
    · intro x
      exact sub_self _
    · intro x y
      unfold fglBracket
      abel
    · intro G S symm eqB x y
      unfold fglBracket
      rw [eqB, eqB, symm x y]
      abel
  · rintro R L _ _ _ ⟨s, hs⟩ ⟨t, ht⟩ A
    exact JetProof.bch hs ht A
