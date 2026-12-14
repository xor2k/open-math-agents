import OMAStatements.S_mo_486709
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_486709

namespace BianchiProof

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma dot_nonneg (u : Fin 3 → K) : 0 ≤ dot u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_ne_zero {u : Fin 3 → K} (hu : u ≠ 0) : dot u u ≠ 0 := by
  intro h
  apply hu
  funext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp h i
      (Finset.mem_univ _))

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma cross_lie : isLieAlgebra (cross3 (K := K)) := by
  refine ⟨⟨fun X => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  all_goals
    intros
    funext i
    fin_cases i <;> simp [cross3] <;> ring

lemma cross_independent (u v : Fin 3 → K)
    (h : ∀ x y : K, x • u + y • v = 0 → x = 0 ∧ y = 0) :
    cross3 u v ≠ 0 ∧ ∀ x y z : K, x • u + y • v + z • cross3 u v = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by
  have hn : cross3 u v ≠ 0 := by
    intro he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    simp [cross3] at e0 e1 e2
    have hv : v = 0 := by
      funext i
      apply (h (v i) (-(u i)) ?_).1
      funext j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    have h1 := (h 0 1 (by simp [hv])).2
    exact one_ne_zero h1
  refine ⟨hn, ?_⟩
  intro x y z he
  have hd : dot (x • u + y • v + z • cross3 u v) (cross3 u v) =
      z * dot (cross3 u v) (cross3 u v) := by
    simp [dot, Fin.sum_univ_three, cross3]
    ring
  rw [he] at hd
  have hz : z = 0 := by
    apply (mul_eq_zero.mp (show z * dot (cross3 u v) (cross3 u v) = 0 by
      rw [← hd]
      simp [dot])).resolve_right (dot_ne_zero hn)
  rw [hz, zero_smul, add_zero] at he
  exact ⟨(h x y he).1, (h x y he).2, hz⟩

lemma iso_lie (a b c t : K) :
    isLieAlgebra (iso4Bracket a b c t) ↔ a * c = 0 ∧ a * t = 0 := by
  constructor
  · intro h
    have H := h.2.2 (stdBasis 1) (stdBasis 2) (stdBasis 3)
    have h0 := congrFun H 0
    have h3 := congrFun H 3
    simp [iso4Bracket, stdBasis] at h0 h3
    constructor <;> linarith
  · rintro ⟨hc, ht⟩
    refine ⟨⟨fun X => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    case refine_6 =>
      intro X Y Z
      rcases eq_or_ne a 0 with ha | ha
      · subst a
        funext i
        fin_cases i <;> simp [iso4Bracket] <;> ring
      · have hc' := (mul_eq_zero.mp hc).resolve_left ha
        have ht' := (mul_eq_zero.mp ht).resolve_left ha
        subst c t
        funext i
        fin_cases i <;> simp [iso4Bracket] <;> ring
    all_goals
      intros
      funext i
      fin_cases i <;> simp [iso4Bracket] <;> ring

lemma obstruction (a b c : K) (hc : 0 < c) (l : Fin 3 → K) :
    ¬ isComplementarySubalgebra (iso4Bracket a b c 0) l := by
  intro h
  have H := h ![l 0, 1, 0, 0] ![l 1, 0, 1, 0]
    (by simp [inGraphSubspace]) (by simp [inGraphSubspace])
  simp [inGraphSubspace, iso4Bracket] at H
  linarith [mul_self_nonneg (l 0), mul_self_nonneg (l 1)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma graph_vertical (a b c t z : K) (hz : z * t = c) :
    ∃ l, isComplementarySubalgebra (iso4Bracket a b c t) l := by
  refine ⟨![0, 0, z], ?_⟩
  intro X Y _ _
  simp [inGraphSubspace, iso4Bracket, ← mul_assoc, hz]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma graph_negative (a b c r : K) (hac : a * c = 0) (hc : c = -(r * r)) :
    ∃ l, isComplementarySubalgebra (iso4Bracket a b c 0) l := by
  rcases eq_or_ne c 0 with h | h
  · exact graph_vertical a b c 0 0 (by simp [h])
  have ha := (mul_eq_zero.mp hac).resolve_right h
  subst a c
  refine ⟨![r, 0, -b], ?_⟩
  intro X Y hX hY
  simp [inGraphSubspace] at hX hY
  simp [inGraphSubspace, iso4Bracket, hX, hY]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma sphere_iso (a b c r : K) (hac : a * c = 0) (hr : r ≠ 0) (hc : c = r * r) :
    (∀ X, so3AddToIso4 r b (iso4ToSO3Add r b X) = X) ∧
    (∀ p, iso4ToSO3Add r b (so3AddToIso4 r b p) = p) ∧
    (∀ X Y, iso4ToSO3Add r b (iso4Bracket a b c 0 X Y) =
      (cross3 (iso4ToSO3Add r b X).1 (iso4ToSO3Add r b Y).1, 0)) := by
  subst c
  have ha := (mul_eq_zero.mp hac).resolve_right (mul_ne_zero hr hr)
  subst a
  refine ⟨?_, ?_, ?_⟩
  · intro X
    funext i
    fin_cases i <;> simp [so3AddToIso4, iso4ToSO3Add, inv_mul_cancel_left₀ hr]
  · intro p
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> simp [so3AddToIso4, iso4ToSO3Add, mul_inv_cancel_left₀ hr]
  · intro X Y
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [iso4ToSO3Add, iso4Bracket, cross3] <;> ring
    · simp [iso4ToSO3Add, iso4Bracket]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma bianchi_lie (a : K) : isLieAlgebra (bianchiVBracket a) := by
  refine ⟨⟨fun X => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  all_goals
    intros
    funext i
    fin_cases i <;> simp [bianchiVBracket] <;> ring

lemma connection (a : K) (X Y : Fin 3 → K) :
    leviCivita3 (bianchiVBracket a) X Y =
      ![a * (X 1 * Y 1 + X 2 * Y 2), -a * X 1 * Y 0, -a * X 2 * Y 0] := by
  funext i
  fin_cases i <;> simp [leviCivita3, dot, Fin.sum_univ_three, stdBasis, bianchiVBracket] <;> ring

lemma curvature (a : K) (X Y : Fin 3 → K) :
    dot (riemannCurv3 (bianchiVBracket a) X Y Y) X =
      -(a * a) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
    dot (riemannCurv3 (bianchiVBracket a) X Y Y) X ≤ 0 := by
  have he : dot (riemannCurv3 (bianchiVBracket a) X Y Y) X =
      -(a * a) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
    simp only [riemannCurv3, connection]
    simp [dot, Fin.sum_univ_three, bianchiVBracket]
    ring
  refine ⟨he, ?_⟩
  have hg : dot X X * dot Y Y - dot X Y * dot X Y = dot (cross3 X Y) (cross3 X Y) := by
    simp [dot, Fin.sum_univ_three, cross3]
    ring
  rw [he, hg]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg a)) (dot_nonneg _)

end BianchiProof

open BianchiProof

theorem OMA.solution : type_of% @OMA.S_mo_486709.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _
    exact ⟨cross_lie, cross_independent⟩
  · intro K _ _ _ a b c t
    refine ⟨?_, ?_, ?_, iso_lie a b c t⟩
    all_goals
      funext i
      fin_cases i <;> simp [iso4Bracket, stdBasis]
  · intro K _ _ _ a b c t hac
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro hc rfl
      exact obstruction a b c hc
    · rintro r hr hc rfl
      exact sphere_iso a b c r hac hr hc
    · intro hc
      exact graph_vertical a b c t 0 (by simp [hc])
    · intro ht
      exact graph_vertical a b c t (c / t) (div_mul_cancel₀ c ht)
    · rintro r hc rfl
      exact graph_negative a b c r hac hc
  · intro K _ _ _ a
    exact ⟨bianchi_lie a, curvature a⟩
