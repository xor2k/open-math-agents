import OMAStatements.S_mo_334734
import Mathlib

open OMA.S_mo_334734 OMA.S_mo_334734.P1

namespace Frames

def X : P1 → ℚ
  | fin x => x
  | infty => 1

def Y : P1 → ℚ
  | fin _ => 1
  | infty => 0

def proj (x y : ℚ) : P1 := if y = 0 then infty else fin (x / y)

lemma scale (k x y : ℚ) (hk : k ≠ 0) : proj (k*x) (k*y) = proj x y := by
  simp [proj, hk, mul_div_mul_left _ _ hk]

lemma act (M : GL2) (p : P1) :
    pgl2Act M p = proj (M.a * X p + M.b * Y p) (M.c * X p + M.d * Y p) := by
  cases p <;> simp [pgl2Act, proj, X, Y]

lemma actProj (M : GL2) (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) :
    pgl2Act M (proj x y) = proj (M.a*x + M.b*y) (M.c*x + M.d*y) := by
  by_cases hy : y = 0
  · subst y
    simp only [proj, if_true, mul_zero, add_zero]
    rw [act]
    simp only [X, Y, mul_one, mul_zero, add_zero]
    have hx : x ≠ 0 := by simp_all
    rw [mul_comm M.a x, mul_comm M.c x]
    exact (scale x M.a M.c hx).symm
  · rw [show proj x y = fin (x/y) by simp [proj, hy], act]
    simp only [X, Y, mul_one]
    rw [← scale y _ _ hy]
    congr 1 <;> field_simp

lemma comp (M N : GL2) (p : P1) :
    pgl2Act (gl2Mul M N) p = pgl2Act M (pgl2Act N p) := by
  rw [act, act N, actProj]
  · simp only [gl2Mul]
    congr 1 <;> ring
  · have hd := N.det_ne
    cases p <;> simp only [X, Y, mul_one, mul_zero, add_zero] <;> grind

lemma unitAct (p : P1) : pgl2Act gl2One p = p := by
  cases p <;> simp [pgl2Act, gl2One]

lemma same {M N : GL2} (h : pgl2Eq M N) (p : P1) :
    pgl2Act M p = pgl2Act N p := by
  obtain ⟨k,hk,a,b,c,d⟩ := h
  rw [act, act, a,b,c,d, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    ← mul_add, ← mul_add, scale _ _ _ hk]

lemma fixed (M : GL2) (h0 : pgl2Act M (fin 0) = fin 0)
    (h1 : pgl2Act M (fin 1) = fin 1) (hi : pgl2Act M infty = infty) :
    pgl2Eq M gl2One := by
  have hc : M.c = 0 := by simpa [pgl2Act] using hi
  have hd : M.d ≠ 0 := by have := M.det_ne; grind
  simp [pgl2Act, hc, hd, div_eq_iff hd] at h0 h1
  exact ⟨M.d, hd, by simpa [gl2One, h0] using h1,
    by simp [gl2One, h0], by simp [gl2One, hc], by simp [gl2One]⟩

def adj (M : GL2) : GL2 :=
  ⟨M.d, -M.b, -M.c, M.a, by have := M.det_ne; grind⟩

lemma cancel (M : GL2) (p : P1) : pgl2Act (adj M) (pgl2Act M p) = p := by
  rw [← comp]
  refine Eq.trans ?_ (unitAct p)
  apply same
  exact ⟨_, M.det_ne, by simp [adj, gl2Mul, gl2One]; ring,
    by simp [adj, gl2Mul, gl2One]; ring, by simp [adj, gl2Mul, gl2One]; ring,
    by simp [adj, gl2Mul, gl2One]; ring⟩

lemma faithful (M N : GL2) :
    pgl2Eq M N ↔ ∀ p, pgl2Act M p = pgl2Act N p := by
  refine ⟨same, fun h => ?_⟩
  have f (p) : pgl2Act (gl2Mul (adj N) M) p = p := by rw [comp, h, cancel]
  obtain ⟨k,hk,a,b,c,d⟩ := fixed _ (f _) (f _) (f _)
  simp only [gl2Mul, adj, gl2One, mul_one, mul_zero] at a b c d
  have hn := N.det_ne
  refine ⟨k / (N.a*N.d-N.b*N.c), div_ne_zero hk hn, ?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination N.a * a + N.b * c
  · field_simp
    linear_combination N.a * b + N.b * d
  · field_simp
    linear_combination N.c * a + N.d * c
  · field_simp
    linear_combination N.c * b + N.d * d

def D (p q : P1) := X p * Y q - Y p * X q

lemma ne {p q : P1} (h : p ≠ q) : D p q ≠ 0 := by
  cases p <;> cases q <;> simp_all [D, X, Y, sub_ne_zero]

def frame (p q r : P1) (u : p ≠ q) (v : p ≠ r) (w : q ≠ r) : GL2 :=
  ⟨Y p * D q r, -X p * D q r, Y r * D q p, -X r * D q p, by
    convert mul_ne_zero (mul_ne_zero (ne v) (ne w)) (ne u.symm) using 1
    unfold D
    ring⟩

lemma formula (p q r t : P1) (u : p ≠ q) (v : p ≠ r) (w : q ≠ r) :
    pgl2Act (frame p q r u v w) t = proj (D t p * D q r) (D t r * D q p) := by
  rw [act]
  simp only [frame, D]
  congr 1 <;> ring

lemma normTriple (p q r : P1) (u : p ≠ q) (v : p ≠ r) (w : q ≠ r) :
    pgl2Act (frame p q r u v w) p = fin 0 ∧
    pgl2Act (frame p q r u v w) q = fin 1 ∧
    pgl2Act (frame p q r u v w) r = infty := by
  have e (x) : D x x = 0 := by unfold D; ring
  simp only [formula, proj, e, zero_mul, if_true]
  rw [if_neg (mul_ne_zero (ne v) (ne u.symm)), if_neg (mul_ne_zero (ne w) (ne u.symm)),
    zero_div, mul_comm (D q r), div_self (mul_ne_zero (ne u.symm) (ne w))]
  simp

lemma fourth (p q r t : P1) (u : p ≠ q) (v : p ≠ r) (w : q ≠ r)
    (i : p ≠ t) (j : q ≠ t) (l : r ≠ t) :
    pgl2Act (frame p q r u v w) t = fin (crossRatio p q r t) := by
  rw [formula, proj, if_neg (mul_ne_zero (ne l.symm) (ne u.symm))]
  cases p <;> cases q <;> cases r <;> cases t <;>
    simp_all [D, X, Y, crossRatio] <;>
    exact (by rw [← neg_div_neg_eq, neg_sub, neg_sub])

lemma inj (M : GL2) : Function.Injective (pgl2Act M) :=
  Function.LeftInverse.injective (cancel M)

lemma uniqueFrame (p q r : P1) (u : p ≠ q) (v : p ≠ r) (w : q ≠ r)
    (M N : GL2) (a : pgl2Act M p = pgl2Act N p)
    (b : pgl2Act M q = pgl2Act N q) (c : pgl2Act M r = pgl2Act N r) :
    pgl2Eq M N := by
  let F := frame p q r u v w
  let G := gl2Mul F (gl2Mul (adj N) (gl2Mul M (adj F)))
  have fixPt (x y) (hx : pgl2Act M x = pgl2Act N x) (hy : pgl2Act F x = y) :
      pgl2Act G y = y := by
    unfold G
    rw [← hy, comp, comp, comp, cancel, hx, cancel]
  obtain ⟨e,f,g⟩ := normTriple p q r u v w
  have E := fixed G (fixPt _ _ a e) (fixPt _ _ b f) (fixPt _ _ c g)
  apply (faithful M N).mpr
  intro t
  have h := same E (pgl2Act F t)
  unfold G at h
  rw [comp, comp, comp, cancel, unitAct] at h
  exact inj (adj N) ((inj F h).trans (cancel N t).symm)

lemma invariant (M : GL2) (p q r t : P1) (u : p ≠ q) (v : p ≠ r)
    (i : p ≠ t) (w : q ≠ r) (j : q ≠ t) (l : r ≠ t) :
    crossRatio (pgl2Act M p) (pgl2Act M q) (pgl2Act M r) (pgl2Act M t) =
      crossRatio p q r t := by
  have U := (inj M).ne u
  have V := (inj M).ne v
  have W := (inj M).ne w
  obtain ⟨a,b,c⟩ := normTriple p q r u v w
  obtain ⟨A,B,C⟩ := normTriple _ _ _ U V W
  have e := uniqueFrame p q r u v w (gl2Mul (frame _ _ _ U V W) M)
    (frame p q r u v w) (by rw [comp, A, a]) (by rw [comp, B, b]) (by rw [comp, C, c])
  have h := same e t
  rw [comp, fourth _ _ _ _ U V W ((inj M).ne i) ((inj M).ne j) ((inj M).ne l),
    fourth _ _ _ _ u v w i j l] at h
  exact P1.fin.inj h

end Frames
open Frames

theorem OMA.solution : type_of% @OMA.S_mo_334734.main := by
  refine ⟨⟨faithful, comp, unitAct, ?_⟩, ?_, ?_, ⟨invariant, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro M
    constructor
    · rintro ⟨a,b,c⟩
      exact fixed M a b c
    · intro h
      simp only [same h, unitAct, and_self]
  · intro p q r u v w
    exact ⟨⟨frame p q r u v w, normTriple p q r u v w⟩, uniqueFrame p q r u v w⟩
  · intro I n hn g s dis tr
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let k : Fin n := ⟨2, by omega⟩
    have u (x : I) := dis i j x (by simp [i, j, Fin.ext_iff])
    have v (x : I) := dis i k x (by simp [i, k, Fin.ext_iff])
    have w (x : I) := dis j k x (by simp [j, k, Fin.ext_iff])
    let h (x : I) := frame _ _ _ (u x) (v x) (w x)
    have H (x : I) := normTriple _ _ _ (u x) (v x) (w x)
    refine ⟨h, ?_, H⟩
    intro x y
    apply uniqueFrame _ _ _ (u y) (v y) (w y)
    · rw [comp, tr]
      exact (H x).1.trans (H y).1.symm
    · rw [comp, tr]
      exact (H x).2.1.trans (H y).2.1.symm
    · rw [comp, tr]
      exact (H x).2.2.trans (H y).2.2.symm
  · norm_num [crossRatio]
  · norm_num [crossRatio]
  · rintro ⟨M,a,b,c,d⟩
    rw [same (fixed M a b c), unitAct] at d
    norm_num at d
  · let M : GL2 := ⟨2,0,0,1,by norm_num⟩
    refine ⟨M, ?_, by norm_num [M,pgl2Act], by norm_num [M,pgl2Act]⟩
    intro h
    have e := same h (fin 1)
    rw [unitAct] at e
    norm_num [M,pgl2Act] at e
  · intro x y z h
    have hx := mul_self_nonneg x
    have hy := mul_self_nonneg y
    have hz := mul_self_nonneg z
    exact ⟨eq_zero_of_mul_self_eq_zero (by linarith),
      eq_zero_of_mul_self_eq_zero (by linarith), eq_zero_of_mul_self_eq_zero (by linarith)⟩
