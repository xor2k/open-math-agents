import OMAStatements.S_mo_310427
import Mathlib

open OMA.S_mo_310427 Finset

namespace PicProof

variable {k : ℕ}

lemma sums (f : Fin k → ℤ) : isum k f = ∑ i, f i := by
  induction k with
  | zero => simp [isum]
  | succ n ih => rw [isum, ih, Fin.sum_univ_castSucc]; rfl

lemma extD {D F : PicDiv k} (h : D.deg = F.deg)
    (g : ∀ i, D.mult i = F.mult i) : D = F := by
  cases D
  cases F
  congr
  exact funext g

lemma form (D F : PicDiv k) :
    inter D F = D.deg * F.deg - ∑ i, D.mult i * F.mult i := by
  rw [inter, sums]

lemma degA (D : PicDiv k) :
    inter D (antiCanonK k) = D.deg * 3 - ∑ i, D.mult i := by
  simp [form, antiCanonK]

lemma degK (D : PicDiv k) :
    inter D (canonK k) = -inter D (antiCanonK k) := by
  simp [form, canonK, antiCanonK, sum_neg_distrib]
  ring

lemma rr (D : PicDiv k) :
    chiRR D = 1 + (inter D D + inter D (antiCanonK k)) / 2 := by
  simp only [chiRR, form, picAdd, mul_add, sum_add_distrib]
  congr 2
  ring

lemma parity (D : PicDiv k) :
    2 * chiRR D = 2 + inter D D + inter D (antiCanonK k) := by
  have p (x : ℤ) : Even (x*x+x) := by
    obtain ⟨y,hy⟩ | ⟨y,hy⟩ := Int.even_or_odd x
    · exact ⟨2*y*y+y, by rw [hy]; ring⟩
    · exact ⟨2*y*y+3*y+1, by rw [hy]; ring⟩
  have e : Even (inter D D + inter D (antiCanonK k)) := by
    rw [form, degA]
    have he := ((p D.deg).add (show Even (D.deg+D.deg) from ⟨_, rfl⟩)).sub
      (show Even (∑ i, (D.mult i * D.mult i + D.mult i)) from
        Finset.even_sum _ fun i _ => p _)
    rw [sum_add_distrib] at he
    convert he using 1 <;> first | rfl | ring
  obtain ⟨x,hx⟩ := e
  rw [rr]
  omega

lemma squareA (k : ℕ) : inter (antiCanonK k) (antiCanonK k) = 9 - k := by
  simp [form, antiCanonK]

lemma posA (E : PicDiv k) (h : IsMinusOneClass E) :
    inter (antiCanonK k) E = 1 := by
  have g := h.2
  rw [degK, degA] at g
  simp [form, antiCanonK]
  linarith

lemma ampleA (h : k ≤ 8) : IsNumericallyAmpleDP k (antiCanonK k) := by
  refine ⟨by change (0 : ℤ) < 3; decide, ?_, fun E he => (posA E he).ge⟩
  rw [squareA]
  omega

lemma cs (D : PicDiv k) :
    (3*D.deg - inter D (antiCanonK k))^2 ≤
      (k : ℤ) * (D.deg^2 - inter D D) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k))
    (fun _ => (1 : ℤ)) D.mult
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq] at h
  rw [degA, form, mul_comm D.deg 3, sub_sub_cancel, sq D.deg, sub_sub_cancel, sq]
  exact h

lemma positive (D : PicDiv k) (h : IsNumericallyAmpleDP k D) (hk : k ≤ 8) :
    1 ≤ inter D (antiCanonK k) := by
  have c := cs D
  have q := h.2.1
  have d := h.1
  by_contra! ht
  have : inter D (antiCanonK k) ≤ 0 := by omega
  have b : (k : ℤ) ≤ 8 := by omega
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) k) q.le,
    mul_le_mul_of_nonneg_right b (sq_nonneg D.deg),
    mul_nonpos_of_nonneg_of_nonpos d.le this]

lemma equalA (D : PicDiv k) (x : ℤ) (hd : D.deg = 3*x)
    (ht : inter D (antiCanonK k) = (9-k : ℤ)*x)
    (hq : inter D D = (9-k : ℤ)*x^2) :
    D = picSmul x (antiCanonK k) := by
  rw [degA] at ht
  rw [form] at hq
  have z : ∑ i, (D.mult i - x)^2 = 0 := by
    have f (y : ℤ) : (y-x)^2 = y*y-y*(2*x)+x*x := by ring
    simp only [f, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have g := congrArg (fun y : ℤ => y*x) ht
    rw [hd] at g hq
    linarith
  apply extD
  · simp [picSmul, antiCanonK, hd, mul_comm]
  intro i
  have g := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (D.mult j - x))).mp z i (mem_univ i)
  simpa [picSmul, antiCanonK] using sub_eq_zero.mp (sq_eq_zero_iff.mp g)

lemma eight (D : PicDiv 8) (h : IsNumericallyAmpleDP 8 D)
    (ht : inter D (antiCanonK 8) ≤ 2) :
    D = antiCanonK 8 ∨ D = picSmul 2 (antiCanonK 8) := by
  have t := positive D h (by decide)
  have c := cs D
  norm_num at c
  have q := h.2.1
  have p := parity D
  rcases (show inter D (antiCanonK 8) = 1 ∨ inter D (antiCanonK 8) = 2 by omega) with u|u
  · rw [u] at c
    have v : inter D D ≤ 1 := by nlinarith [sq_nonneg (D.deg-3)]
    have d : D.deg = 3 := by nlinarith
    left
    convert equalA D 1 (by omega) (by norm_num; omega) (by norm_num; omega) using 1
    simp [picSmul, antiCanonK]
  rw [u] at c
  have v : inter D D ≤ 4 := by nlinarith [sq_nonneg (D.deg-6)]
  have w : inter D D ≠ 2 := by
    intro e
    let E : PicDiv 8 := ⟨D.deg-3, fun i => D.mult i - 1⟩
    rw [form] at e
    rw [degA] at u
    have he : IsMinusOneClass E := by
      constructor
      · simp [form, E, sub_mul, mul_sub, sum_sub_distrib]
        linarith
      · rw [degK, degA]
        simp [E, sum_sub_distrib]
        linarith
    have g := h.2.2 E he
    simp [form, E, mul_sub, sum_sub_distrib] at g
    linarith
  have r : inter D D = 4 := by omega
  have d : D.deg = 6 := by nlinarith
  exact Or.inr (equalA D 2 (by omega) (by norm_num; omega) (by norm_num; omega))

lemma commI (D F : PicDiv k) : inter D F = inter F D := by
  simp [form, mul_comm]

lemma addI (D F G : PicDiv k) :
    inter (picAdd D F) G = inter D G + inter F G := by
  simp only [form, picAdd, add_mul, sum_add_distrib]
  ring

lemma scaleI (x : ℤ) (D F : PicDiv k) :
    inter (picSmul x D) F = x * inter D F := by
  simp only [form, picSmul, mul_assoc, ← mul_sum, mul_sub]

def pt (i : Fin k) : PicDiv k := ⟨0, fun j => if j = i then -1 else 0⟩
def plane (k : ℕ) : PicDiv k := ⟨1, fun _ => 0⟩

lemma ptI (i : Fin k) (D : PicDiv k) : inter (pt i) D = D.mult i := by
  simp [form, pt, ite_mul]

lemma planeI (D : PicDiv k) : inter (plane k) D = D.deg := by
  simp [form, plane]

lemma low (hk : 1 ≤ k) (hk' : k ≤ 6) (D : PicDiv k)
    (h : IsNumericallyAmpleDP k D) :
    3 ≤ inter D (antiCanonK k) ∧ 4 ≤ chiRR D := by
  have p := parity D
  have q := h.2.1
  have d := h.1
  have m (i : Fin k) : 1 ≤ D.mult i := by
    rw [← ptI, commI]
    apply h.2.2
    simp [IsMinusOneClass, pt, canonK, form]
  have pair (i j : Fin k) (ne : i ≠ j) : D.mult i + D.mult j ≤ D.deg - 1 := by
    let L := picAdd (plane k) (picSmul (-1) (picAdd (pt i) (pt j)))
    have e : IsMinusOneClass L := by
      unfold IsMinusOneClass L
      simp only [addI, scaleI, planeI, ptI]
      simp [picAdd, picSmul, plane, pt, ne, Ne.symm ne, canonK]
    have g := h.2.2 L e
    rw [commI] at g
    simp only [L, addI, scaleI, planeI, ptI] at g
    omega
  by_cases t : 4 ≤ inter D (antiCanonK k)
  · omega
  rw [degA] at t p ⊢
  by_cases one : k = 1
  · subst k
    rw [form] at q
    simp at q t
    nlinarith [m 0]
  have half (i : Fin k) : 2 * D.mult i ≤ D.deg - 1 := by
    let s := univ.erase i
    have card : (s.card : ℤ) = (k : ℤ) - 1 := by
      simp [s, card_erase_of_mem, Nat.cast_sub hk]
    have g : ∑ j ∈ s, D.mult j ≤ ∑ _j ∈ s, (D.deg-1-D.mult i) := by
      apply sum_le_sum
      intro j hj
      have := pair j i (mem_erase.mp hj).1
      omega
    rw [sum_const, nsmul_eq_mul, card, show s = univ.erase i from rfl,
      sum_erase_eq_sub (mem_univ i)] at g
    have b : 0 ≤ D.deg-1-D.mult i := by
      by_contra! w
      have a : 0 ≤ ∑ j ∈ s, D.mult j :=
        sum_nonneg fun j _ => le_trans (by decide : (0 : ℤ) ≤ 1) (m j)
      unfold s at a
      rw [sum_erase_eq_sub (mem_univ i)] at a
      linarith [mul_neg_of_pos_of_neg (show (0 : ℤ) < k-1 by omega) w]
    linarith [mul_le_mul_of_nonneg_right (show (k : ℤ)-1 ≤ 5 by omega) b]
  have i : Fin k := ⟨0, hk⟩
  have di := half i
  have mi := m i
  have bound := sum_le_sum (s := univ) (fun j _ => half j)
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  have v := mul_le_mul_of_nonneg_right (show (k : ℤ) ≤ 6 by omega)
    (show 0 ≤ D.deg - 1 by omega)
  have w := sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_right (half j) (show 0 ≤ D.mult j by linarith [m j]))
  simp only [mul_assoc, ← mul_sum] at w
  have eq : ∑ j, D.mult j = 3*(D.deg-1) := by omega
  have six : k = 6 := by
    by_contra hn
    linarith [mul_lt_mul_of_pos_right (show (k : ℤ) < 6 by omega)
      (show 0 < D.deg - 1 by omega)]
  have upper : D.deg ≤ 3 := by
    subst k
    let C : PicDiv 6 := ⟨2, fun j => if j = i then 0 else 1⟩
    have test (F : PicDiv 6) : inter C F = 2*F.deg - (∑ j, F.mult j) + F.mult i := by
      have f (j : Fin 6) : C.mult j * F.mult j =
          F.mult j - (if j = i then F.mult j else 0) := by
        by_cases e : j = i <;> simp [C, e]
      simp only [form, f, sum_sub_distrib]
      simp [C]
      ring
    have e : IsMinusOneClass C := by
      rw [IsMinusOneClass, test, test]
      have a (j : Fin 6) : C.mult j = 1 - (if j = i then 1 else 0) := by
        by_cases b : j = i <;> simp [C, b]
      simp only [a, sum_sub_distrib]
      norm_num [C, canonK]
    have g := h.2.2 C e
    rw [commI, test] at g
    omega
  rw [eq] at w
  rw [form] at p
  have u : D.deg*D.deg - ∑ j, D.mult j * D.mult j ≥ 3 := by
    nlinarith [sq_nonneg (D.deg-3)]
  omega

def delta (a b c : Fin k) (D : PicDiv k) :=
  D.deg - D.mult a - D.mult b - D.mult c

lemma reflI (a b c : Fin k) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (D F : PicDiv k) : inter (cremona a b c D) F =
      inter D F + delta a b c D * delta a b c F := by
  let R := picAdd (plane k) (picSmul (-1) (picAdd (picAdd (pt a) (pt b)) (pt c)))
  have e : cremona a b c D = picAdd D (picSmul (delta a b c D) R) := by
    apply extD
    · simp [R, picAdd, picSmul, plane, pt, cremona, delta]
    intro i
    by_cases ia : i = a
    · subst i
      simp [R, picAdd, picSmul, plane, pt, cremona, delta, ab, ac]
    by_cases ib : i = b
    · subst i
      simp [R, picAdd, picSmul, plane, pt, cremona, delta, ia, bc]
    by_cases ic : i = c
    · subst i
      simp [R, picAdd, picSmul, plane, pt, cremona, delta, ia, ib] <;> ring
    simp [R, picAdd, picSmul, plane, pt, cremona, delta, ia, ib, ic]
  rw [e, addI, scaleI]
  simp only [R, addI, scaleI, planeI, ptI, delta]
  ring

lemma seven (D : PicDiv 7) (h : IsNumericallyAmpleDP 7 D)
    (ht : inter D (antiCanonK 7) ≤ 2) : D = antiCanonK 7 := by
  have t := positive D h (by decide)
  have c := cs D
  norm_num at c
  have q := h.2.1
  have p := parity D
  have u : inter D (antiCanonK 7) = 2 := by
    by_contra hn
    rw [show inter D (antiCanonK 7) = 1 by omega] at c
    nlinarith [sq_nonneg (2*D.deg-3)]
  rw [u] at c
  have v : inter D D ≤ 2 := by nlinarith [sq_nonneg (D.deg-3)]
  have r : inter D D = 2 := by omega
  have d : D.deg = 3 := by nlinarith
  convert equalA D 1 (by omega) (by norm_num; omega) (by norm_num; omega) using 1
  simp [picSmul, antiCanonK]

lemma doubleA : IsNumericallyAmpleDP 8 (picSmul 2 (antiCanonK 8)) := by
  refine ⟨by decide, by decide, fun E e => ?_⟩
  rw [scaleI, posA E e]
  decide

end PicProof

open PicProof

theorem OMA.solution : type_of% @OMA.S_mo_310427.main := by
  refine ⟨?_, ?_, ?_, fun _ hk hk' D => low hk hk' D, ?_, by decide, ?_,
    ⟨by decide, by decide, doubleA, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro k D
    constructor
    · simp [form, canonK]
    have p := parity D
    rw [form, degA] at p
    simp only [sums, add_mul, one_mul, sum_add_distrib]
    linarith
  · intro k a b c ab ac bc
    have inv (D : PicDiv k) : cremona a b c (cremona a b c D) = D := by
      apply extD
      · simp [cremona]; ring
      intro i
      simp [cremona]
      split <;> ring
    have iso (D F : PicDiv k) :
        inter (cremona a b c D) (cremona a b c F) = inter D F := by
      have g : delta a b c (cremona a b c F) = -delta a b c F := by
        simp [delta, cremona]
      rw [reflI a b c ab ac bc, g, commI D, reflI a b c ab ac bc, commI F D]
      ring
    have ck : cremona a b c (canonK k) = canonK k := by
      apply extD <;> simp [cremona, canonK]
    have fixK (D : PicDiv k) : inter (cremona a b c D) (canonK k) = inter D (canonK k) := by
      simpa only [ck] using iso D (canonK k)
    refine ⟨inv, iso, ck, fun E => ?_, fun R => ?_, fun D => ?_⟩
    · simp only [IsMinusOneClass, iso, fixK]
    · simp only [IsRootClass, iso, fixK]
    · have h := fixK D
      rw [degK, degK] at h
      rw [rr, rr, iso, neg_inj.mp h]
  · intro k _ hk
    refine ⟨ampleA hk, ?_⟩
    rw [rr, squareA]
    omega
  · intro D
    constructor
    · intro h
      by_contra! e
      rw [seven D h e.le, squareA] at e
      norm_num at e
    · exact ⟨fun h => seven D h.1 h.2, by rintro rfl; exact ⟨ampleA (by decide), by decide⟩⟩
  · intro D
    refine ⟨fun h => positive D h le_rfl, fun h => eight D h.1 h.2, ?_⟩
    rintro (rfl|rfl)
    · exact ⟨ampleA le_rfl, by decide⟩
    · exact ⟨doubleA, by decide⟩
  · refine ⟨by decide, fun E e => (posA E e).ge, by decide, fun h => ?_⟩
    have g := h.2.1
    rw [squareA] at g
    norm_num at g
  · intro k hk
    rw [rr]
    simp [form, ampleFamily, antiCanonK]
    have g : (1 : ℤ) ≤ k := by omega
    constructor
    · nlinarith
    constructor
    · omega
    have : 4 ≤ ((k : ℤ)+1)*(k+1) := by nlinarith
    omega
