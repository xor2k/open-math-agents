import OMAReductions.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1
open MvPolynomial

namespace Erdos101LineRemoval

abbrev PlanePoint := Fin 2 → ℝ
abbrev LineCoeffs := Fin 3 → ℝ
abbrev CurvePolynomial := MvPolynomial (Fin 2) ℝ

abbrev Incident (l : LineCoeffs) (p : PlanePoint) : Prop :=
  l 0 * p 0 + l 1 * p 1 + l 2 = 0

abbrev Canonical (l : LineCoeffs) : Prop :=
  l 0 ^ 2 + l 1 ^ 2 = 1 ∧ (0 < l 0 ∨ (l 0 = 0 ∧ 0 < l 1))

lemma first_nonneg {l : LineCoeffs} (hl : Canonical l) : 0 ≤ l 0 := by
  rcases hl.2 with h | ⟨h, _⟩
  · exact h.le
  · exact h.ge

lemma second_pos {l : LineCoeffs} (hl : Canonical l) (hz : l 0 = 0) : 0 < l 1 := by
  rcases hl.2 with h | h
  · exact (not_lt_of_ge hz.le h).elim
  · exact h.2

lemma nonneg_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a ^ 2 = b ^ 2) : a = b := by
  have ht : (a - b) * (a + b) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp ht with h | h
  · exact sub_eq_zero.mp h
  · linarith only [ha, hb, h]

set_option maxHeartbeats 1000000 in
lemma canonical_line_unique {l k : LineCoeffs} {p q : PlanePoint}
    (hl : Canonical l) (hk : Canonical k) (hpq : p ≠ q)
    (hlp : Incident l p) (hlq : Incident l q)
    (hkp : Incident k p) (hkq : Incident k q) : l = k := by
  unfold Incident at hlp hlq hkp hkq
  have hld : l 0 * (p 0 - q 0) + l 1 * (p 1 - q 1) = 0 := by
    linear_combination hlp - hlq
  have hkd : k 0 * (p 0 - q 0) + k 1 * (p 1 - q 1) = 0 := by
    linear_combination hkp - hkq
  have hdet : l 0 * k 1 = k 0 * l 1 := by
    by_contra h
    have hx : (l 0 * k 1 - k 0 * l 1) * (p 0 - q 0) = 0 := by
      linear_combination (k 1) * hld - (l 1) * hkd
    have hy : (l 0 * k 1 - k 0 * l 1) * (p 1 - q 1) = 0 := by
      linear_combination (l 0) * hkd - (k 0) * hld
    have hn : l 0 * k 1 - k 0 * l 1 ≠ 0 := sub_ne_zero.mpr h
    apply hpq
    funext i
    fin_cases i
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)
  have hdetSq : (l 0 * k 1) ^ 2 = (k 0 * l 1) ^ 2 :=
    congrArg (fun x : ℝ => x ^ 2) hdet
  have hln := hl.1
  have hkn := hk.1
  have hsq : l 0 ^ 2 = k 0 ^ 2 := by
    linear_combination ((k 0) ^ 2) * hln - ((l 0) ^ 2) * hkn + hdetSq
  have h0 : l 0 = k 0 :=
    nonneg_eq_of_sq_eq (first_nonneg hl) (first_nonneg hk) hsq
  have h1 : l 1 = k 1 := by
    by_cases hz : l 0 = 0
    · have hzk : k 0 = 0 := h0.symm.trans hz
      have hls : l 1 ^ 2 = 1 := by simpa [hz] using hln
      have hks : k 1 ^ 2 = 1 := by simpa [hzk] using hkn
      exact nonneg_eq_of_sq_eq (second_pos hl hz).le (second_pos hk hzk).le
        (hls.trans hks.symm)
    · rw [← h0] at hdet
      have hmul : l 0 * (k 1 - l 1) = 0 := by
        linear_combination hdet
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hz)).symm
  have h2 : l 2 = k 2 := by
    rw [← h0, ← h1] at hkp
    linarith only [hlp, hkp]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma projection_incident (l : LineCoeffs) (hl : Canonical l) (p : PlanePoint) :
    Incident l (fun i => p i - l i.castSucc * (l 0 * p 0 + l 1 * p 1 + l 2)) := by
  let z : ℝ := l 0 * p 0 + l 1 * p 1 + l 2
  change l 0 * (p 0 - l 0 * z) + l 1 * (p 1 - l 1 * z) + l 2 = 0
  calc
    _ = z * (1 - (l 0 ^ 2 + l 1 ^ 2)) := by
      dsimp only [z]
      ring
    _ = 0 := by rw [hl.1, sub_self, mul_zero]

set_option maxHeartbeats 1000000 in
lemma exists_line_factor (l : LineCoeffs) (hl : Canonical l) (F : CurvePolynomial)
    (hvanish : ∀ p, Incident l p → eval p F = 0) :
    ∃ (A G : CurvePolynomial), F = A * G ∧ 0 < A.totalDegree ∧
      ∀ p : PlanePoint, eval p A = l 0 * p 0 + l 1 * p 1 + l 2 := by
  let A : CurvePolynomial := C (l 0) * X 0 + C (l 1) * X 1 + C (l 2)
  have hEvalA (p : PlanePoint) : eval p A = l 0 * p 0 + l 1 * p 1 + l 2 := by
    simp only [A, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hDegree : 0 < A.totalDegree := by
    by_contra hn
    have hz : A.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
    have hValue (p : PlanePoint) : l 0 * p 0 + l 1 * p 1 + l 2 = A.coeff 0 :=
      (hEvalA p).symm.trans
        ((congrArg (fun P : CurvePolynomial => eval p P) hc).trans (MvPolynomial.eval_C _))
    have hzero := hValue (fun _ => 0)
    have hnormal := hValue (fun i => l i.castSucc)
    change l 0 * 0 + l 1 * 0 + l 2 = A.coeff 0 at hzero
    change l 0 * l 0 + l 1 * l 1 + l 2 = A.coeff 0 at hnormal
    nlinarith only [hzero, hnormal, hl.1]
  let v : Fin 2 → CurvePolynomial := fun i => X i - C (l i.castSucc) * A
  let T : CurvePolynomial →+* CurvePolynomial := MvPolynomial.eval₂Hom C v
  have hEval (p : PlanePoint) :
      (eval p).comp T =
        eval (fun i => p i - l i.castSucc * (l 0 * p 0 + l 1 * p 1 + l 2)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, T, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
    · intro i
      simp only [RingHom.comp_apply, T, MvPolynomial.eval₂Hom_X', v,
        map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hEvalA]
  have hTF : T F = 0 := by
    apply MvPolynomial.funext
    intro p
    have he := congrArg (fun f : CurvePolynomial →+* ℝ => f F) (hEval p)
    change eval p (T F) =
      eval (fun i => p i - l i.castSucc * (l 0 * p 0 + l 1 * p 1 + l 2)) F at he
    rw [he, map_zero]
    exact hvanish _ (projection_incident l hl p)
  have hDiv : ∀ P : CurvePolynomial, A ∣ P - T P := by
    intro P
    refine MvPolynomial.induction_on (motive := fun Q => A ∣ Q - T Q) P ?_ ?_ ?_
    · intro a
      have hC : T (C a) = C a := by
        simp only [T, MvPolynomial.eval₂Hom_C]
      change A ∣ C a - T (C a)
      rw [hC, sub_self]
      exact dvd_zero A
    · intro P Q hP hQ
      change A ∣ P + Q - T (P + Q)
      rw [map_add, add_sub_add_comm]
      exact dvd_add hP hQ
    · intro P i hP
      have hX : T (X i) = v i := by
        simp only [T, MvPolynomial.eval₂Hom_X']
      have hXi : A ∣ X i - T (X i) := by
        rw [hX]
        refine ⟨C (l i.castSucc), ?_⟩
        dsimp only [v]
        ring
      change A ∣ P * X i - T (P * X i)
      rw [map_mul]
      calc
        A ∣ (P - T P) * X i + T P * (X i - T (X i)) :=
          dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right hXi _)
        _ = P * X i - T P * T (X i) := by ring
  have hAF : A ∣ F := by
    simpa only [hTF, sub_zero] using hDiv F
  obtain ⟨G, hG⟩ := hAF
  exact ⟨A, G, hG, hDegree, hEvalA⟩

lemma filterCard_decidable {α : Type} (s : Finset α) (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    (@Finset.filter α P d₁ s).card = (@Finset.filter α P d₂ s).card := by
  exact congrArg Finset.card
    (@Finset.filter_congr α P P d₁ d₂ s (fun _ _ => Iff.rfl))

lemma card_le_of_pairs (B : Finset LineCoeffs) (R Q : Finset PlanePoint)
    (hcanon : ∀ k ∈ B, Canonical k)
    (hpairs : ∀ k ∈ B, ∃ w : PlanePoint × PlanePoint, w ∈ R ×ˢ Q ∧
      w.1 ≠ w.2 ∧ Incident k w.1 ∧ Incident k w.2) :
    B.card ≤ R.card * Q.card := by
  let w (k : { x // x ∈ B }) : PlanePoint × PlanePoint :=
    Classical.choose (hpairs k.1 k.2)
  have hw (k : { x // x ∈ B }) :
      w k ∈ R ×ˢ Q ∧ (w k).1 ≠ (w k).2 ∧ Incident k.1 (w k).1 ∧ Incident k.1 (w k).2 :=
    Classical.choose_spec (hpairs k.1 k.2)
  let f (k : { x // x ∈ B }) : { v // v ∈ R ×ˢ Q } := ⟨w k, (hw k).1⟩
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injective (f := f)
  intro k j he
  have hv : w k = w j := congrArg Subtype.val he
  obtain ⟨_, hne, hkp, hkq⟩ := hw k
  obtain ⟨_, _, hjp, hjq⟩ := hw j
  rw [← hv] at hjp hjq
  apply Subtype.ext
  exact canonical_line_unique (hcanon k.1 k.2) (hcanon j.1 j.2) hne hkp hkq hjp hjq

end Erdos101LineRemoval

open Erdos101LineRemoval

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R10_H2_R2_H2_R1_H2_R1.H1
  intro d m
  induction d with
  | zero =>
      intro Q L F
      try dsimp only []
      intro hm hF hd hQ hL hmax
      have hd0 : F.totalDegree = 0 := by omega
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hEval (p : PlanePoint) : eval p F ≠ 0 := by
        intro hp
        have he : eval p F = F.coeff 0 :=
          (congrArg (fun P : CurvePolynomial => eval p P) hc).trans (MvPolynomial.eval_C _)
        have hz : F.coeff 0 = 0 := he.symm.trans hp
        exact hF (hc.trans (by rw [hz, map_zero]))
      refine ⟨Q, L, F, Finset.Subset.rfl, Finset.Subset.rfl, hF, hd, hQ, ?_, hL, ?_⟩
      · intro l hl
        let p : PlanePoint := fun i => (fun _ : Fin 2 => (0 : ℝ)) i -
          l i.castSucc * (l 0 * 0 + l 1 * 0 + l 2)
        exact ⟨p, projection_incident l hl (fun _ => 0), hEval p⟩
      · omega
  | succ d ih =>
      intro Q L F
      try dsimp only []
      intro hm hF hd hQ hL hmax
      by_cases hgood : ∀ l : LineCoeffs, Canonical l → ∃ p, Incident l p ∧ eval p F ≠ 0
      · refine ⟨Q, L, F, Finset.Subset.rfl, Finset.Subset.rfl, hF, hd, hQ, hgood, hL, ?_⟩
        omega
      · have hbad : ∃ l : LineCoeffs, Canonical l ∧
              ∀ p, Incident l p → eval p F = 0 := by
          by_contra hn
          apply hgood
          intro l hl
          by_contra hnone
          apply hn
          refine ⟨l, hl, fun p hp => ?_⟩
          by_contra he
          exact hnone ⟨p, hp, he⟩
        obtain ⟨l, hl, hvanish⟩ := hbad
        obtain ⟨A, G, hFG, hAdeg, hAeval⟩ := exists_line_factor l hl F hvanish
        have hA : A ≠ 0 := by
          intro ha
          rw [ha, MvPolynomial.totalDegree_zero] at hAdeg
          exact (lt_irrefl 0) hAdeg
        have hG : G ≠ 0 := by
          intro hg
          apply hF
          simpa only [hg, mul_zero] using hFG
        have hdG : G.totalDegree ≤ d := by
          have he := MvPolynomial.totalDegree_mul_of_isDomain hA hG
          rw [← hFG] at he
          omega
        let R : Finset PlanePoint := Q.filter (Incident l)
        let Q₀ : Finset PlanePoint := Q \ R
        let L₀ : Finset LineCoeffs := L.filter (fun k => ∀ p ∈ R, ¬ Incident k p)
        have hQ₀ : Q₀ ⊆ Q := by
          intro p hp
          exact (Finset.mem_sdiff.mp hp).1
        have hL₀ : L₀ ⊆ L := by
          intro k hk
          exact (Finset.mem_filter.mp hk).1
        have hZeros (p : PlanePoint) (hp : p ∈ Q₀) : eval p G = 0 := by
          obtain ⟨hpQ, hpR⟩ := Finset.mem_sdiff.mp hp
          have hpA : eval p A ≠ 0 := by
            intro hz
            exact hpR (Finset.mem_filter.mpr ⟨hpQ, (hAeval p).symm.trans hz⟩)
          have hz := hQ p hpQ
          rw [hFG, map_mul] at hz
          exact (mul_eq_zero.mp hz).resolve_left hpA
        have hFour (k : LineCoeffs) (hk : k ∈ L) :
            (Q.filter (Incident k)).card = 4 :=
          (filterCard_decidable Q (Incident k) _ _).trans (hL k hk).2
        have hAtMost (k : LineCoeffs) (hk : Canonical k) :
            (Q.filter (Incident k)).card ≤ 4 :=
          (filterCard_decidable Q (Incident k) _ _).le.trans (hmax k hk)
        have hKept (k : LineCoeffs) (hk : k ∈ L₀) :
            Canonical k ∧ (Q₀.filter (Incident k)).card = 4 := by
          have hk' : k ∈ L ∧ ∀ p ∈ R, ¬ Incident k p := Finset.mem_filter.mp hk
          have he : Q₀.filter (Incident k) = Q.filter (Incident k) := by
            apply Finset.ext
            intro p
            constructor
            · intro hp
              obtain ⟨hp₀, hi⟩ := Finset.mem_filter.mp hp
              exact Finset.mem_filter.mpr ⟨hQ₀ hp₀, hi⟩
            · intro hp
              obtain ⟨hpQ, hi⟩ := Finset.mem_filter.mp hp
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hpQ, fun hr => hk'.2 p hr hi⟩, hi⟩
          exact ⟨(hL k hk'.1).1, (congrArg Finset.card he).trans (hFour k hk'.1)⟩
        have hLimit (k : LineCoeffs) (hk : Canonical k) :
            (Q₀.filter (Incident k)).card ≤ 4 :=
          (Finset.card_le_card (Finset.filter_subset_filter (Incident k) hQ₀)).trans
            (hAtMost k hk)
        have hpairs (k : LineCoeffs) (hk : k ∈ L \ L₀) :
            ∃ w : PlanePoint × PlanePoint, w ∈ R ×ˢ Q ∧
              w.1 ≠ w.2 ∧ Incident k w.1 ∧ Incident k w.2 := by
          obtain ⟨hkL, hkL₀⟩ := Finset.mem_sdiff.mp hk
          have hh : ∃ p ∈ R, Incident k p := by
            by_contra hn
            apply hkL₀
            exact Finset.mem_filter.mpr ⟨hkL, fun p hp hi => hn ⟨p, hp, hi⟩⟩
          obtain ⟨p, hpR, hpk⟩ := hh
          have hpQ : p ∈ Q := (Finset.mem_filter.mp hpR).1
          have hpOn : p ∈ Q.filter (Incident k) := Finset.mem_filter.mpr ⟨hpQ, hpk⟩
          have hpos : 0 < ((Q.filter (Incident k)).erase p).card := by
            rw [Finset.card_erase_of_mem hpOn, hFour k hkL]
            omega
          obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
          obtain ⟨hqp, hqOn⟩ := Finset.mem_erase.mp hq
          obtain ⟨hqQ, hqk⟩ := Finset.mem_filter.mp hqOn
          exact ⟨(p, q), Finset.mem_product.mpr ⟨hpR, hqQ⟩, Ne.symm hqp, hpk, hqk⟩
        have hDrop : (L \ L₀).card ≤ 4 * m := by
          calc
            _ ≤ R.card * Q.card :=
              card_le_of_pairs (L \ L₀) R Q
                (fun k hk => (hL k (Finset.mem_sdiff.mp hk).1).1) hpairs
            _ ≤ 4 * m := Nat.mul_le_mul (hAtMost l hl) hm
        have hStep := ih Q₀ L₀ G ((Finset.card_le_card hQ₀).trans hm) hG hdG hZeros
        have hRec := hStep
          (fun k hk => ⟨(hKept k hk).1,
            (filterCard_decidable Q₀ (Incident k) _ _).trans (hKept k hk).2⟩)
          (fun k hk => (filterCard_decidable Q₀ (Incident k) _ _).le.trans (hLimit k hk))
        obtain ⟨S, K, P, hS, hK, hP, hdP, hSP, hNoLine, hSecants, hBound⟩ := hRec
        refine ⟨S, K, P, hS.trans hQ₀, hK.trans hL₀, hP, hdP.trans (Nat.le_succ d),
          hSP, hNoLine, hSecants, ?_⟩
        calc
          L.card = (L \ L₀).card + L₀.card :=
            (Finset.card_sdiff_add_card_eq_card hL₀).symm
          _ ≤ 4 * m + (K.card + 4 * d * m) := Nat.add_le_add hDrop hBound
          _ = K.card + 4 * d.succ * m := by
            change 4 * m + (K.card + 4 * d * m) = K.card + 4 * (d + 1) * m
            ring
