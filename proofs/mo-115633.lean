import OMAStatements.S_mo_115633
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OMA.S_mo_115633.Aux

private def z : FPS4 := fun _ _ _ _ => 0

private def cubes (q1 q2 q3 q4 : FPS4) : FPS4 :=
  fpsAdd
    (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 q1)) (fpsSmul (-4) (mulMonom 0 3 0 0 q2)))
    (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 q3)) (fpsSmul (-4) (mulMonom 0 0 0 3 q4)))

private def mixed (q1 q2 q3 : FPS4) : FPS4 :=
  fpsAdd
    (fpsAdd (fpsSmul 2 (mulMonom 1 2 2 0 q1)) (fpsSmul 2 (mulMonom 2 1 2 0 q2)))
    (fpsSmul 2 (mulMonom 2 2 1 0 q3))

private def evalF (q0 q1 q2 q3 q4 : FPS4) : FPS4 :=
  fpsAdd (mulF q0)
    (fpsAdd
      (fpsAdd
        (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 q1)) (fpsSmul 2 (mulMonom 1 2 2 0 q1)))
        (fpsAdd (fpsSmul (-4) (mulMonom 0 3 0 0 q2)) (fpsSmul 2 (mulMonom 2 1 2 0 q2))))
      (fpsAdd
        (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 q3)) (fpsSmul 2 (mulMonom 2 2 1 0 q3)))
        (fpsSmul (-4) (mulMonom 0 0 0 3 q4))))

private lemma evalF_apply (q0 q1 q2 q3 q4 : FPS4) (i j k l : ℕ) :
    evalF q0 q1 q2 q3 q4 i j k l =
      mulF4 q0 i j k l + mulMonom 2 2 2 0 q0 i j k l +
        cubes q1 q2 q3 q4 i j k l + mixed q1 q2 q3 i j k l := by
  simp only [evalF, mulF, fpsAdd, cubes, mixed]
  ring

private lemma shift_zero (a b c d : ℕ) : mulMonom a b c d z = z := by
  funext i j k l
  simp [mulMonom, z]

private lemma shift_add (a b c d : ℕ) (P Q : FPS4) :
    mulMonom a b c d (fpsAdd P Q) = fpsAdd (mulMonom a b c d P) (mulMonom a b c d Q) := by
  funext i j k l
  simp only [mulMonom, fpsAdd]
  split_ifs <;> simp

private lemma shift_smul (a b c d : ℕ) (r : ℚ) (P : FPS4) :
    mulMonom a b c d (fpsSmul r P) = fpsSmul r (mulMonom a b c d P) := by
  funext i j k l
  simp only [mulMonom, fpsSmul]
  split_ifs <;> simp

private lemma shift_shift (a b c d e f g h : ℕ) (P : FPS4) :
    mulMonom a b c d (mulMonom e f g h P) =
      mulMonom (a + e) (b + f) (c + g) (d + h) P := by
  funext i j k l
  simp only [mulMonom]
  split_ifs
  all_goals first | rfl | omega | congr 1 <;> omega

private lemma evalF_add (q0 q1 q2 q3 q4 r0 r1 r2 r3 r4 : FPS4) :
    evalF (fpsAdd q0 r0) (fpsAdd q1 r1) (fpsAdd q2 r2) (fpsAdd q3 r3) (fpsAdd q4 r4) =
      fpsAdd (evalF q0 q1 q2 q3 q4) (evalF r0 r1 r2 r3 r4) := by
  funext i j k l
  simp only [evalF, mulF, mulF4, shift_add, fpsAdd, fpsSmul]
  ring

private lemma add_mem {P Q : FPS4} (hP : InTjurinaF P) (hQ : InTjurinaF Q) :
    InTjurinaF (fpsAdd P Q) := by
  change (∃ q0 q1 q2 q3 q4, P = evalF q0 q1 q2 q3 q4) at hP
  change (∃ r0 r1 r2 r3 r4, Q = evalF r0 r1 r2 r3 r4) at hQ
  rcases hP with ⟨q0, q1, q2, q3, q4, rfl⟩
  rcases hQ with ⟨r0, r1, r2, r3, r4, rfl⟩
  exact ⟨fpsAdd q0 r0, fpsAdd q1 r1, fpsAdd q2 r2, fpsAdd q3 r3, fpsAdd q4 r4,
    (evalF_add q0 q1 q2 q3 q4 r0 r1 r2 r3 r4).symm⟩

private lemma euler_mem (S : FPS4) : InTjurinaF (mulMonom 2 2 2 0 S) := by
  refine ⟨fpsSmul (-2) S, fpsSmul (1 / 2) (mulMonom 1 0 0 0 S),
    fpsSmul (1 / 2) (mulMonom 0 1 0 0 S), fpsSmul (1 / 2) (mulMonom 0 0 1 0 S),
    fpsSmul (1 / 2) (mulMonom 0 0 0 1 S), ?_⟩
  change mulMonom 2 2 2 0 S = evalF _ _ _ _ _
  funext i j k l
  simp only [evalF, mulF, mulF4, shift_smul, shift_shift, fpsAdd, fpsSmul]
  norm_num only [Nat.reduceAdd]
  ring

private lemma cubes_apply (q1 q2 q3 q4 : FPS4) (i j k l : ℕ) :
    cubes q1 q2 q3 q4 i j k l =
      ((if 3 ≤ i then 4 * q1 (i - 3) j k l else 0) +
        (if 3 ≤ j then -4 * q2 i (j - 3) k l else 0)) +
      ((if 3 ≤ k then 4 * q3 i j (k - 3) l else 0) +
        (if 3 ≤ l then -4 * q4 i j k (l - 3) else 0)) := by
  simp only [cubes, fpsAdd, fpsSmul, mulMonom, Nat.zero_le, true_and, and_true, Nat.sub_zero]
  split_ifs <;> simp

private lemma mixed_apply (q1 q2 q3 : FPS4) (i j k l : ℕ) :
    mixed q1 q2 q3 i j k l =
      ((if 1 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k then 2 * q1 (i - 1) (j - 2) (k - 2) l else 0) +
        (if 2 ≤ i ∧ 1 ≤ j ∧ 2 ≤ k then 2 * q2 (i - 2) (j - 1) (k - 2) l else 0)) +
      (if 2 ≤ i ∧ 2 ≤ j ∧ 1 ≤ k then 2 * q3 (i - 2) (j - 2) (k - 1) l else 0) := by
  simp only [mixed, fpsAdd, fpsSmul, mulMonom, Nat.zero_le, and_true, Nat.sub_zero]
  split_ifs <;> simp

private def q1 (R : FPS4) : FPS4 := fun i j k l => (1 / 4 : ℚ) * R (i + 3) j k l

private def q2 (R : FPS4) : FPS4 := fun i j k l =>
  if i < 3 then (-1 / 4 : ℚ) * R i (j + 3) k l else 0

private def q3 (R : FPS4) : FPS4 := fun i j k l =>
  if i < 3 ∧ j < 3 then (1 / 4 : ℚ) * R i j (k + 3) l else 0

private def q4 (R : FPS4) : FPS4 := fun i j k l =>
  if i < 3 ∧ j < 3 ∧ k < 3 then (-1 / 4 : ℚ) * R i j k (l + 3) else 0

private lemma cubes_div (R : FPS4) (i j k l : ℕ) :
    cubes (q1 R) (q2 R) (q3 R) (q4 R) i j k l =
      if i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 then 0 else R i j k l := by
  simp only [cubes_apply, ← not_lt]
  have sub (n : ℕ) (hn : ¬ n < 3) : n - 3 + 3 = n := Nat.sub_add_cancel (by omega)
  by_cases hi : i < 3 <;> by_cases hj : j < 3 <;> by_cases hk : k < 3 <;> by_cases hl : l < 3 <;>
    simp [q1, q2, q3, q4, hi, hj, hk, hl, sub] <;> ring

private lemma f4_zero (P : FPS4) (i j k l : ℕ)
    (hi : i < 4) (hj : j < 4) (hk : k < 4) (hl : l < 4) :
    mulF4 P i j k l = 0 := by
  simp [mulF4, mulMonom, fpsAdd, fpsSmul, Nat.not_le.mpr hi, Nat.not_le.mpr hj,
    Nat.not_le.mpr hk, Nat.not_le.mpr hl]

private lemma part1 : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    ring
  · intro u0 u1 u2 u3 h0 h1 h2 h3
    have H (a u : ℚ) (ha : a ≠ 0) (h : a * u ^ 3 = 0) : u = 0 :=
      (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp ((mul_eq_zero.mp h).resolve_left ha)
    exact ⟨H _ _ (by norm_num) h0, H _ _ (by norm_num) h1,
      H _ _ (by norm_num) h2, H _ _ (by norm_num) h3⟩
  · intro P
    constructor
    · rintro ⟨r0, r1, r2, r3, r4, rfl⟩ ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
      change mulF4 r0 i j k l + cubes r1 r2 r3 r4 i j k l = 0
      rw [f4_zero r0 i j k l (by omega) (by omega) (by omega) (by omega), cubes_apply]
      simp [Nat.not_le.mpr hi, Nat.not_le.mpr hj, Nat.not_le.mpr hk, Nat.not_le.mpr hl]
    · intro h
      refine ⟨z, q1 P, q2 P, q3 P, q4 P, ?_⟩
      funext i j k l
      change P i j k l = mulF4 z i j k l + cubes (q1 P) (q2 P) (q3 P) (q4 P) i j k l
      rw [cubes_div]
      simp only [mulF4, shift_zero, fpsAdd, fpsSmul, z, mul_zero, add_zero, zero_add]
      split
      · rename_i hbox
        exact h (⟨i, hbox.1⟩, ⟨j, hbox.2.1⟩, ⟨k, hbox.2.2.1⟩, ⟨l, hbox.2.2.2⟩)
      · rfl
  · intro v
    refine ⟨fun i j k l =>
      if h : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 then
        v (⟨i, h.1⟩, ⟨j, h.2.1⟩, ⟨k, h.2.2.1⟩, ⟨l, h.2.2.2⟩)
      else 0, ?_⟩
    intro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
    have hb : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 := ⟨hi, hj, hk, hl⟩
    simp only [proj81, dif_pos hb]

private def residual (P : FPS4) (i j k l : ℕ) : ℚ :=
  P i j k l -
    (((if _h : 1 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k then
        2 * ((1 / 4 : ℚ) * residual P (i - 1 + 3) (j - 2) (k - 2) l) else 0) +
      (if _h : 2 ≤ i ∧ 1 ≤ j ∧ 2 ≤ k then
        2 * (if i - 2 < 3 then (-1 / 4 : ℚ) * residual P (i - 2) (j - 1 + 3) (k - 2) l
          else 0) else 0)) +
      (if _h : 2 ≤ i ∧ 2 ≤ j ∧ 1 ≤ k then
        2 * (if i - 2 < 3 ∧ j - 2 < 3 then
          (1 / 4 : ℚ) * residual P (i - 2) (j - 2) (k - 1 + 3) l else 0) else 0))
termination_by i + j + k + l
decreasing_by all_goals omega

private lemma residual_eq (P : FPS4) (i j k l : ℕ) :
    residual P i j k l =
      P i j k l - mixed (q1 (residual P)) (q2 (residual P)) (q3 (residual P)) i j k l := by
  rw [residual]
  simp only [dite_eq_ite, mixed_apply, q1, q2, q3]

private def correction (P : FPS4) (i j k l : ℕ) : ℚ :=
  if i = 1 ∧ j = 2 ∧ k = 2 then (1 / 2 : ℚ) * P 3 0 0 l
  else if i = 2 ∧ j = 1 ∧ k = 2 then (-1 / 2 : ℚ) * P 0 3 0 l
  else if i = 2 ∧ j = 2 ∧ k = 1 then (1 / 2 : ℚ) * P 0 0 3 l
  else 0

private lemma proj_eq (P : FPS4) (x : Idx78) :
    proj78 P x =
      P x.1.1.val x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.val -
      correction P x.1.1.val x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.val := by
  simp only [proj78, correction]
  split_ifs <;> simp_all
  all_goals ring

private lemma mixed_box (P r1 r2 r3 : FPS4) (i j k l : ℕ)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (hn : ¬ (i = 2 ∧ j = 2 ∧ k = 2))
    (h1 : P 3 0 0 l = 4 * r1 0 0 0 l) (h2 : P 0 3 0 l = -4 * r2 0 0 0 l)
    (h3 : P 0 0 3 l = 4 * r3 0 0 0 l) :
    mixed r1 r2 r3 i j k l = correction P i j k l := by
  have h122 : (1 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k) ↔ (i = 1 ∧ j = 2 ∧ k = 2) := by omega
  have h212 : (2 ≤ i ∧ 1 ≤ j ∧ 2 ≤ k) ↔ (i = 2 ∧ j = 1 ∧ k = 2) := by omega
  have h221 : (2 ≤ i ∧ 2 ≤ j ∧ 1 ≤ k) ↔ (i = 2 ∧ j = 2 ∧ k = 1) := by omega
  by_cases hA : i = 1 ∧ j = 2 ∧ k = 2
  · rcases hA with ⟨rfl, rfl, rfl⟩
    norm_num [mixed_apply, correction, h1]
    ring
  by_cases hB : i = 2 ∧ j = 1 ∧ k = 2
  · rcases hB with ⟨rfl, rfl, rfl⟩
    norm_num [mixed_apply, correction, h2]
    ring
  by_cases hC : i = 2 ∧ j = 2 ∧ k = 1
  · rcases hC with ⟨rfl, rfl, rfl⟩
    norm_num [mixed_apply, correction, h3]
    ring
  simp [mixed_apply, correction, h122, h212, h221, hA, hB, hC]

private lemma samples (r0 r1 r2 r3 r4 : FPS4) (l : ℕ) (hl : l < 3) :
    evalF r0 r1 r2 r3 r4 3 0 0 l = 4 * r1 0 0 0 l ∧
    evalF r0 r1 r2 r3 r4 0 3 0 l = -4 * r2 0 0 0 l ∧
    evalF r0 r1 r2 r3 r4 0 0 3 l = 4 * r3 0 0 0 l := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [evalF_apply, f4_zero _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)] <;>
    norm_num [mulMonom, cubes_apply, mixed_apply, Nat.not_le.mpr hl]

private lemma residual_samples (P : FPS4) (l : ℕ) :
    P 3 0 0 l = 4 * q1 (residual P) 0 0 0 l ∧
    P 0 3 0 l = -4 * q2 (residual P) 0 0 0 l ∧
    P 0 0 3 l = 4 * q3 (residual P) 0 0 0 l := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [q1, q2, q3] <;> rw [residual_eq] <;> norm_num [mixed_apply] <;> ring

private lemma in_kernel (r0 r1 r2 r3 r4 : FPS4) :
    ∀ x : Idx78, proj78 (evalF r0 r1 r2 r3 r4) x = 0 := by
  rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩, hn⟩
  let T := evalF r0 r1 r2 r3 r4
  have hs := samples r0 r1 r2 r3 r4 l hl
  have hmix := mixed_box T r1 r2 r3 i j k l hi hj hk hn hs.1 hs.2.1 hs.2.2
  have hm : ¬ (2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k) := by
    change ¬ (i = 2 ∧ j = 2 ∧ k = 2) at hn
    omega
  rw [proj_eq]
  change evalF r0 r1 r2 r3 r4 i j k l - correction T i j k l = 0
  rw [evalF_apply, f4_zero _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), hmix]
  simp [mulMonom, hm, cubes_apply, Nat.not_le.mpr hi, Nat.not_le.mpr hj,
    Nat.not_le.mpr hk, Nat.not_le.mpr hl]

private lemma residual_box (P : FPS4) (h : ∀ x : Idx78, proj78 P x = 0)
    (i j k l : ℕ) (hi : i < 3) (hj : j < 3) (hk : k < 3) (hl : l < 3)
    (hn : ¬ (i = 2 ∧ j = 2 ∧ k = 2)) : residual P i j k l = 0 := by
  have hp := h ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩), hn⟩
  rw [proj_eq] at hp
  rcases residual_samples P l with ⟨h1, h2, h3⟩
  rw [residual_eq, mixed_box P _ _ _ i j k l hi hj hk hn h1 h2 h3]
  exact hp

private lemma kernel_mem (P : FPS4) (h : ∀ x : Idx78, proj78 P x = 0) : InTjurinaF P := by
  let R := residual P
  let S : FPS4 := fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l < 3 then R 2 2 2 l else 0
  have hS (i j k l : ℕ) :
      mulMonom 2 2 2 0 S i j k l = if i = 2 ∧ j = 2 ∧ k = 2 ∧ l < 3 then R 2 2 2 l else 0 := by
    simp only [mulMonom, S, Nat.zero_le, and_true, Nat.sub_zero]
    split_ifs
    all_goals first | rfl | omega
  have hP : P = fpsAdd (evalF z (q1 R) (q2 R) (q3 R) (q4 R)) (mulMonom 2 2 2 0 S) := by
    funext i j k l
    simp only [fpsAdd, evalF_apply, shift_zero, cubes_div, hS]
    simp only [mulF4, shift_zero, fpsAdd, fpsSmul, z, mul_zero, add_zero, zero_add]
    have hR : R i j k l = P i j k l - mixed (q1 R) (q2 R) (q3 R) i j k l := residual_eq P i j k l
    by_cases hbox : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3
    · by_cases hc : i = 2 ∧ j = 2 ∧ k = 2
      · rcases hc with ⟨rfl, rfl, rfl⟩
        rw [if_pos hbox, if_pos ⟨rfl, rfl, rfl, hbox.2.2.2⟩, hR]
        ring
      · have hz := residual_box P h i j k l hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2 hc
        change R i j k l = 0 at hz
        rw [hR] at hz
        rw [if_pos hbox, if_neg (by omega : ¬ (i = 2 ∧ j = 2 ∧ k = 2 ∧ l < 3))]
        exact (sub_eq_zero.mp hz).trans (by ring)
    · rw [if_neg hbox, if_neg (by omega : ¬ (i = 2 ∧ j = 2 ∧ k = 2 ∧ l < 3)), hR]
      ring
  rw [hP]
  exact add_mem ⟨z, q1 R, q2 R, q3 R, q4 R, rfl⟩ (euler_mem S)

private lemma part2 : Part2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    constructor
    · rintro ⟨r0, r1, r2, r3, r4, rfl⟩
      exact in_kernel r0 r1 r2 r3 r4
    · exact kernel_mem P
  · intro v
    let P : FPS4 := fun i j k l =>
      if h : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 ∧ ¬ (i = 2 ∧ j = 2 ∧ k = 2) then
        v ⟨(⟨i, h.1⟩, ⟨j, h.2.1⟩, ⟨k, h.2.2.1⟩, ⟨l, h.2.2.2.1⟩), h.2.2.2.2⟩
      else 0
    refine ⟨P, ?_⟩
    rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩, hn⟩
    have hP : P i j k l = v ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩), hn⟩ :=
      dif_pos ⟨hi, hj, hk, hl, hn⟩
    have h1 : P 3 0 0 l = 0 := by simp [P]
    have h2 : P 0 3 0 l = 0 := by simp [P]
    have h3 : P 0 0 3 l = 0 := by simp [P]
    rw [proj_eq]
    change P i j k l - correction P i j k l = _
    simp [hP, correction, h1, h2, h3]
  · have hm : mulMonom 2 2 2 0 (monom 0 0 0 0) = monom 2 2 2 0 := by
      funext i j k l
      simp only [mulMonom, monom, Nat.sub_zero]
      split_ifs
      all_goals first | rfl | omega
    rw [← hm]
    exact euler_mem _
  · intro h
    have hp := (part1.2.2.1 _).mp h (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)
    norm_num [proj81, monom] at hp

private lemma part3 : Part3 := by
  rintro ⟨φ, ψ, hadd, hsmul, hleft, hright⟩
  let e : (Idx81 → ℚ) ≃ₗ[ℚ] (Idx78 → ℚ) :=
    { toFun := φ
      map_add' := fun v w => funext (hadd v w)
      map_smul' := fun c v => funext (hsmul c v)
      invFun := ψ
      left_inv := hleft
      right_inv := hright }
  have hc : Fintype.card Idx81 = Fintype.card Idx78 := by
    simpa only [Module.finrank_fintype_fun_eq_card] using e.finrank_eq
  exact (by decide : Fintype.card Idx81 ≠ Fintype.card Idx78) hc

private lemma flr_add_zero (L : FilteredLocalRing) (x : L.A) : L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

private lemma add_cancel (L : FilteredLocalRing) {x y w : L.A}
    (h : L.add x w = L.add y w) : x = y := by
  simpa only [L.add_assoc, L.add_neg, flr_add_zero] using congrArg (fun t => L.add t (L.neg w)) h

private lemma flr_mul_zero (L : FilteredLocalRing) (a : L.A) : L.mul a L.zero = L.zero := by
  apply add_cancel L (w := L.mul a L.zero)
  rw [← L.left_distrib, L.zero_add, L.zero_add]

private lemma flr_mul_neg (L : FilteredLocalRing) (a b : L.A) :
    L.mul a (L.neg b) = L.neg (L.mul a b) := by
  apply add_cancel L (w := L.mul a b)
  rw [L.add_comm (L.neg (L.mul a b)), L.add_neg, ← L.left_distrib, L.add_comm (L.neg b),
    L.add_neg, flr_mul_zero]

private lemma flr_add_mul (L : FilteredLocalRing) (x y b : L.A) :
    L.mul (L.add x y) b = L.add (L.mul x b) (L.mul y b) := by
  rw [L.mul_comm _ b, L.left_distrib, L.mul_comm b x, L.mul_comm b y]

private lemma remove_multiple (L : FilteredLocalRing) {a b c q r t : L.A}
    (hr : b = L.add (L.mul a q) r) (ht : L.mul b c = L.mul a t) :
    ∃ w, L.mul r c = L.mul a w := by
  have he : r = L.add b (L.neg (L.mul a q)) := by
    rw [hr, L.add_comm (L.mul a q) r, L.add_assoc, L.add_neg, flr_add_zero]
  refine ⟨L.add t (L.neg (L.mul q c)), ?_⟩
  rw [he, flr_add_mul, ht, L.mul_comm (L.neg _) c, flr_mul_neg,
    L.mul_comm c (L.mul a q), L.mul_assoc, L.left_distrib, flr_mul_neg]

private lemma last_stage (L : FilteredLocalRing) (a b : L.A) (hb : ¬ ∃ q, b = L.mul a q) :
    ∃ k q r, b = L.add (L.mul a q) r ∧ L.inPow k r ∧
      ¬ ∃ s u, b = L.add (L.mul a s) u ∧ L.inPow (k + 1) u := by
  classical
  have hex : ∃ n, ¬ ∃ q r, b = L.add (L.mul a q) r ∧ L.inPow n r := by
    by_contra h
    push Not at h
    exact hb (L.krull_principal a b h)
  let n := Nat.find hex
  have hbad : ¬ ∃ q r, b = L.add (L.mul a q) r ∧ L.inPow n r := Nat.find_spec hex
  have hn : n ≠ 0 := by
    intro h0
    exact hbad ⟨L.zero, b, by rw [flr_mul_zero, L.zero_add], by rw [h0]; exact L.inPow_zero b⟩
  have hlt : n - 1 < Nat.find hex := by change n - 1 < n; omega
  have hgood : ∃ q r, b = L.add (L.mul a q) r ∧ L.inPow (n - 1) r := by
    by_contra hh
    exact Nat.find_min hex hlt hh
  rcases hgood with ⟨q, r, hr, hp⟩
  exact ⟨n - 1, q, r, hr, hp, by rw [show n - 1 + 1 = n by omega]; exact hbad⟩

private lemma part4 : Part4 := by
  classical
  intro L a d ha b c ⟨t, hbc⟩
  by_contra h
  rcases last_stage L a b (fun hb => h (Or.inl hb)) with ⟨k, q, r, hr, hkr, hkb⟩
  rcases last_stage L a c (fun hc => h (Or.inr hc)) with ⟨l, s, u, hu, hlu, hlc⟩
  rcases remove_multiple L hr hbc with ⟨v, hv⟩
  rcases remove_multiple L hu (by rw [L.mul_comm c r, hv]) with ⟨w, hw⟩
  have hp : L.mul r u = L.mul a w := (L.mul_comm r u).trans hw
  rcases ha.2.2 k l r u hkr hlu ⟨w, L.zero, by rw [hp, flr_add_zero], L.zero_inPow _⟩ with
    ⟨p, x, hx, hpow⟩ | ⟨p, x, hx, hpow⟩
  · exact hkb ⟨L.add q p, x, by rw [hr, hx, L.left_distrib, L.add_assoc], hpow⟩
  · exact hlc ⟨L.add s p, x, by rw [hu, hx, L.left_distrib, L.add_assoc], hpow⟩

end OMA.S_mo_115633.Aux

theorem OMA.solution : type_of% @OMA.S_mo_115633.main :=
  ⟨OMA.S_mo_115633.Aux.part1, OMA.S_mo_115633.Aux.part2,
   OMA.S_mo_115633.Aux.part3, OMA.S_mo_115633.Aux.part4⟩
