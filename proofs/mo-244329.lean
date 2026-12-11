import OMAStatements.S_mo_244329
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.HyperellProof

open OMA.S_mo_244329

variable {k : Type} [Field k]

private theorem scale_form (g : ℕ) (f : Fin (2 * g + 3) → k) (p : k × k) (t : k) :
    evalBinaryForm g f (t * p.1, t * p.2) = t ^ (2 * g + 2) * evalBinaryForm g f p := by
  unfold evalBinaryForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have hn : i.val + (2 * g + 2 - i.val) = 2 * g + 2 := by omega
  simp only [mul_pow]
  calc
    _ = (t ^ i.val * t ^ (2 * g + 2 - i.val)) *
        (f i * p.1 ^ i.val * p.2 ^ (2 * g + 2 - i.val)) := by ac_rfl
    _ = _ := by rw [← pow_add, hn]

private theorem scale_curve {g : ℕ} {f : Fin (2 * g + 3) → k} {p q : k × k × k}
    (h : WProjEq g p q) (hp : OnHyperellCurve g f p) : OnHyperellCurve g f q := by
  obtain ⟨t, ht, hx, hz, hy⟩ := h
  obtain ⟨hn, he⟩ := hp
  refine ⟨?_, ?_⟩
  · rw [hx, hz]
    exact hn.imp (mul_ne_zero ht) (mul_ne_zero ht)
  · rw [hy, mul_pow, ← pow_mul, he, hx, hz, scale_form g f (p.1, p.2.1) t]
    rw [show (g + 1) * 2 = 2 * g + 2 by omega]

private theorem scale_unique {x z s t : k} (h : x ≠ 0 ∨ z ≠ 0)
    (hx : s * x = t * x) (hz : s * z = t * z) : s = t :=
  h.elim (fun h => mul_right_cancel₀ h hx) (fun h => mul_right_cancel₀ h hz)

private theorem neg_ne_self (h2 : (2 : k) ≠ 0) {y : k} (hy : y ≠ 0) : -y ≠ y := by
  intro h
  apply mul_ne_zero h2 hy
  linear_combination -h

private theorem inv_not_fixed (h2 : (2 : k) ≠ 0) (g : ℕ) (p : k × k × k)
    (hp : p.1 ≠ 0 ∨ p.2.1 ≠ 0) (hy : p.2.2 ≠ 0) :
    ¬ WProjEq g p (hyperellInv p) := by
  rintro ⟨t, _, hx, hz, h⟩
  have ht : 1 = t := scale_unique hp (by simpa [hyperellInv] using hx)
    (by simpa [hyperellInv] using hz)
  subst t
  exact neg_ne_self h2 hy (by simpa [hyperellInv] using h)

private theorem neg_action (p : k × k × k) :
    sl2ActWProj (mat2NegOne k) p = (-p.1, -p.2.1, p.2.2) := by
  simp [sl2ActWProj, mat2NegOne]

private theorem neg_mul_action (A : Mat2 k) (p : k × k × k) :
    sl2ActWProj (mat2Mul (mat2NegOne k) A) p =
      (-(sl2ActWProj A p).1, -(sl2ActWProj A p).2.1, (sl2ActWProj A p).2.2) := by
  simp [sl2ActWProj, mat2Mul, mat2NegOne, add_comm]

private theorem odd_scale {g : ℕ} (hg : Odd g) (p : k × k × k) :
    WProjEq g p (-p.1, -p.2.1, p.2.2) :=
  ⟨-1, by simp, by simp, by simp, by simp [hg.add_one.neg_one_pow]⟩

private theorem even_scale {g : ℕ} (hg : Even g) (p : k × k × k) :
    WProjEq g (hyperellInv p) (sl2ActWProj (mat2NegOne k) p) := by
  rw [neg_action]
  exact ⟨-1, by simp, by simp [hyperellInv], by simp [hyperellInv],
    by simp [hyperellInv, hg.add_one.neg_one_pow]⟩

private theorem even_not_fixed (h2 : (2 : k) ≠ 0) {g : ℕ} (hg : Even g)
    (p : k × k × k) (hp : p.1 ≠ 0 ∨ p.2.1 ≠ 0) (hy : p.2.2 ≠ 0) :
    ¬ WProjEq g p (sl2ActWProj (mat2NegOne k) p) := by
  rw [neg_action]
  rintro ⟨t, _, hx, hz, h⟩
  have ht : -1 = t := scale_unique hp (by simpa using hx) (by simpa using hz)
  subst t
  exact neg_ne_self h2 hy (by simpa [hg.add_one.neg_one_pow] using h.symm)

omit [Field k] in
private theorem mat_ext {A B : Mat2 k} (ha : A.a = B.a) (hb : A.b = B.b)
    (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A
  cases B
  simp_all

private def upper (s : k) : Mat2 k := ⟨1, s, 0, 1⟩
private def lower (s : k) : Mat2 k := ⟨1, 0, s, 1⟩
private def diagonal (s : k) : Mat2 k := ⟨s, 0, 0, s⁻¹⟩

private theorem upper_sl (s : k) : IsSL2 (upper s) := by simp [IsSL2, upper]
private theorem lower_sl (s : k) : IsSL2 (lower s) := by simp [IsSL2, lower]
private theorem diagonal_sl {s : k} (hs : s ≠ 0) : IsSL2 (diagonal s) := by
  simpa [IsSL2, diagonal] using mul_inv_cancel₀ hs

private theorem mul_sl {A B : Mat2 k} (hA : IsSL2 A) (hB : IsSL2 B) :
    IsSL2 (mat2Mul A B) := by
  unfold IsSL2 at *
  calc
    _ = (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) := by dsimp [mat2Mul]; ring
    _ = 1 := by rw [hA, hB, one_mul]

private theorem char_ne_zero {χ : Mat2 k → k} (hχ : IsSL2Char χ)
    (A : Mat2 k) (hA : IsSL2 A) : χ A ≠ 0 := by
  let B : Mat2 k := ⟨A.d, -A.b, -A.c, A.a⟩
  change A.a * A.d - A.b * A.c = 1 at hA
  have hB : IsSL2 B := by
    dsimp [IsSL2, B]
    linear_combination hA
  have hm : mat2Mul A B = mat2One k := by
    apply mat_ext <;> dsimp [mat2Mul, B, mat2One]
    · linear_combination hA
    · ring
    · ring
    · linear_combination hA
  intro hz
  have h := hχ.2 A B hA hB
  rw [hm, hχ.1, hz, zero_mul] at h
  exact one_ne_zero h

private theorem char_trivial (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (χ : Mat2 k → k) (hχ : IsSL2Char χ) (A : Mat2 k) (hA : IsSL2 A) : χ A = 1 := by
  let D := diagonal (2 : k)
  have hD : IsSL2 D := diagonal_sl h2
  have hχD := char_ne_zero hχ D hD
  have hunip (t : k) : χ (upper t) = 1 ∧ χ (lower t) = 1 := by
    let s := t / 3
    have hs : s * 3 = t := div_mul_cancel₀ t h3
    have hs' : s + t = 2 * s * 2 := by linear_combination -hs
    have hm : 2 * s = (s + t) * (2 : k)⁻¹ := by
      rw [hs', mul_assoc, mul_inv_cancel₀ h2, mul_one]
    have hu : mat2Mul D (upper s) = mat2Mul (upper (s + t)) D := by
      apply mat_ext <;> simp [mat2Mul, D, diagonal, upper, hm]
    have hl : mat2Mul (lower s) D = mat2Mul D (lower (s + t)) := by
      apply mat_ext <;> simp [mat2Mul, D, diagonal, lower]
      simpa only [mul_comm] using hm
    have huu : mat2Mul (upper s) (upper t) = upper (s + t) := by
      apply mat_ext <;> simp [mat2Mul, upper, add_comm]
    have hll : mat2Mul (lower s) (lower t) = lower (s + t) := by
      apply mat_ext <;> simp [mat2Mul, lower, add_comm]
    have hcU : χ (upper s) = χ (upper (s + t)) := by
      apply mul_right_cancel₀ hχD
      rw [mul_comm (χ (upper s)), ← hχ.2 _ _ hD (upper_sl s), hu,
        hχ.2 _ _ (upper_sl (s + t)) hD]
    have hcL : χ (lower s) = χ (lower (s + t)) := by
      apply mul_right_cancel₀ hχD
      rw [← hχ.2 _ _ (lower_sl s) hD, hl, hχ.2 _ _ hD (lower_sl (s + t)), mul_comm]
    rw [← huu, hχ.2 _ _ (upper_sl s) (upper_sl t)] at hcU
    rw [← hll, hχ.2 _ _ (lower_sl s) (lower_sl t)] at hcL
    constructor
    · apply mul_left_cancel₀ (char_ne_zero hχ _ (upper_sl s))
      simpa only [mul_one] using hcU.symm
    · apply mul_left_cancel₀ (char_ne_zero hχ _ (lower_sl s))
      simpa only [mul_one] using hcL.symm
  have mul_one_char {B C : Mat2 k} (hB : IsSL2 B) (hC : IsSL2 C)
      (eB : χ B = 1) (eC : χ C = 1) : χ (mat2Mul B C) = 1 := by
    rw [hχ.2 _ _ hB hC, eB, eC, one_mul]
  have hdiag (a : k) (ha : a ≠ 0) : χ (diagonal a) = 1 := by
    let B := mat2Mul (upper (a - 1)) (lower 1)
    let C := mat2Mul B (upper (a⁻¹ - 1))
    have hB : IsSL2 B := mul_sl (upper_sl _) (lower_sl _)
    have hC : IsSL2 C := mul_sl hB (upper_sl _)
    have hB' : χ B = 1 :=
      mul_one_char (upper_sl _) (lower_sl _) (hunip _).1 (hunip _).2
    have hC' : χ C = 1 := mul_one_char hB (upper_sl _) hB' (hunip _).1
    have hm : mat2Mul C (lower (-a)) = diagonal a := by
      have h := mul_inv_cancel₀ ha
      apply mat_ext <;> dsimp [mat2Mul, B, C, upper, lower, diagonal]
      · linear_combination -a * h
      · linear_combination h
      · linear_combination -h
      · ring
    rw [← hm]
    exact mul_one_char hC (lower_sl _) hC' (hunip _).2
  have gauss (B : Mat2 k) (hB : IsSL2 B) (hb : B.a ≠ 0) : χ B = 1 := by
    let L := lower (B.c / B.a)
    let E := diagonal B.a
    let U := upper (B.b / B.a)
    have hE : IsSL2 E := diagonal_sl hb
    have hm : mat2Mul (mat2Mul L E) U = B := by
      change B.a * B.d - B.b * B.c = 1 at hB
      have hc := div_mul_cancel₀ B.c hb
      have hba : B.a * (B.b / B.a) = B.b := by rw [mul_comm, div_mul_cancel₀ _ hb]
      apply mat_ext <;> simp [mat2Mul, L, E, U, upper, lower, diagonal, hc, hba]
      apply mul_left_cancel₀ hb
      rw [mul_add, ← mul_assoc, mul_comm B.a B.c, mul_assoc B.c,
        hba, mul_inv_cancel₀ hb]
      linear_combination -hB
    rw [← hm]
    exact mul_one_char (mul_sl (lower_sl _) hE) (upper_sl _)
      (mul_one_char (lower_sl _) hE (hunip _).2 (hdiag B.a hb)) (hunip _).1
  by_cases ha : A.a = 0
  · have hc : A.c ≠ 0 := by
      intro hc
      simp [IsSL2, ha, hc] at hA
    have hb : (mat2Mul (upper 1) A).a ≠ 0 := by
      simpa [mat2Mul, upper, ha] using hc
    have h := gauss _ (mul_sl (upper_sl 1) hA) hb
    rwa [hχ.2 _ _ (upper_sl 1) hA, (hunip 1).1, one_mul] at h
  · exact gauss A hA ha

end OMA.HyperellProof

open OMA.S_mo_244329 OMA.HyperellProof in
theorem OMA.solution : type_of% @OMA.S_mo_244329.main := by
  intro k _ _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g f
    refine ⟨fun _ _ => scale_curve, ?_, ?_, inv_not_fixed h2 g⟩
    · rintro p ⟨hp, h⟩
      exact ⟨hp, by simpa [hyperellInv, pow_two] using h⟩
    · intro p
      simp [hyperellInv]
  · intro g f p
    have h : Even (2 * g + 2) := ⟨g + 1, by omega⟩
    simpa [h.neg_one_pow] using (scale_form g f p (-1))
  · intro g
    refine ⟨⟨?_, ?_⟩, ?_, even_scale, even_not_fixed h2⟩
    · intro hg p
      rw [neg_action]
      exact odd_scale hg p
    · intro h
      rcases Nat.even_or_odd g with he | ho
      · exact False.elim (even_not_fixed h2 he (1, 0, 1) (Or.inl one_ne_zero)
          one_ne_zero (h (1, 0, 1)))
      · exact ho
    · intro hg A p
      rw [neg_mul_action]
      exact odd_scale hg _
  · intro h3
    refine ⟨char_trivial h2 h3, ?_⟩
    intro g hg χ hχ p hp hy
    have hneg : IsSL2 (mat2NegOne k) := by simp [IsSL2, mat2NegOne]
    have hact : sl2TwistedAct χ (mat2NegOne k) p = sl2ActWProj (mat2NegOne k) p := by
      simp [sl2TwistedAct, sl2ActWProj, char_trivial h2 h3 χ hχ _ hneg]
    rw [hact]
    exact ⟨even_scale hg p, even_not_fixed h2 hg p hp hy⟩
