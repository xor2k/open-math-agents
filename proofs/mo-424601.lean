import OMAStatements.S_mo_424601
import Mathlib

open Polynomial

open private OMA.S_mo_424601.Cells OMA.S_mo_424601.isStandard OMA.S_mo_424601.majorIndex
  OMA.S_mo_424601.tableauPolynomial OMA.S_mo_424601.qInteger OMA.S_mo_424601.qChoose
  from OMAStatements.S_mo_424601

namespace OMA.Mo424601

noncomputable section

private abbrev P := Polynomial ℂ
private def p (i : ℕ) : P := 1 - X ^ i
private def fac : ℕ → P
  | 0 => 1
  | i + 1 => fac i * p (i + 1)

private theorem p_ne {i : ℕ} (hi : 0 < i) : p i ≠ 0 := by
  rw [p, ← neg_sub, neg_ne_zero]
  simpa using (Polynomial.X_pow_sub_C_ne_zero (R := ℂ) hi (1 : ℂ))

private theorem fac_ne (i : ℕ) : fac i ≠ 0 := by
  induction i with
  | zero => simp [fac]
  | succ i ih => exact mul_ne_zero ih (p_ne (by omega))

private theorem q_zero (m : ℕ) : OMA.S_mo_424601.qChoose m 0 = 1 := by cases m <;> rfl

private theorem q_out : ∀ m k : ℕ, m < k → OMA.S_mo_424601.qChoose m k = 0
  | 0, k+1, _ => by rfl
  | m+1, k+1, h => by
    rw [show OMA.S_mo_424601.qChoose (m+1) (k+1) = OMA.S_mo_424601.qChoose m (k+1) + X^(m-k)*OMA.S_mo_424601.qChoose m k from rfl,
        q_out m (k+1) (by omega), q_out m k (by omega)]
    ring
  | _, 0, h => by omega

private theorem q_diag (m : ℕ) : OMA.S_mo_424601.qChoose m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change OMA.S_mo_424601.qChoose m (m+1) + X ^ (m-m) * OMA.S_mo_424601.qChoose m m = 1
    rw [q_out m _ (by omega), ih]
    simp

private abbrev G (a b : ℕ) : P := OMA.S_mo_424601.qChoose (a + b) b

private theorem g_step (a b : ℕ) :
    G (a+1) (b+1) = G a (b+1) + X^(a+1) * G (a+1) b := by
  change OMA.S_mo_424601.qChoose (a+1+(b+1)) (b+1) =
    OMA.S_mo_424601.qChoose (a+(b+1)) (b+1) + X^(a+1) * OMA.S_mo_424601.qChoose (a+1+b) b
  rw [show a+1+(b+1) = (a+1+b)+1 by omega, show a+(b+1) = a+1+b by omega]
  change OMA.S_mo_424601.qChoose (a+1+b) (b+1) + X^(a+1+b-b)*OMA.S_mo_424601.qChoose (a+1+b) b = _
  rw [show a+1+b-b = a+1 by omega]

-- adapted from `gaussianBinom_mul_qPochhammer_eq` in proofs/oeis-a258655.lean.
private theorem g_product : ∀ a b : ℕ, G a b * (fac a * fac b) = fac (a+b)
  | 0, b => by simp [G, fac, q_diag]
  | a+1, 0 => by simp [G, q_zero, fac]
  | a+1, b+1 => by
    have h₁ := g_product a (b+1)
    have h₂ := g_product (a+1) b
    rw [g_step]
    calc
      _ = (G a (b+1) * (fac a * fac (b+1))) * p (a+1) +
          X^(a+1) * (G (a+1) b * (fac (a+1) * fac b)) * p (b+1) := by
        simp only [fac]
        ring
      _ = _ := by
        rw [h₁, h₂, show a+(b+1) = a+1+b by omega,
            show a+1+(b+1) = (a+1+b)+1 by omega, fac]
        simp only [p, show a+1+b+1 = (a+1)+(b+1) by omega, pow_add X (a+1) (b+1)]
        ring
termination_by a b => a+b

private theorem g_symm (a b : ℕ) : G a b = G b a := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne a) (fac_ne b))
  rw [g_product, mul_comm (fac a), g_product, Nat.add_comm]

private theorem g_grow (a b : ℕ) :
    p (a+1) * G (a+1) b = p (a+b+1) * G a b := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne a) (fac_ne b))
  calc
    _ = G (a+1) b * (fac (a+1) * fac b) := by simp only [fac]; ring
    _ = _ := by
      rw [g_product, show a+1+b = (a+b)+1 by omega, fac]
      rw [mul_assoc, g_product, mul_comm]

private theorem g_pascal (a b : ℕ) :
    G (a+1) (b+1) = G a (b+1) + G (a+1) b + (X^(a+b+1)-1)*G a b := by
  rw [g_step]
  have h := g_grow a b
  unfold p at h
  linear_combination -h

private def correction (n : ℕ) : P := if 2 ≤ n then OMA.S_mo_424601.qChoose (3*n) (n-2) else 0

private theorem correction_mul (n : ℕ) (hn : 0 < n) :
    (p (2*n+1) * p (2*n+2)) * correction n = (p n * p (n-1)) * G (2*n) n := by
  by_cases h : 2 ≤ n
  · apply mul_right_cancel₀ (mul_ne_zero (fac_ne (2*n)) (fac_ne (n-2)))
    have ha := g_product (2*n) n
    have hb := g_product (2*n+2) (n-2)
    have hf : fac n = fac (n-2) * p (n-1) * p n := by
      conv_lhs => rw [show n = (n-2)+1+1 by omega, fac, fac]
      rw [show n-2+1 = n-1 by omega, show n-1+1 = n by omega]
    have hg : fac (2*n+2) = fac (2*n) * p (2*n+1) * p (2*n+2) := rfl
    rw [hf] at ha
    rw [hg, show 2*n+2+(n-2) = 2*n+n by omega] at hb
    simp only [correction, if_pos h]
    rw [show OMA.S_mo_424601.qChoose (3*n) (n-2) = G (2*n+2) (n-2) by unfold G; congr 1; omega]
    linear_combination hb - ha
  · have : n = 1 := by omega
    subst n
    simp [correction, p]

-- The forest polynomial is the first Gaussian binomial minus the second shifted by n+2.
private theorem forest_identity (n : ℕ) (hn : 0 < n) :
    OMA.S_mo_424601.qInteger (2*n+2) * (G (2*n) n - X^(n+2)*correction n) =
      OMA.S_mo_424601.qInteger (n+2) * OMA.S_mo_424601.qChoose (3*n+1) n := by
  have hi (m : ℕ) : OMA.S_mo_424601.qInteger m * (1 - X) = p m := by
    unfold p
    change (∑ j ∈ Finset.range m, (X : P)^j) * (1-X) = _
    rw [show (1-X : P) = -(X-1) by ring, mul_neg, geom_sum_mul]
    ring
  apply mul_right_cancel₀ (p_ne (i := 1) (by decide))
  rw [show p 1 = (1-X : P) by simp [p]]
  rw [mul_right_comm (OMA.S_mo_424601.qInteger (2*n+2)), mul_right_comm (OMA.S_mo_424601.qInteger (n+2)), hi, hi]
  apply mul_left_cancel₀ (p_ne (i := 2*n+1) (by omega))
  have hg := g_grow (2*n) n
  rw [show 2*n+n+1 = 3*n+1 by omega] at hg
  have hg' : p (2*n+1) * OMA.S_mo_424601.qChoose (3*n+1) n = p (3*n+1) * G (2*n) n := by
    simpa only [G, show 2*n+1+n = 3*n+1 by omega] using hg
  have hp :
      p (2*n+1) * p (2*n+2) - X^(n+2) * (p n * p (n-1)) =
        p (n+2) * p (3*n+1) := by
    unfold p
    rw [show 2*n+1 = (n-1)+(n-1)+3 by omega,
        show 2*n+2 = (n-1)+(n-1)+4 by omega,
        show 3*n+1 = (n-1)+(n-1)+(n-1)+4 by omega,
        show n+2 = (n-1)+3 by omega]
    have he : (X : P)^n = X^(n-1)*X := by
      conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
    simp only [he, pow_add]
    ring
  calc
    _ = (p (2*n+1) * p (2*n+2)) * G (2*n) n -
        X^(n+2) * ((p (2*n+1) * p (2*n+2)) * correction n) := by ring
    _ = (p (2*n+1) * p (2*n+2) - X^(n+2) * (p n * p (n-1))) * G (2*n) n := by
      rw [correction_mul n hn]
      ring
    _ = _ := by rw [hp, mul_assoc, ← hg']; ring

-- A word records the row of each entry, with true denoting the bottom row.
private def bottomCount {m : ℕ} (w : Fin m → Bool) (i : ℕ) : ℕ :=
  ∑ j : Fin m, if (j : ℕ) < i ∧ w j = true then 1 else 0

private def valid {m : ℕ} (w : Fin m → Bool) : Prop :=
  ∀ i ≤ m, 2 * bottomCount w i ≤ i + 1

private def predecessor {m : ℕ} (i : Fin m) : Fin m :=
  ⟨i.val-1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

private def wordMajor {m : ℕ} (w : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if 0 < i.val ∧ w (predecessor i) = false ∧ w i = true then i.val else 0

private def wordLast {m : ℕ} (w : Fin m → Bool) : Bool :=
  if h : 0 < m then w ⟨m-1, by omega⟩ else true

private theorem bottomCount_snoc {m : ℕ} (w : Fin m → Bool) (c : Bool) (i : ℕ) :
    bottomCount (Fin.snoc w c) i = bottomCount w i + (if m < i ∧ c = true then 1 else 0) := by
  simp only [bottomCount, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.snoc_castSucc,
    Fin.val_last, Fin.snoc_last]

private theorem valid_snoc {m : ℕ} (w : Fin m → Bool) (c : Bool) :
    valid (Fin.snoc w c) ↔ valid w ∧
      2 * (bottomCount w m + (if c = true then 1 else 0)) ≤ m+2 := by
  have hcount : bottomCount w (m+1) = bottomCount w m := by
    apply Finset.sum_congr rfl
    intro j _
    simp [j.isLt, show j.val < m+1 by omega]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa [bottomCount_snoc, show ¬m < i by omega] using h i (by omega)
    · simpa [bottomCount_snoc, hcount] using h (m+1) (by omega)
  · rintro ⟨h, hm⟩ i hi
    by_cases hl : i ≤ m
    · simpa [bottomCount_snoc, show ¬m < i by omega] using h i hl
    · have : i = m+1 := by omega
      subst i
      simpa [bottomCount_snoc, hcount] using hm

private theorem wordMajor_snoc {m : ℕ} (w : Fin m → Bool) (c : Bool) :
    wordMajor (Fin.snoc w c) =
      wordMajor w + if wordLast w = false ∧ c = true then m else 0 := by
  unfold wordMajor
  rw [Fin.sum_univ_castSucc]
  have hp (i : Fin m) : predecessor i.castSucc = (predecessor i).castSucc := rfl
  simp only [hp, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  congr 1
  by_cases hm : m = 0
  · simp [hm]
  · have hpos : 0 < m := by omega
    have hp' : predecessor (Fin.last m) = (⟨m-1, by omega⟩ : Fin m).castSucc := rfl
    rw [hp', Fin.snoc_castSucc, wordLast, dif_pos hpos]
    simp only [hpos, true_and]

open Classical in
private def mass {m : ℕ} (b : ℕ) (w : Fin m → Bool) : P :=
  if valid w ∧ bottomCount w m = b then X ^ wordMajor w else 0

private def W (m b : ℕ) : P := ∑ w : Fin m → Bool, mass b w

private theorem mass_snoc {m b : ℕ} (w : Fin m → Bool) (c : Bool)
    (h : 2 * (b + (if c = true then 1 else 0)) ≤ m+2) :
    mass (b + (if c = true then 1 else 0)) (Fin.snoc w c) =
      (if wordLast w = false ∧ c = true then X^m else 1) * mass b w := by
  classical
  have hiff :
      (valid (Fin.snoc w c) ∧ bottomCount (Fin.snoc w c) (m+1) =
        b + (if c = true then 1 else 0)) ↔ (valid w ∧ bottomCount w m = b) := by
    have hx : bottomCount w (m+1) = bottomCount w m := by
      apply Finset.sum_congr rfl
      intro j _
      simp [j.isLt, show j.val < m+1 by omega]
    rw [valid_snoc, bottomCount_snoc, hx]
    simp only [Nat.lt_succ_self, true_and, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨⟨hv, _⟩, hc⟩
      exact ⟨hv, hc⟩
    · rintro ⟨hv, hc⟩
      exact ⟨⟨hv, hc ▸ h⟩, hc⟩
  simp only [mass, hiff, wordMajor_snoc]
  split
  · split <;> simp_all [pow_add, mul_comm]
  · simp

private theorem sum_snoc {m : ℕ} (f : (Fin (m+1) → Bool) → P) :
    ∑ w, f w = (∑ w : Fin m → Bool, f (Fin.snoc w true)) +
      (∑ w : Fin m → Bool, f (Fin.snoc w false)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem mass_true_zero {m : ℕ} (w : Fin m → Bool) :
    mass 0 (Fin.snoc w true) = 0 := by
  classical
  simp [mass, bottomCount_snoc]

private theorem mass_false {m b : ℕ} (w : Fin m → Bool) (h : 2*b ≤ m+2) :
    mass b (Fin.snoc w false) = mass b w := by
  simpa using (mass_snoc (b := b) w false (by simpa using h))

private theorem mass_true {m b : ℕ} (w : Fin m → Bool) (h : 2*(b+1) ≤ m+2) :
    mass (b+1) (Fin.snoc w true) =
      (if wordLast w = false then X^m else 1) * mass b w := by
  simpa using (mass_snoc (b := b) w true (by simpa using h))

private theorem W_zero (m : ℕ) : W m 0 = 1 := by
  induction m with
  | zero => simp [W, mass, valid, bottomCount, wordMajor]
  | succ m ih =>
    simpa [W, sum_snoc, mass_true_zero, mass_false (b := 0) (h := by omega)] using ih

private theorem W_one_one : W 1 1 = 1 := by
  classical
  rw [W, sum_snoc]
  have htrue (w : Fin 0 → Bool) : mass 1 (Fin.snoc w true) = 1 := by
    have h := mass_true (m := 0) (b := 0) w (by omega)
    simpa [mass, valid, bottomCount, wordMajor] using h
  have hfalse (w : Fin 0 → Bool) : mass 1 (Fin.snoc w false) = 0 := by
    have h := mass_false (m := 0) (b := 1) w (by omega)
    simpa [mass, bottomCount] using h
  simp [htrue, hfalse]

private theorem W_out (m b : ℕ) (hb : m+1 < 2*b) : W m b = 0 := by
  classical
  unfold W
  apply Finset.sum_eq_zero
  intro w _
  rw [mass, if_neg]
  rintro ⟨h, hc⟩
  have := h m le_rfl
  omega

-- Appending a bottom entry adds a descent precisely when the preceding entry is on top.
private theorem W_step (m b : ℕ) (hb : 2*(b+1) ≤ m+3) :
    W (m+2) (b+1) = W (m+1) (b+1) + W (m+1) b + (X^(m+1)-1)*W m b := by
  have hl : ∀ w : Fin (m+1) → Bool, mass (b+1) (Fin.snoc w false) = mass (b+1) w :=
    fun w => mass_false w hb
  simp only [W, sum_snoc (m := m+1), hl, mass_true (h := hb)]
  have hf : ∀ w : Fin m → Bool, wordLast (Fin.snoc w false) = false := by
    intro w
    rw [wordLast, dif_pos (by omega)]
    exact Fin.snoc_last _ _
  have ht : ∀ w : Fin m → Bool, wordLast (Fin.snoc w true) = true := by
    intro w
    rw [wordLast, dif_pos (by omega)]
    exact Fin.snoc_last _ _
  have hb' : 2*b ≤ m+2 := by omega
  rw [sum_snoc, sum_snoc (f := mass b)]
  simp only [hf, ht, Bool.true_eq_false, if_false, if_true, one_mul, mass_false (h := hb'),
    ← Finset.mul_sum]
  ring

private def shifted (a b : ℕ) : P := if 2 ≤ b then G (a+2) (b-2) else 0

private theorem shifted_pascal (a b : ℕ) :
    shifted (a+1) (b+1) = shifted a (b+1) + shifted (a+1) b +
      (X^(a+b+1)-1)*shifted a b := by
  rcases b with _ | _ | b
  · simp [shifted]
  · simp [shifted, G, q_zero]
  · simpa [shifted, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using g_pascal (a+2) b

-- The second Gaussian binomial enforces the ballot boundary.
private theorem W_formula (a b : ℕ) (h : b ≤ a+2) :
    W (a+b) b = G a b - shifted a b := by
  by_cases he : b = a+2
  · subst b
    rw [W_out _ _ (by omega), shifted, if_pos (by omega), show a+2-2=a by omega,
      g_symm a (a+2), sub_self]
  cases a with
  | zero =>
    have hb : b < 2 := by omega
    interval_cases b
    · simp [W_zero, G, q_zero, shifted]
    · simp [W_one_one, G, q_diag, shifted]
  | succ a =>
    cases b with
    | zero => simp [W_zero, G, q_zero, shifted]
    | succ b =>
      have hsum : a+1+(b+1) = a+b+2 := by omega
      rw [show a.succ+b.succ = a+b+2 by omega,
        W_step _ _ (by omega), show a+b+1 = a+(b+1) by omega]
      rw [W_formula a (b+1) (by omega),
          show a+(b+1) = (a+1)+b by omega, W_formula (a+1) b (by omega),
          W_formula a b (by omega)]
      rw [g_pascal, shifted_pascal]
      ring
termination_by a+b

private def rowSet {m : ℕ} (w : Fin m → Bool) (c : Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => w i = c

private def rowBefore {m : ℕ} (w : Fin m → Bool) (c : Bool) (i : Fin m) : ℕ :=
  ((rowSet w c).filter fun j => j < i).card

private theorem bottomCount_eq {m : ℕ} (w : Fin m → Bool) (i : ℕ) :
    bottomCount w i = ((rowSet w true).filter fun j => j.val < i).card := by
  rw [rowSet, Finset.filter_filter, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => by simp [and_comm]

private theorem bottomBefore {m : ℕ} (w : Fin m → Bool) (i : Fin m) :
    bottomCount w i = rowBefore w true i := bottomCount_eq w i

private theorem bottomTotal {m : ℕ} (w : Fin m → Bool) :
    bottomCount w m = (rowSet w true).card := by
  rw [bottomCount_eq]
  congr 1
  exact Finset.filter_true_of_mem fun j _ => j.isLt

private theorem rowBefore_add {m : ℕ} (w : Fin m → Bool) (i : Fin m) :
    rowBefore w false i + rowBefore w true i = i := by
  have he (c : Bool) : (rowSet w c).filter (fun j => j < i) =
      (Finset.Iio i).filter (fun j => w j = c) := by
    ext j
    simp [rowSet, and_comm]
  rw [rowBefore, rowBefore, he, he, ← Fin.card_Iio i]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Iio i) (fun j => w j = false)
  simpa using h

private theorem bottomCount_next {m : ℕ} (w : Fin m → Bool) (i : Fin m) :
    bottomCount w (i.val+1) = bottomCount w i + (if w i = true then 1 else 0) := by
  have he :
      (rowSet w true).filter (fun j => j.val < i.val+1) =
        ((rowSet w true).filter (fun j => j.val < i.val)) ∪
          (if w i = true then {i} else ∅) := by
    ext j
    have hj : j.val < i.val+1 ↔ j.val < i.val ∨ j = i := by
      rw [Fin.ext_iff]
      omega
    by_cases hw : w i = true
    · simp only [Finset.mem_filter, rowSet, Finset.mem_univ, true_and,
        if_pos hw, Finset.mem_union, Finset.mem_singleton, hj]
      constructor
      · rintro ⟨h, hlt | rfl⟩
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr rfl
      · rintro (⟨h, hlt⟩ | rfl)
        · exact ⟨h, Or.inl hlt⟩
        · exact ⟨hw, Or.inr rfl⟩
    · simp only [Finset.mem_filter, rowSet, Finset.mem_univ, true_and,
        if_neg hw, Finset.union_empty, hj]
      constructor
      · rintro ⟨h, hlt | rfl⟩
        · exact ⟨h, hlt⟩
        · exact (hw h).elim
      · rintro ⟨h, hlt⟩
        exact ⟨h, Or.inl hlt⟩
  rw [bottomCount_eq, he, bottomCount_eq]
  by_cases hw : w i = true
  · rw [if_pos hw, if_pos hw, Finset.union_singleton, Finset.card_insert_of_notMem]
    simp
  · simp [hw]

private theorem valid_iff {m : ℕ} (w : Fin m → Bool) :
    valid w ↔ ∀ i : Fin m, w i = true → 2 * bottomCount w i ≤ i := by
  constructor
  · intro h i hi
    have hx := h (i.val+1) (by omega)
    rw [bottomCount_next, if_pos hi] at hx
    omega
  · intro h j
    induction j with
    | zero => simp [bottomCount]
    | succ j ih =>
      intro hj
      let i : Fin m := ⟨j, by omega⟩
      change 2 * bottomCount w (i.val+1) ≤ i.val+1+1
      rw [bottomCount_next]
      by_cases hw : w i = true
      · have := h i hw
        rw [if_pos hw]
        omega
      · have := ih (by omega)
        rw [if_neg hw]
        dsimp [i]
        omega

private theorem rowBefore_image {m k : ℕ} {w : Fin m → Bool} {c : Bool}
    {f : Fin k → Fin m} (hf : Function.Injective f)
    (hr : ∀ i, w i = c ↔ i ∈ Set.range f) (i : Fin m) :
    rowBefore w c i = ((Finset.univ : Finset (Fin k)).filter fun j => f j < i).card := by
  unfold rowBefore
  have h :
      ((Finset.univ : Finset (Fin k)).filter fun j => f j < i).image f =
        (rowSet w c).filter fun j => j < i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, rowSet, hr,
      Set.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, hk⟩
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, hk, rfl⟩
  rw [← h, Finset.card_image_of_injective _ hf]

private theorem rowBefore_rank {m k : ℕ} {w : Fin m → Bool} {c : Bool}
    {f : Fin k → Fin m} (hf : StrictMono f)
    (hr : ∀ i, w i = c ↔ i ∈ Set.range f) (j : Fin k) :
    rowBefore w c (f j) = j := by
  rw [rowBefore_image hf.injective hr, ← Fin.card_Iio j]
  congr 1
  ext i
  simp [hf.lt_iff_lt]

private theorem rowBefore_gt {m k : ℕ} {w : Fin m → Bool} {c : Bool}
    {f : Fin k → Fin m} (hf : StrictMono f)
    (hr : ∀ i, w i = c ↔ i ∈ Set.range f) (j : Fin k) (i : Fin m) :
    f j < i ↔ j.val < rowBefore w c i := by
  rw [rowBefore_image hf.injective hr]
  constructor
  · intro h
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun l => f l < i) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt
        (hf.monotone (Finset.mem_Iic.mp hl)) h⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    omega
  · intro h
    by_contra hh
    have hsub : Finset.univ.filter (fun l => f l < i) ⊆ Finset.Iio j := by
      intro l hl
      exact Finset.mem_Iio.mpr (hf.lt_iff_lt.mp
        (lt_of_lt_of_le (Finset.mem_filter.mp hl).2 (le_of_not_gt hh)))
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    omega

private def topCell {n : ℕ} (j : Fin (2*n)) : OMA.S_mo_424601.Cells n :=
  ⟨(0, ⟨j.val+1, by omega⟩), Or.inl ⟨rfl, by simp⟩⟩

private def bottomCell {n : ℕ} (j : Fin n) : OMA.S_mo_424601.Cells n :=
  ⟨(1, ⟨j.val, by omega⟩), Or.inr ⟨rfl, j.isLt⟩⟩

private def cellEquiv (n : ℕ) : Fin (2*n) ⊕ Fin n ≃ OMA.S_mo_424601.Cells n :=
  Equiv.ofBijective (Sum.elim topCell bottomCell) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have he := congrArg (fun c : OMA.S_mo_424601.Cells n => c.val.2.val) h
          change a.val+1 = b.val+1 at he
          exact congrArg Sum.inl (Fin.ext (by omega))
        | inr b =>
          have he := congrArg (fun c : OMA.S_mo_424601.Cells n => c.val.1.val) h
          simp [topCell, bottomCell] at he
      | inr a =>
        cases b with
        | inl b =>
          have he := congrArg (fun c : OMA.S_mo_424601.Cells n => c.val.1.val) h
          simp [topCell, bottomCell] at he
        | inr b =>
          have he := congrArg (fun c : OMA.S_mo_424601.Cells n => c.val.2.val) h
          exact congrArg Sum.inr (Fin.ext he)
    · intro c
      rcases c with ⟨⟨r, j⟩, h⟩
      rcases h with ⟨hr, hj⟩ | ⟨hr, hj⟩
      · change 0 < j.val at hj
        refine ⟨Sum.inl ⟨j.val-1, by omega⟩, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Fin.ext hr.symm) (Fin.ext (by change j.val-1+1=j.val; omega))
      · refine ⟨Sum.inr ⟨j.val, hj⟩, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Fin.ext hr.symm) (Fin.ext rfl))

private def rowWord {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) (i : Fin (3*n)) : Bool :=
  decide ((T.symm i).val.1.val = 1)

private theorem cellEquiv_inl {n : ℕ} (j : Fin (2*n)) :
    cellEquiv n (Sum.inl j) = topCell j := rfl

private theorem cellEquiv_inr {n : ℕ} (j : Fin n) :
    cellEquiv n (Sum.inr j) = bottomCell j := rfl

private theorem rowWord_top {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) (j : Fin (2*n)) :
    rowWord T (T (topCell j)) = false := by
  simp [rowWord, topCell]

private theorem rowWord_bottom {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) (j : Fin n) :
    rowWord T (T (bottomCell j)) = true := by
  simp [rowWord, bottomCell]

private theorem rowWord_ranges {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) (i : Fin (3*n)) :
    (rowWord T i = false ↔ i ∈ Set.range (T ∘ topCell)) ∧
    (rowWord T i = true ↔ i ∈ Set.range (T ∘ bottomCell)) := by
  obtain ⟨a, ha⟩ := (cellEquiv n).surjective (T.symm i)
  have hi : T (cellEquiv n a) = i := by rw [ha, T.apply_symm_apply]
  cases a with
  | inl j =>
    change T (topCell j) = i at hi
    constructor
    · simp [← hi, rowWord_top, Set.mem_range, Function.comp_apply]
    · simp only [← hi, rowWord_top, Bool.false_eq_true, false_iff, Set.mem_range, Function.comp_apply]
      rintro ⟨k, hk⟩
      have h := congrArg (rowWord T) hk
      simp [rowWord_top, rowWord_bottom] at h
  | inr j =>
    change T (bottomCell j) = i at hi
    constructor
    · simp only [← hi, rowWord_bottom, Bool.true_eq_false, false_iff, Set.mem_range, Function.comp_apply]
      rintro ⟨k, hk⟩
      have h := congrArg (rowWord T) hk
      simp [rowWord_top, rowWord_bottom] at h
    · simp [← hi, rowWord_bottom, Set.mem_range, Function.comp_apply]

private theorem rowWord_total {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) :
    bottomCount (rowWord T) (3*n) = n := by
  have h : Finset.univ.image (T ∘ bottomCell) = rowSet (rowWord T) true := by
    ext i
    simpa [rowSet, Set.mem_range] using (rowWord_ranges T i).2.symm
  rw [bottomTotal, ← h, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (congrArg (fun c : OMA.S_mo_424601.Cells n => c.val.2.val) (T.injective hij))

private theorem standard_iff_columns {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) :
    OMA.S_mo_424601.isStandard T ↔
      StrictMono (T ∘ topCell) ∧ StrictMono (T ∘ bottomCell) ∧
      ∀ (j : Fin (2*n)) (k : Fin n), j.val+1 = k.val → T (topCell j) < T (bottomCell k) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j k hj
      exact h _ _ (Or.inl ⟨rfl, by
        change j.val+1 < k.val+1
        exact Nat.add_lt_add_right hj 1⟩)
    · intro j k hj
      exact h _ _ (Or.inl ⟨rfl, hj⟩)
    · intro j k hj
      exact h _ _ (Or.inr ⟨Fin.ext hj, show (0 : Fin 2) < 1 by decide⟩)
  · rintro ⟨ht, hb, hc⟩ a b h
    obtain ⟨a', rfl⟩ := (cellEquiv n).surjective a
    obtain ⟨b', rfl⟩ := (cellEquiv n).surjective b
    rcases a' with j | j <;> rcases b' with k | k <;>
      simp only [cellEquiv_inl, cellEquiv_inr] at h ⊢
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · change j.val+1 < k.val+1 at h
        exact ht (show j.val < k.val by omega)
      · simp [topCell] at h
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · simp [topCell, bottomCell] at h
      · exact hc j k (congrArg Fin.val h)
    · rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · simp [topCell, bottomCell] at h
      · simp [topCell, bottomCell] at h
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact hb h
      · simp [bottomCell] at h

private theorem rowWord_valid {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n))
    (ht : StrictMono (T ∘ topCell)) (hb : StrictMono (T ∘ bottomCell)) :
    valid (rowWord T) ↔
      ∀ (j : Fin (2*n)) (k : Fin n), j.val+1 = k.val → T (topCell j) < T (bottomCell k) := by
  rw [valid_iff]
  have htop := fun i => (rowWord_ranges T i).1
  have hbot := fun i => (rowWord_ranges T i).2
  have hrank (k : Fin n) : bottomCount (rowWord T) (T (bottomCell k)) = k.val :=
    (bottomBefore _ _).trans (rowBefore_rank hb hbot k)
  have hsum (k : Fin n) : rowBefore (rowWord T) false (T (bottomCell k)) + k.val =
      (T (bottomCell k)).val := by
    simpa only [← bottomBefore, hrank] using rowBefore_add (rowWord T) (T (bottomCell k))
  constructor
  · intro hv j k hjk
    have hc := hv _ (rowWord_bottom T k)
    rw [hrank] at hc
    have hs := hsum k
    exact (rowBefore_gt ht htop j _).2 (by omega)
  · intro hc i hi
    obtain ⟨k, rfl⟩ := (hbot i).1 hi
    change 2*bottomCount (rowWord T) (T (bottomCell k)) ≤ (T (bottomCell k)).val
    rw [hrank]
    by_cases hk : k.val = 0
    · simp [hk]
    · let j : Fin (2*n) := ⟨k.val-1, by omega⟩
      have h := (rowBefore_gt ht htop j _).1
        (hc j k (by dsimp [j]; omega))
      have hs := hsum k
      dsimp [j] at h
      omega

private theorem standard_iff_word {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) :
    OMA.S_mo_424601.isStandard T ↔
      StrictMono (T ∘ topCell) ∧ StrictMono (T ∘ bottomCell) ∧ valid (rowWord T) := by
  rw [standard_iff_columns]
  constructor
  · rintro ⟨ht, hb, hc⟩
    exact ⟨ht, hb, (rowWord_valid T ht hb).2 hc⟩
  · rintro ⟨ht, hb, hv⟩
    exact ⟨ht, hb, (rowWord_valid T ht hb).1 hv⟩

private theorem major_eq_wordMajor {n : ℕ} (T : OMA.S_mo_424601.Cells n ≃ Fin (3*n)) :
    OMA.S_mo_424601.majorIndex T = wordMajor (rowWord T) := by
  unfold OMA.S_mo_424601.majorIndex wordMajor
  apply Finset.sum_congr rfl
  intro i _
  have hrow (a b : Fin 2) : a < b ↔ a.val ≠ 1 ∧ b.val = 1 := by
    change a.val < b.val ↔ _
    omega
  simp only [rowWord, predecessor, hrow, decide_eq_true_eq]
  by_cases h : (T.symm (predecessor i)).val.1.val = 1 <;> simp [predecessor] at h ⊢ <;> simp [h]

private theorem rowSet_top_card {n : ℕ} (w : Fin (3*n) → Bool)
    (hc : (rowSet w true).card = n) : (rowSet w false).card = 2*n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (3*n))))
    (fun i => w i = false)
  have h' : (rowSet w false).card + (rowSet w true).card = 3*n := by
    simpa [rowSet] using h
  omega

private def rowEquiv {m : ℕ} (w : Fin m → Bool) :
    (rowSet w false : Type) ⊕ (rowSet w true : Type) ≃ Fin m :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · intro a b h
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg Sum.inl (Subtype.ext h)
      · change a.val = b.val at h
        have ha := a.property
        have hb := b.property
        simp [rowSet, h, Finset.mem_filter] at ha hb
        simp_all
      · change a.val = b.val at h
        have ha := a.property
        have hb := b.property
        simp [rowSet, h, Finset.mem_filter] at ha hb
        simp_all
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      cases hw : w i
      · exact ⟨Sum.inl ⟨i, by simp [rowSet, hw]⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, by simp [rowSet, hw]⟩, rfl⟩)

private def tableauOfWord {n : ℕ} (w : Fin (3*n) → Bool)
    (hc : bottomCount w (3*n) = n) : OMA.S_mo_424601.Cells n ≃ Fin (3*n) :=
  let hb : (rowSet w true).card = n := (bottomTotal w).symm.trans hc
  let ht := rowSet_top_card w hb
  (cellEquiv n).symm.trans
    ((((rowSet w false).orderIsoOfFin ht).toEquiv.sumCongr
      ((rowSet w true).orderIsoOfFin hb).toEquiv).trans (rowEquiv w))

private theorem tableauOfWord_top {n : ℕ} (w : Fin (3*n) → Bool)
    (hc : bottomCount w (3*n) = n) (j : Fin (2*n)) :
    tableauOfWord w hc (topCell j) =
      (rowSet w false).orderEmbOfFin (rowSet_top_card w ((bottomTotal w).symm.trans hc)) j := by
  have h : (cellEquiv n).symm (topCell j) = Sum.inl j :=
    (cellEquiv n).symm_apply_apply (Sum.inl j)
  simp only [tableauOfWord, Equiv.trans_apply, h, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

private theorem tableauOfWord_bottom {n : ℕ} (w : Fin (3*n) → Bool)
    (hc : bottomCount w (3*n) = n) (j : Fin n) :
    tableauOfWord w hc (bottomCell j) =
      (rowSet w true).orderEmbOfFin ((bottomTotal w).symm.trans hc) j := by
  have h : (cellEquiv n).symm (bottomCell j) = Sum.inr j :=
    (cellEquiv n).symm_apply_apply (Sum.inr j)
  simp only [tableauOfWord, Equiv.trans_apply, h, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

private theorem tableauOfWord_recover {n : ℕ} (w : Fin (3*n) → Bool)
    (hc : bottomCount w (3*n) = n) : rowWord (tableauOfWord w hc) = w := by
  funext i
  obtain ⟨a, rfl⟩ := ((cellEquiv n).trans (tableauOfWord w hc)).surjective i
  cases a with
  | inl j =>
    change rowWord (tableauOfWord w hc) (tableauOfWord w hc (topCell j)) =
      w (tableauOfWord w hc (topCell j))
    rw [rowWord_top, tableauOfWord_top]
    symm
    have hm := Finset.orderEmbOfFin_mem (rowSet w false)
      (rowSet_top_card w ((bottomTotal w).symm.trans hc)) j
    simpa only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] using hm
  | inr j =>
    change rowWord (tableauOfWord w hc) (tableauOfWord w hc (bottomCell j)) =
      w (tableauOfWord w hc (bottomCell j))
    rw [rowWord_bottom, tableauOfWord_bottom]
    symm
    have hm := Finset.orderEmbOfFin_mem (rowSet w true) ((bottomTotal w).symm.trans hc) j
    simpa only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] using hm

private theorem tableauOfWord_standard {n : ℕ} (w : Fin (3*n) → Bool)
    (hc : bottomCount w (3*n) = n) (hv : valid w) :
    OMA.S_mo_424601.isStandard (tableauOfWord w hc) := by
  rw [standard_iff_word, tableauOfWord_recover]
  refine ⟨?_, ?_, hv⟩
  · intro j k hj
    simpa only [Function.comp_apply, tableauOfWord_top] using
      ((rowSet w false).orderEmbOfFin (rowSet_top_card w ((bottomTotal w).symm.trans hc))).strictMono hj
  · intro j k hj
    simpa only [Function.comp_apply, tableauOfWord_bottom] using
      ((rowSet w true).orderEmbOfFin ((bottomTotal w).symm.trans hc)).strictMono hj

private theorem rowWord_inj {n : ℕ} {T U : OMA.S_mo_424601.Cells n ≃ Fin (3*n)}
    (hT : OMA.S_mo_424601.isStandard T) (hU : OMA.S_mo_424601.isStandard U)
    (h : rowWord T = rowWord U) : T = U := by
  obtain ⟨ht, hb, _⟩ := (standard_iff_word T).1 hT
  obtain ⟨hu, hv, _⟩ := (standard_iff_word U).1 hU
  have htop : T ∘ topCell = U ∘ topCell := by
    apply (ht.range_inj hu).mp
    ext i
    rw [← (rowWord_ranges T i).1, ← (rowWord_ranges U i).1, h]
  have hbot : T ∘ bottomCell = U ∘ bottomCell := by
    apply (hb.range_inj hv).mp
    ext i
    rw [← (rowWord_ranges T i).2, ← (rowWord_ranges U i).2, h]
  ext a
  obtain ⟨b, rfl⟩ := (cellEquiv n).surjective a
  rcases b with j | j
  · exact congrArg Fin.val (congrFun htop j)
  · exact congrArg Fin.val (congrFun hbot j)

private theorem tableau_word_sum (n : ℕ) : OMA.S_mo_424601.tableauPolynomial n = W (3*n) n := by
  classical
  unfold OMA.S_mo_424601.tableauPolynomial W mass
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun T _ => rowWord T)
  · intro T h
    change T ∈ Finset.univ.filter OMA.S_mo_424601.isStandard at h
    have hT := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((standard_iff_word T).1 hT).2.2, rowWord_total T⟩
  · intro T hT U hU h
    exact rowWord_inj (Finset.mem_filter.mp hT).2 (Finset.mem_filter.mp hU).2 h
  · intro w hw
    obtain ⟨_, hv, hc⟩ := Finset.mem_filter.mp hw
    exact ⟨tableauOfWord w hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      tableauOfWord_standard w hc hv⟩, tableauOfWord_recover w hc⟩
  · intro T _
    rw [major_eq_wordMajor]

private theorem tableau_formula (n : ℕ) : OMA.S_mo_424601.tableauPolynomial n = G (2*n) n - correction n := by
  rw [tableau_word_sum, show 3*n = 2*n+n by omega, W_formula _ _ (by omega)]
  simp only [shifted, correction, G]
  split <;> rename_i h
  · rw [show 2*n+2+(n-2)=3*n by omega]
  · rfl

end

end OMA.Mo424601

open OMA.Mo424601 in
theorem OMA.solution : type_of% @OMA.S_mo_424601.main := by
  intro n hn
  refine ⟨G (2*n) n - X^(n+2)*correction n, forest_identity n hn, ?_⟩
  intro z hz
  rw [tableau_formula]
  simp only [eval_sub, eval_mul, eval_pow, eval_X]
  by_cases he : z^(n+2) = 1
  · rw [he, one_mul]
  · have hz := hz.resolve_right he
    have h₂ : z^2 ≠ 1 := by
      intro h
      exact he (by rw [pow_add, hz, h, one_mul])
    have h₁ : z ≠ 1 := by
      intro h
      exact h₂ (by simp [h])
    have h := congrArg (Polynomial.eval z) (correction_mul n hn)
    simp only [p, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
      show 2*n+1 = n+n+1 by omega, show 2*n+2 = n+n+2 by omega,
      pow_add z (n+n), pow_add z n n, hz, one_mul, pow_one, sub_self, zero_mul] at h
    have hc : (correction n).eval z = 0 :=
      (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h₁))
        (sub_ne_zero.mpr (Ne.symm h₂)))
    rw [hc, mul_zero]
