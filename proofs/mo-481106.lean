import OMAStatements.S_mo_481106
import Mathlib

open scoped BigOperators
open OMA.S_mo_481106

namespace NewtonProof

variable {K : Type} [Field K] (V : NonArchVal K)

private theorem vOne : V.val (1 : K) = 0 := by
  have h := V.val_mul (1 : K) 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

private theorem vNeg (x : K) (hx : x ≠ 0) : V.val (-x) = V.val x := by
  have h := V.val_mul (-1 : K) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg, one_mul, vOne] at h
  have hz : V.val (-1 : K) = 0 := by omega
  rw [← neg_one_mul, V.val_mul _ _ (neg_ne_zero.mpr one_ne_zero) hx, hz, zero_add]

private theorem vPow (x : K) (hx : x ≠ 0) (n : ℕ) :
    V.val (x ^ n) = (n : ℤ) * V.val x := by
  induction n with
  | zero => simp [vOne]
  | succ n ih =>
    rw [pow_succ, V.val_mul _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

private theorem addBound (x y : K) (b : ℤ)
    (hx : x ≠ 0 → b ≤ V.val x) (hy : y ≠ 0 → b ≤ V.val y) :
    x + y ≠ 0 → b ≤ V.val (x + y) := by
  intro h
  by_cases hx0 : x = 0
  · subst x
    simpa using hy (by simpa using h)
  by_cases hy0 : y = 0
  · subst y
    simpa using hx (by simpa using h)
  exact (le_min (hx hx0) (hy hy0)).trans (V.val_add x y hx0 hy0 h)

private theorem addExact (x y : K) (hx : x ≠ 0)
    (hy : y ≠ 0 → V.val x < V.val y) :
    x + y ≠ 0 ∧ V.val (x + y) = V.val x := by
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  have hn : x + y ≠ 0 := by
    intro he
    have hh : y = -x := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using he)
    exact (ne_of_gt (hy hy0)) (hh ▸ vNeg V x hx)
  refine ⟨hn, le_antisymm ?_ (addBound V x y _ (fun _ => le_rfl) (fun h => (hy h).le) hn)⟩
  have he : x + y + -y = x := by ring
  have hh := V.val_add (x + y) (-y) hn (neg_ne_zero.mpr hy0) (by simpa only [he] using hx)
  rw [he, vNeg V y hy0] at hh
  have hlt := hy hy0
  rcases min_choice (V.val (x + y)) (V.val y) with hm | hm <;> omega

private theorem sumBound {ι : Type*} (s : Finset ι) (f : ι → K) (b : ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0 → b ≤ V.val (f i)) :
    (∑ i ∈ s, f i) ≠ 0 → b ≤ V.val (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addBound V _ _ b (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem coeffZero {d : ℕ} (a : Fin d → K) : polyCoeff a 0 = 1 := by
  cases d <;> simp [polyCoeff]

private theorem coeffOutside {d : ℕ} (a : Fin d → K) (j : ℕ) (h : d < j) :
    polyCoeff a j = 0 := by
  induction d generalizing j with
  | zero => simp [polyCoeff, show j ≠ 0 by omega]
  | succ d ih =>
    simp [polyCoeff, show j ≠ 0 by omega, ih _ j (by omega), ih _ (j - 1) (by omega)]

private theorem evalProd {d : ℕ} (a : Fin d → K) (x : K) :
    polyEval (polyCoeff a) d x = ∏ t, (1 - a t * x) := by
  induction d with
  | zero => simp [polyEval, coeffZero]
  | succ d ih =>
    let b := polyCoeff (Fin.init a)
    let c := a (Fin.last d)
    have hterm (i : Fin (d + 1)) :
        polyCoeff a i.succ.val * x ^ i.succ.val =
          b i.succ.val * x ^ i.succ.val - (c * x) * (b i.val * x ^ i.val) := by
      change polyCoeff a (i.val + 1) * x ^ (i.val + 1) = _
      simp [polyCoeff, b, c, pow_succ]
      ring
    rw [polyEval, Fin.sum_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.val_zero, coeffZero, pow_zero, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc]
    change 1 + (∑ i : Fin (d + 1), b i.succ.val * x ^ i.succ.val) -
      (c * x) * polyEval b d x = (∏ i : Fin d, (1 - Fin.init a i * x)) * (1 - c * x)
    rw [← ih (Fin.init a)]
    have he : polyEval b d x = 1 + ∑ i : Fin (d + 1), b i.succ.val * x ^ i.succ.val := by
      have hz : b (d + 1) = 0 := coeffOutside _ _ (by omega)
      have hh := Fin.sum_univ_castSucc (fun i : Fin (d + 2) => b i.val * x ^ i.val)
      rw [Fin.sum_univ_succ] at hh
      simpa [polyEval, b, coeffZero, show polyCoeff (Fin.init a) (d + 1) = 0 from hz] using hh.symm
    change 1 + (∑ i : Fin (d + 1), b i.succ.val * x ^ i.succ.val) -
      (c * x) * polyEval b d x = polyEval b d x * (1 - c * x)
    rw [← he]
    ring

private def weightSum {d : ℕ} (w : Fin d → ℤ) (j : ℕ) : ℤ :=
  ∑ t : Fin d, if t.val < j then w t else 0

private theorem prefixLast {d : ℕ} (w : Fin (d + 1) → ℤ) (j : ℕ) :
    weightSum w j = weightSum (Fin.init w) j + (if d < j then w (Fin.last d) else 0) := by
  unfold weightSum
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem prefixStep {d : ℕ} (w : Fin d → ℤ) (j : Fin d) :
    weightSum w (j.val + 1) = weightSum w j.val + w j := by
  classical
  unfold weightSum
  have hs : (∑ i : Fin d, if i = j then w i else 0) = w j := by simp
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp
  · have hne : i.val ≠ j.val := fun hval => h (Fin.ext hval)
    by_cases hl : i.val < j.val
    · simp [h, hl, show i.val < j.val + 1 by omega]
    · simp [h, hl, show ¬ i.val < j.val + 1 by omega]

private def IsBreak {d : ℕ} (w : Fin d → ℤ) (j : ℕ) : Prop :=
  j = 0 ∨ j = d ∨ ∃ (h₁ : j - 1 < d) (h₂ : j < d), w ⟨j - 1, h₁⟩ < w ⟨j, h₂⟩

private theorem coeffControl {d : ℕ} (a : Fin d → K) (ha : ∀ t, a t ≠ 0)
    (hw : Monotone (fun t => V.val (a t))) (j : ℕ) (hj : j ≤ d) :
    (polyCoeff a j ≠ 0 → weightSum (fun t => V.val (a t)) j ≤ V.val (polyCoeff a j)) ∧
    (IsBreak (fun t => V.val (a t)) j →
      polyCoeff a j ≠ 0 ∧ V.val (polyCoeff a j) = weightSum (fun t => V.val (a t)) j) := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [coeffZero, vOne, weightSum]
  | succ d ih =>
    by_cases hj0 : j = 0
    · subst j
      simp [coeffZero, vOne, weightSum]
    let w : Fin (d + 1) → ℤ := fun t => V.val (a t)
    let u : Fin d → K := Fin.init a
    let c := a (Fin.last d)
    let k : Fin (d + 1) := ⟨j - 1, by omega⟩
    have hc : c ≠ 0 := ha _
    have hu : ∀ t, u t ≠ 0 := fun t => ha t.castSucc
    have hm : Monotone (fun t => V.val (u t)) := fun i l h => hw (show i.castSucc ≤ l.castSucc from h)
    have hrec : polyCoeff a j = polyCoeff u j + -(c * polyCoeff u (j - 1)) := by
      simp [polyCoeff, hj0, u, c, sub_eq_add_neg]
    have hstep : weightSum w j = weightSum (Fin.init w) (j - 1) + w k := by
      have hh := prefixStep w k
      have hk : k.val + 1 = j := by dsimp [k]; omega
      rw [hk] at hh
      rw [hh, prefixLast, if_neg (by omega : ¬ d < j - 1), add_zero]
    have hval (h : -(c * polyCoeff u (j - 1)) ≠ 0) :
        V.val c + weightSum (Fin.init w) (j - 1) ≤ V.val (-(c * polyCoeff u (j - 1))) := by
      have hne : polyCoeff u (j - 1) ≠ 0 := by
        intro hz
        exact h (by simp [hz])
      rw [vNeg V _ (mul_ne_zero hc hne), V.val_mul _ _ hc hne]
      have hb : weightSum (Fin.init w) (j - 1) ≤ V.val (polyCoeff u (j - 1)) :=
        (ih u hu hm (j - 1) (by omega)).1 hne
      omega
    have hlast : w k ≤ V.val c := hw (Fin.le_last k)
    by_cases hd : j ≤ d
    · have hpre : weightSum w j = weightSum (Fin.init w) j := by
        rw [prefixLast, if_neg (not_lt.mpr hd), add_zero]
      have hprev := ih u hu hm j hd
      constructor
      · rw [hrec, hpre]
        apply addBound V _ _ _
        · exact hprev.1
        · intro h
          have hb := hval h
          rw [← hpre, hstep]
          omega
      · intro hb
        have hbr : ∃ (h₁ : j - 1 < d + 1) (h₂ : j < d + 1), w ⟨j - 1, h₁⟩ < w ⟨j, h₂⟩ := by
          rcases hb with hz | he | hh
          · contradiction
          · omega
          · exact hh
        obtain ⟨h₁, h₂, hs⟩ := hbr
        have hs' : w k < V.val c :=
          hs.trans_le (hw (Fin.le_last (⟨j, h₂⟩ : Fin (d + 1))))
        have hb' : IsBreak (fun t => V.val (u t)) j := by
          by_cases he : j = d
          · exact Or.inr (Or.inl he)
          · exact Or.inr (Or.inr ⟨by omega, by omega, hs⟩)
        obtain ⟨hne, heq⟩ := hprev.2 hb'
        change V.val (polyCoeff u j) = weightSum (Fin.init w) j at heq
        rw [hrec]
        have he := addExact V _ _ hne (fun h => by
          have hh := hval h
          change V.val (polyCoeff u j) < _
          rw [heq, ← hpre, hstep]
          omega)
        exact ⟨he.1, he.2.trans (heq.trans hpre.symm)⟩
    · have hkd : j - 1 = d := by omega
      obtain ⟨hne, heq⟩ := (ih u hu hm (j - 1) (by omega)).2 (Or.inr (Or.inl hkd))
      have hk : k = Fin.last d := Fin.ext hkd
      have hp : c * polyCoeff u (j - 1) ≠ 0 := mul_ne_zero hc hne
      rw [hrec, coeffOutside u j (by omega), zero_add]
      have he : V.val (-(c * polyCoeff u (j - 1))) = weightSum w j := by
        rw [vNeg V _ hp, V.val_mul _ _ hc hne, heq, hstep, hk]
        exact add_comm _ _
      exact ⟨fun _ => he.ge, fun _ => ⟨neg_ne_zero.mpr hp, he⟩⟩

private theorem cutCard {d : ℕ} (p : Fin d → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (i : Fin d) :
    i.val < (Finset.univ.filter p).card ↔ p i := by
  constructor
  · intro hi
    by_contra hn
    have hs : Finset.univ.filter p ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hn (hp i j (le_of_not_gt hji) (Finset.mem_filter.mp hj).2)
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    omega
  · intro hi
    have hs : Finset.Iic i ⊆ Finset.univ.filter p := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp j i (Finset.mem_Iic.mp hj) hi⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iic] at hc
    omega

private theorem cutBreak {d : ℕ} (w : Fin d → ℤ) (j : ℕ) (hj : j ≤ d)
    (p : Fin d → Prop) (hcut : ∀ t, t.val < j ↔ p t)
    (hstrict : ∀ i l, p i → ¬ p l → w i < w l) : IsBreak w j := by
  by_cases hz : j = 0
  · exact Or.inl hz
  by_cases hd : j = d
  · exact Or.inr (Or.inl hd)
  have h₁ : j - 1 < d := by omega
  have h₂ : j < d := by omega
  exact Or.inr (Or.inr ⟨h₁, h₂, hstrict _ _ ((hcut _).mp (by dsimp; omega))
    (fun h => (Nat.lt_irrefl j) ((hcut _).mpr h))⟩)

private theorem tilt {d : ℕ} (w : Fin d → ℤ) (j : ℕ) (hj : j ≤ d) (μ : ℤ) :
    weightSum w j - (j : ℤ) * μ = weightSum (fun t => w t - μ) j := by
  have he (t : Fin d) :
      (if t.val < j then w t - μ else 0) =
        (if t.val < j then w t else 0) - (if t.val < j then μ else 0) := by
    split <;> simp_all
  unfold weightSum
  simp_rw [he, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hj]

private theorem slopes {d : ℕ} (a : Fin d → K) (ha : ∀ t, a t ≠ 0)
    (hw : Monotone (fun t => V.val (a t))) (μ : ℤ) :
    let j₁ := (Finset.univ.filter (fun t : Fin d => V.val (a t) < μ)).card
    let j₂ := (Finset.univ.filter (fun t : Fin d => V.val (a t) ≤ μ)).card
    j₁ ≤ j₂ ∧ j₂ ≤ d ∧
    j₂ - j₁ = (Finset.univ.filter (fun t : Fin d => V.val (a t) = μ)).card ∧
    polyCoeff a j₁ ≠ 0 ∧ polyCoeff a j₂ ≠ 0 ∧
    V.val (polyCoeff a j₂) - V.val (polyCoeff a j₁) = ((j₂ - j₁ : ℕ) : ℤ) * μ ∧
    (∀ j : ℕ, j ≤ d → polyCoeff a j ≠ 0 →
      V.val (polyCoeff a j₁) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ V.val (polyCoeff a j)) := by
  let w : Fin d → ℤ := fun t => V.val (a t)
  let s := Finset.univ.filter (fun t => w t < μ)
  let t := Finset.univ.filter (fun t => w t ≤ μ)
  let j₁ := s.card
  let j₂ := t.card
  change j₁ ≤ j₂ ∧ j₂ ≤ d ∧ j₂ - j₁ = (Finset.univ.filter (fun i => w i = μ)).card ∧
    polyCoeff a j₁ ≠ 0 ∧ polyCoeff a j₂ ≠ 0 ∧
    V.val (polyCoeff a j₂) - V.val (polyCoeff a j₁) = ((j₂ - j₁ : ℕ) : ℤ) * μ ∧
    (∀ j : ℕ, j ≤ d → polyCoeff a j ≠ 0 →
      V.val (polyCoeff a j₁) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ V.val (polyCoeff a j))
  have hsub : s ⊆ t := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩
  have h₁₂ : j₁ ≤ j₂ := Finset.card_le_card hsub
  have h₂d : j₂ ≤ d := by
    simpa [j₂, t] using Finset.card_le_card (Finset.subset_univ t)
  have h₁d := h₁₂.trans h₂d
  have heq : t \ s = Finset.univ.filter (fun i => w i = μ) := by
    ext i
    simp [s, t]
    omega
  have hlen : j₂ - j₁ = (Finset.univ.filter (fun i => w i = μ)).card := by
    rw [← heq, Finset.card_sdiff_of_subset hsub]
  have hcut₁ (i : Fin d) : i.val < j₁ ↔ w i < μ :=
    cutCard _ (fun i l h hl => (hw h).trans_lt hl) i
  have hcut₂ (i : Fin d) : i.val < j₂ ↔ w i ≤ μ :=
    cutCard _ (fun i l h hl => (hw h).trans hl) i
  obtain ⟨hn₁, hv₁⟩ := (coeffControl V a ha hw j₁ h₁d).2
    (cutBreak w j₁ h₁d _ hcut₁ (fun i l hi hl => hi.trans_le (le_of_not_gt hl)))
  obtain ⟨hn₂, hv₂⟩ := (coeffControl V a ha hw j₂ h₂d).2
    (cutBreak w j₂ h₂d _ hcut₂ (fun i l hi hl => hi.trans_lt (lt_of_not_ge hl)))
  let z := ∑ i : Fin d, min (w i - μ) 0
  have hmin₁ : weightSum (fun i => w i - μ) j₁ = z := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i < μ
    · simp [hcut₁, h, min_eq_left (by omega : w i - μ ≤ 0)]
    · simp [hcut₁, h, min_eq_right (by omega : 0 ≤ w i - μ)]
  have hmin₂ : weightSum (fun i => w i - μ) j₂ = z := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i ≤ μ
    · simp [hcut₂, h]
    · simp [hcut₂, h, min_eq_right (by omega : 0 ≤ w i - μ)]
  have hline₁ : V.val (polyCoeff a j₁) - (j₁ : ℤ) * μ = z :=
    hv₁ ▸ (tilt w j₁ h₁d μ).trans hmin₁
  have hline₂ : V.val (polyCoeff a j₂) - (j₂ : ℤ) * μ = z :=
    hv₂ ▸ (tilt w j₂ h₂d μ).trans hmin₂
  refine ⟨h₁₂, h₂d, hlen, hn₁, hn₂, ?_, ?_⟩
  · rw [Int.natCast_sub h₁₂, sub_mul]
    omega
  · intro j hj hn
    have hbound : weightSum w j ≤ V.val (polyCoeff a j) := (coeffControl V a ha hw j hj).1 hn
    have hz : z ≤ weightSum w j - (j : ℤ) * μ := by
      rw [tilt w j hj μ]
      apply Finset.sum_le_sum
      intro i _
      split
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [sub_mul]
    omega

private theorem evalZero (a : ℕ → K) (d : ℕ) : polyEval a d 0 = a 0 := by
  rw [polyEval, Fin.sum_univ_succ]
  simp

private theorem rootSlope (a : ℕ → K) (d : ℕ) (r : K)
    (ha : a 0 = 1) (hr : polyEval a d r = 0) :
    r ≠ 0 ∧
    ∃ i j : Fin (d + 1), i ≠ j ∧ a i.val ≠ 0 ∧ a j.val ≠ 0 ∧
      V.val (a i.val) + (i.val : ℤ) * V.val r = V.val (a j.val) + (j.val : ℤ) * V.val r ∧
      ∀ k : Fin (d + 1), a k.val ≠ 0 →
        V.val (a i.val) + (i.val : ℤ) * V.val r ≤ V.val (a k.val) + (k.val : ℤ) * V.val r := by
  classical
  have hr0 : r ≠ 0 := by
    intro he
    rw [he, evalZero, ha] at hr
    exact one_ne_zero hr
  let f (i : Fin (d + 1)) := a i.val * r ^ i.val
  let s := Finset.univ.filter (fun i => a (i : Fin (d + 1)).val ≠ 0)
  have he (i : Fin (d + 1)) : i ∈ s ↔ a i.val ≠ 0 := by simp [s]
  have hne (i : Fin (d + 1)) : f i ≠ 0 ↔ a i.val ≠ 0 := by simp [f, hr0]
  have hv (i : Fin (d + 1)) (hi : a i.val ≠ 0) :
      V.val (f i) = V.val (a i.val) + (i.val : ℤ) * V.val r := by
    exact (V.val_mul _ _ hi (pow_ne_zero _ hr0)).trans
      (congrArg (fun z => V.val (a i.val) + z) (vPow V r hr0 i.val))
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => V.val (f j))
    ⟨0, (he 0).mpr (by simp [ha])⟩
  have hsecond : ∃ j ∈ s, j ≠ i ∧ V.val (f i) = V.val (f j) := by
    by_contra hn
    have hb (j : Fin (d + 1)) (hj : j ∈ Finset.univ.erase i) (hf : f j ≠ 0) :
        V.val (f i) + 1 ≤ V.val (f j) := by
      have hjs := (he j).mpr ((hne j).mp hf)
      have hd := (Finset.mem_erase.mp hj).1
      have hle := hmin j hjs
      have hne' : V.val (f i) ≠ V.val (f j) := fun h => hn ⟨j, hjs, hd, h⟩
      omega
    have hs := sumBound V (Finset.univ.erase i) f (V.val (f i) + 1) hb
    have hx := (hne i).mpr ((he i).mp hi)
    have hsum := (addExact V (f i) (∑ j ∈ Finset.univ.erase i, f j) hx
      (fun h => by have hle := hs h; omega)).1
    have htot : (∑ j ∈ Finset.univ.erase i, f j) + f i = polyEval a d r :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    rw [add_comm, htot, hr] at hsum
    exact hsum rfl
  obtain ⟨j, hj, hji, hij⟩ := hsecond
  have hi' := (he i).mp hi
  have hj' := (he j).mp hj
  refine ⟨hr0, i, j, Ne.symm hji, hi', hj', ?_, ?_⟩
  · simpa only [hv i hi', hv j hj'] using hij
  · intro k hk
    simpa only [hv i hi', hv k hk] using hmin k ((he k).mpr hk)

private theorem unitBall (u : ℕ → K) (m : ℤ) (hu : u 0 = 1)
    (hb : ∀ j : ℕ, 1 ≤ j → u j ≠ 0 → (j : ℤ) * m < V.val (u j))
    (N : ℕ) (x : K) (hx : x = 0 ∨ -m ≤ V.val x) :
    polyEval u N x ≠ 0 ∧ V.val (polyEval u N x) = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0, evalZero, hu, vOne]
  have hxv := hx.resolve_left hx0
  let f (i : Fin N) := u i.succ.val * x ^ i.succ.val
  have hf (i : Fin N) (_ : i ∈ Finset.univ) (hi : f i ≠ 0) : 1 ≤ V.val (f i) := by
    have hne : u i.succ.val ≠ 0 := by
      intro he
      apply hi
      change u i.succ.val * x ^ i.succ.val = 0
      rw [he, zero_mul]
    have hpos : 1 ≤ i.succ.val := Nat.succ_le_succ (Nat.zero_le _)
    have hcoef := hb _ hpos hne
    have hmul := mul_le_mul_of_nonneg_left hxv (Int.natCast_nonneg i.succ.val)
    rw [mul_neg] at hmul
    change 1 ≤ V.val (u i.succ.val * x ^ i.succ.val)
    rw [V.val_mul _ _ hne (pow_ne_zero _ hx0), vPow V x hx0]
    omega
  have hs := sumBound V Finset.univ f 1 hf
  have he := addExact V (1 : K) (∑ i : Fin N, f i) one_ne_zero (fun h => by
    rw [vOne]
    exact lt_of_lt_of_le Int.zero_lt_one (hs h))
  rw [polyEval, Fin.sum_univ_succ]
  simpa only [Fin.val_zero, hu, pow_zero, mul_one, vOne, f] using he

end NewtonProof

open NewtonProof in
theorem OMA.solution : type_of% @OMA.S_mo_481106.main := by
  refine ⟨fun V a d r => rootSlope V a d r, ?_, fun V u m => unitBall V u m, ?_⟩
  · intro K _ V d a ha hw
    refine ⟨evalProd a, coeffZero a, ?_, ?_, slopes V a ha hw⟩
    · intro j hj
      exact (coeffControl V a ha hw j hj).1
    · intro j hj
      exact (coeffControl V a ha hw j hj).2
  · intro K _ V p a _ _ ha
    let f : Fin p → K := fun _ => a
    obtain ⟨hne, hv⟩ := (coeffControl V f (fun _ => ha) (fun _ _ _ => le_rfl) p le_rfl).2
      (Or.inr (Or.inl rfl))
    refine ⟨coeffZero _, hne, hv.trans ?_⟩
    simp [weightSum, f]
