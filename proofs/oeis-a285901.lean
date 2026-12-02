import OMAStatements.S_oeis_a285901
import Mathlib

open OMA.S_oeis_a285901

namespace OMA.OeisA285901Proof

open Finset
open scoped Classical

private def triangle (j : ℕ) : ℕ := j * (j + 1) / 2

private def offset (j : ℕ) : ℕ := j * (j - 1) / 2

private theorem offset_add (j : ℕ) : offset j + j = triangle j := by
  unfold offset triangle
  rw [← sum_range_id j, ← sum_range_succ]
  rw [sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

private theorem twice_triangle (j : ℕ) : 2 * triangle j = j * (j + 1) := by
  have he := Nat.even_iff.mp (Nat.even_mul_succ_self j)
  unfold triangle
  omega

private theorem le_rowLen_iff (k j : ℕ) : j ≤ rowLen k ↔ triangle j ≤ k := by
  have hs : 0 < Nat.sqrt (8 * k + 1) := Nat.sqrt_pos.mpr (by omega)
  have he : j ≤ rowLen k ↔ 2 * j + 1 ≤ Nat.sqrt (8 * k + 1) := by
    unfold rowLen
    omega
  rw [he, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith only [h, twice_triangle j]

private theorem triangle_ge (j : ℕ) : j ≤ triangle j := by
  rw [← offset_add]
  omega

private def Fits (k j : ℕ) : Prop := ∃ a : ℕ, k = triangle j + j * a

private theorem fits_le {k j : ℕ} (h : Fits k j) : triangle j ≤ k := by
  obtain ⟨a, ha⟩ := h
  omega

private theorem fits_twice {k j : ℕ} (h : Fits k j) :
    ∃ a : ℕ, 2 * k = j * (j + 1 + 2 * a) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by nlinarith only [ha, twice_triangle j]⟩

private theorem partition_sum (a j : ℕ) :
    (∑ i ∈ range j, (a + i)) = j * a + offset j := by
  rw [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul, sum_range_id]
  rfl

private theorem fits_odd_of_dvd {k j : ℕ} (ho : Odd j) (ht : triangle j ≤ k)
    (hd : j ∣ k) : Fits k j := by
  obtain ⟨b, hb⟩ := ho
  obtain ⟨m, hm⟩ := hd
  have hj : 0 < j := by omega
  have he : triangle j = j * (b + 1) := by
    have hh := twice_triangle j
    rw [hb] at hh ⊢
    nlinarith only [hh]
  have hle : b + 1 ≤ m := by
    rw [he, hm] at ht
    exact Nat.le_of_mul_le_mul_left ht hj
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨a, by rw [he, hm, ha, Nat.mul_add]⟩

private theorem staircase_eq (k j : ℕ) (hj : 0 < j) :
    dyckStaircase k j = (k - offset j) / j := by
  change (if j = 0 ∨ k < triangle j then 0 else (k - offset j) / j) = _
  by_cases hk : k < triangle j
  · have hx : k - offset j < j := by rw [← offset_add] at hk; omega
    rw [if_pos (Or.inr hk), Nat.div_eq_of_lt hx]
  · have hnot : ¬ (j = 0 ∨ k < triangle j) := by omega
    rw [if_neg hnot]

private theorem delta_eq (k j : ℕ) (hj : 0 < j) :
    dyckDelta k j = if Fits k j then 1 else 0 := by
  classical
  unfold dyckDelta
  rw [staircase_eq k j hj, staircase_eq (k - 1) j hj]
  by_cases hk : offset j < k
  · have hsucc : k - offset j = (k - 1 - offset j) + 1 := by omega
    have hfit : Fits k j ↔ j ∣ k - offset j := by
      constructor
      · rintro ⟨a, ha⟩
        use 1 + a
        rw [← offset_add, Nat.mul_add, Nat.mul_one] at *
        omega
      · rintro ⟨m, hm⟩
        have hmp : 0 < m := by
          by_contra! h
          have : m = 0 := by omega
          simp [this] at hm
          omega
        refine ⟨m - 1, ?_⟩
        have he : j * m = j * (m - 1) + j := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [Nat.mul_add, Nat.mul_one]
        rw [← offset_add]
        omega
    conv_lhs => rw [hsucc, Nat.succ_div, ← hsucc]
    by_cases h : Fits k j
    · simp [h, hfit.mp h]
    · have hnd : ¬ j ∣ k - offset j := fun hd => h (hfit.mpr hd)
      simp [h, hnd]
  · have hfit : ¬ Fits k j := by
      intro h
      have hh := fits_le h
      rw [← offset_add] at hh
      omega
    rw [if_neg hfit, show k - offset j = 0 by omega,
      show k - 1 - offset j = 0 by omega]
    simp

private noncomputable def oddLengths (k t : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 t).filter fun j => Odd j ∧ Fits k j

private noncomputable def evenLengths (k t : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 t).filter fun j => ¬ Odd j ∧ Fits k j

private theorem mem_oddLengths {k t j : ℕ} :
    j ∈ oddLengths k t ↔ (1 ≤ j ∧ j ≤ t) ∧ Odd j ∧ Fits k j := by
  classical
  simp [oddLengths]

private theorem mem_evenLengths {k t j : ℕ} :
    j ∈ evenLengths k t ↔ (1 ≤ j ∧ j ≤ t) ∧ ¬ Odd j ∧ Fits k j := by
  classical
  simp [evenLengths]

private theorem partition_sum_eq (a j : ℕ) (ha : 0 < a) :
    (∑ i ∈ range j, (a + i)) = triangle j + j * (a - 1) := by
  rw [partition_sum, ← offset_add]
  have h : j * a = j * (a - 1) + j := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem oddConsecPartitions_eq (k : ℕ) :
    oddConsecPartitions k = (oddLengths k (rowLen k)).card := by
  unfold oddConsecPartitions
  apply card_bij (fun p _ => p.2)
  · intro ⟨a, j⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨ha, hj⟩, ho, hs⟩ := hp
    have hf : Fits k j := ⟨a - 1, hs.symm.trans (partition_sum_eq a j ha.1)⟩
    exact mem_oddLengths.mpr ⟨⟨hj.1, (le_rowLen_iff k j).mpr (fits_le hf)⟩, ho, hf⟩
  · intro ⟨a, j⟩ ha ⟨b, i⟩ hb he
    change j = i at he
    subst i
    simp only [mem_filter, mem_product, mem_Icc] at ha hb
    have hmul : j * a = j * b := by
      have h₁ := ha.2.2
      have h₂ := hb.2.2
      rw [partition_sum] at h₁ h₂
      omega
    rw [Nat.eq_of_mul_eq_mul_left ha.1.2.1 hmul]
  · intro j hj
    obtain ⟨⟨hj, _⟩, ho, a, hk⟩ := mem_oddLengths.mp hj
    have hja : a ≤ j * a := Nat.le_mul_of_pos_left a hj
    have ht := triangle_ge j
    refine ⟨(a + 1, j), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨hj, by omega⟩⟩, ho, ?_⟩
    rw [partition_sum_eq _ _ (by omega), Nat.add_sub_cancel, ← hk]

private theorem odd_factorization (k : ℕ) (hk : 0 < k) :
    ∃ e m : ℕ, Odd m ∧ k = 2 ^ e * m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ho : Odd k
    · exact ⟨0, k, ho, by simp⟩
    · have he : k % 2 = 0 := by rw [Nat.odd_iff] at ho; omega
      obtain ⟨e, m, hm, heq⟩ := ih (k / 2) (by omega) (by omega)
      refine ⟨e + 1, m, hm, ?_⟩
      rw [pow_succ]
      calc
        k = 2 * (k / 2) := by omega
        _ = 2 ^ e * 2 * m := by rw [heq]; ring

/-- All even lengths have the same power of two as a factor before their odd part. -/
private theorem even_length_factor {k e m j : ℕ} (hm : Odd m) (hk : k = 2 ^ e * m)
    (hj : ¬ Odd j) (hf : Fits k j) :
    ∃ u : ℕ, Odd u ∧ u ∣ k ∧ j = (2 * 2 ^ e) * u := by
  obtain ⟨a, ha⟩ := fits_twice hf
  let d := j / 2
  let q := j + 1 + 2 * a
  have he : j % 2 = 0 := by rw [Nat.odd_iff] at hj; omega
  have hd : j = 2 * d := by dsimp [d]; omega
  have hq : Odd q := by rw [Nat.odd_iff]; dsimp [q]; omega
  have hkq : k = d * q := by
    change 2 * k = j * q at ha
    rw [hd, Nat.mul_assoc] at ha
    omega
  have hpow : 2 ^ e ∣ d := by
    apply ((Nat.coprime_two_left.mpr hq).pow_left e).dvd_of_dvd_mul_right
    rw [← hkq, hk]
    exact dvd_mul_right _ _
  obtain ⟨u, hu⟩ := hpow
  have hmu : m = u * q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ e from pow_pos (by decide) e)
    rw [← Nat.mul_assoc, ← hu, ← hkq, hk]
  refine ⟨u, (Nat.odd_mul.mp (hmu ▸ hm)).1, ⟨2 ^ e * q, ?_⟩, ?_⟩
  · rw [hkq, hu]
    ring
  · rw [hd, hu, Nat.mul_assoc]

/-- Within every prefix, the odd part of an even length is a distinct odd length. -/
private theorem even_card_le_odd {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (evenLengths k t).card ≤ (oddLengths k t).card := by
  obtain ⟨e, m, hm, heq⟩ := odd_factorization k hk
  let c : ℕ := 2 * 2 ^ e
  have hc : 0 < c := by dsimp [c]; positivity
  have factor : ∀ j ∈ evenLengths k t, ∃ u : ℕ, Odd u ∧ u ∣ k ∧ j = c * u := by
    intro j hj
    obtain ⟨_, ho, hf⟩ := mem_evenLengths.mp hj
    exact even_length_factor hm heq ho hf
  apply card_le_card_of_injOn (fun j => j / c)
  · intro j hj
    change j ∈ evenLengths k t at hj
    change j / c ∈ oddLengths k t
    obtain ⟨u, ho, hdiv, hu⟩ := factor j hj
    have hjt := (mem_evenLengths.mp hj).1.2
    have huj : u ≤ j := hu ▸ Nat.le_mul_of_pos_left u hc
    have hul := (le_rowLen_iff k j).mpr (fits_le (mem_evenLengths.mp hj).2.2)
    rw [hu, Nat.mul_div_cancel_left _ hc]
    exact mem_oddLengths.mpr ⟨⟨by rw [Nat.odd_iff] at ho; omega, huj.trans hjt⟩, ho,
      fits_odd_of_dvd ho ((le_rowLen_iff k u).mp (huj.trans hul)) hdiv⟩
  · intro a ha b hb he
    change a ∈ evenLengths k t at ha
    change b ∈ evenLengths k t at hb
    change a / c = b / c at he
    obtain ⟨u, _, _, hu⟩ := factor a ha
    obtain ⟨v, _, _, hv⟩ := factor b hb
    rw [hu, hv, Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc] at he
    rw [hu, hv, he]

private theorem signed_delta (k j : ℕ) (hj : 0 < j) :
    (-1 : ℤ) ^ (j - 1) * dyckDelta k j =
      (if Odd j ∧ Fits k j then 1 else 0) - (if ¬ Odd j ∧ Fits k j then 1 else 0) := by
  rw [delta_eq k j hj]
  by_cases ho : Odd j
  · have he : Even (j - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
    by_cases hf : Fits k j <;> simp [he.neg_one_pow, ho, hf]
  · have he : Odd (j - 1) := by rw [Nat.odd_iff] at ho ⊢; omega
    by_cases hf : Fits k j <;> simp [he.neg_one_pow, ho, hf]

private theorem width_eq (k t : ℕ) :
    srsWidth k t = ((oddLengths k t).card : ℤ) - ((evenLengths k t).card : ℤ) := by
  unfold srsWidth
  have hp := sum_boole (R := ℤ) (fun j => Odd j ∧ Fits k j) (Icc 1 t)
  have hn := sum_boole (R := ℤ) (fun j => ¬ Odd j ∧ Fits k j) (Icc 1 t)
  change _ = ((oddLengths k t).card : ℤ) at hp
  change _ = ((evenLengths k t).card : ℤ) at hn
  rw [← hp, ← hn, ← sum_sub_distrib]
  exact sum_congr rfl fun j hj => signed_delta k j (mem_Icc.mp hj).1

private theorem width_nonneg {k : ℕ} (hk : 0 < k) (t : ℕ) : 0 ≤ srsWidth k t := by
  rw [width_eq]
  have h := even_card_le_odd hk t
  omega

private theorem width_step (k j : ℕ) (hj : 0 < j) :
    srsWidth k j = srsWidth k (j - 1) +
      ((if Odd j ∧ Fits k j then 1 else 0) - (if ¬ Odd j ∧ Fits k j then 1 else 0)) := by
  unfold srsWidth
  have h : Icc 1 j = insert j (Icc 1 (j - 1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hjnot : j ∉ Icc 1 (j - 1) := by simp only [mem_Icc]; omega
  conv_lhs => rw [h, sum_insert hjnot]
  rw [add_comm, signed_delta k j hj]

private def layerIntervals (k h : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (rowLen k) ×ˢ Icc 1 (rowLen k)).filter fun p =>
    p.1 ≤ p.2 ∧
    (∀ j ∈ Icc p.1 p.2, (h : ℤ) ≤ srsWidth k j) ∧
    (p.1 = 1 ∨ srsWidth k (p.1 - 1) < (h : ℤ)) ∧
    (p.2 = rowLen k ∨ srsWidth k (p.2 + 1) < (h : ℤ)))

private theorem mem_layerIntervals {k h l r : ℕ} :
    (l, r) ∈ layerIntervals k h ↔
      (1 ≤ l ∧ l ≤ rowLen k) ∧ (1 ≤ r ∧ r ≤ rowLen k) ∧ l ≤ r ∧
      (∀ j ∈ Icc l r, (h : ℤ) ≤ srsWidth k j) ∧
      (l = 1 ∨ srsWidth k (l - 1) < (h : ℤ)) ∧
      (r = rowLen k ∨ srsWidth k (r + 1) < (h : ℤ)) := by
  simp only [layerIntervals, mem_filter, mem_product, mem_Icc, and_assoc]

private theorem width_zero (k : ℕ) : srsWidth k 0 = 0 := by
  simp [srsWidth]

/-- A left endpoint records an odd length and determines its layer. -/
private theorem interval_start {k h l r : ℕ} (hh : 1 ≤ h)
    (hi : (l, r) ∈ layerIntervals k h) :
    l ∈ oddLengths k (rowLen k) ∧ (h : ℤ) = srsWidth k l := by
  obtain ⟨hl, _, hlr, hall, hleft, _⟩ := mem_layerIntervals.mp hi
  have hw := hall l (mem_Icc.mpr ⟨le_rfl, hlr⟩)
  have hp : srsWidth k (l - 1) < (h : ℤ) := by
    rcases hleft with rfl | hp
    · simpa [width_zero] using (show 0 < (h : ℤ) by omega)
    · exact hp
  have hs := width_step k l hl.1
  by_cases ho : Odd l <;> by_cases hf : Fits k l <;> simp [ho, hf] at hs
  · exact ⟨mem_oddLengths.mpr ⟨hl, ho, hf⟩, by omega⟩
  all_goals omega

private theorem interval_end_unique {k h l r s : ℕ}
    (hr : (l, r) ∈ layerIntervals k h) (hs : (l, s) ∈ layerIntervals k h) : r = s := by
  have no_lt : ∀ {a b : ℕ}, (l, a) ∈ layerIntervals k h →
      (l, b) ∈ layerIntervals k h → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨_, _, hla, _, _, hright⟩ := mem_layerIntervals.mp ha
    obtain ⟨_, hb, _, hall, _, _⟩ := mem_layerIntervals.mp hb
    have hw := hall (a + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rcases hright with he | hw'
    · omega
    · exact (not_lt_of_ge hw) hw'
  exact le_antisymm (le_of_not_gt (no_lt hs hr)) (le_of_not_gt (no_lt hr hs))

/-- The first index outside the layer determines the end of the interval. -/
private theorem interval_exists {k h l : ℕ} (hl : l ∈ Icc 1 (rowLen k))
    (hprev : srsWidth k (l - 1) < (h : ℤ)) (hstart : (h : ℤ) ≤ srsWidth k l) :
    ∃ r, (l, r) ∈ layerIntervals k h := by
  obtain ⟨hl₁, hl₂⟩ := mem_Icc.mp hl
  let Bad : ℕ → Prop := fun j => l ≤ j ∧ (rowLen k < j ∨ srsWidth k j < (h : ℤ))
  have hend : Bad (rowLen k + 1) := ⟨by omega, Or.inl (by omega)⟩
  have hex : ∃ j, Bad j := ⟨_, hend⟩
  let first := Nat.find hex
  have hfirst : Bad first := Nat.find_spec hex
  have hfirst_le : first ≤ rowLen k + 1 := Nat.find_min' hex hend
  have hfirst_lt : l < first := by
    obtain ⟨hle, hbad⟩ := hfirst
    by_contra! h
    have he : first = l := by omega
    rcases hbad with hj | hj <;> (rw [he] at hj; omega)
  refine ⟨first - 1, mem_layerIntervals.mpr ⟨⟨hl₁, hl₂⟩, ⟨by omega, by omega⟩,
    by omega, ?_, Or.inr hprev, ?_⟩⟩
  · intro j hj
    have hlj := (mem_Icc.mp hj).1
    have hjf : j < first := by have := (mem_Icc.mp hj).2; omega
    exact le_of_not_gt fun hw => Nat.find_min hex hjf ⟨hlj, Or.inr hw⟩
  · by_cases hr : first - 1 = rowLen k
    · exact Or.inl hr
    · have hle : first ≤ rowLen k := by omega
      have hw := hfirst.2.resolve_left (not_lt_of_ge hle)
      exact Or.inr (by rwa [show first - 1 + 1 = first by omega])

private theorem octantSubparts_eq {k : ℕ} (hk : 0 < k) :
    octantSubparts k = (oddLengths k (rowLen k)).card := by
  change (∑ h ∈ Icc 1 (maxWidth k), (layerIntervals k h).card) = _
  rw [← card_sigma]
  apply card_bij (fun p _ => p.2.1)
  · rintro ⟨h, l, r⟩ hp
    obtain ⟨hh, hi⟩ := mem_sigma.mp hp
    exact (interval_start (mem_Icc.mp hh).1 hi).1
  · rintro ⟨h, l, r⟩ hp ⟨g, a, b⟩ hq he
    change l = a at he
    subst a
    obtain ⟨hh, hi⟩ := mem_sigma.mp hp
    obtain ⟨hg, hj⟩ := mem_sigma.mp hq
    have h₁ : (h : ℤ) = srsWidth k l := (interval_start (mem_Icc.mp hh).1 hi).2
    have h₂ : (g : ℤ) = srsWidth k l := (interval_start (mem_Icc.mp hg).1 hj).2
    have he : h = g := by omega
    subst g
    obtain rfl := interval_end_unique hi hj
    rfl
  · intro l hl
    obtain ⟨hlb, ho, hf⟩ := mem_oddLengths.mp hl
    have hstep := width_step k l hlb.1
    simp [ho, hf] at hstep
    have hnon := width_nonneg hk (l - 1)
    let h := (srsWidth k l).toNat
    have hh : (h : ℤ) = srsWidth k l := Int.toNat_of_nonneg (by omega)
    have hmax : h ≤ maxWidth k := le_sup (f := fun j => (srsWidth k j).toNat) (mem_Icc.mpr hlb)
    obtain ⟨r, hr⟩ := interval_exists (h := h) (mem_Icc.mpr hlb) (by omega) hh.le
    have hmin : 1 ≤ h := by omega
    exact ⟨⟨h, l, r⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmin, hmax⟩, hr⟩, rfl⟩

end OMA.OeisA285901Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285901.main := by
  intro n _
  unfold a285901
  apply Finset.sum_congr rfl
  intro k hk
  rw [OeisA285901Proof.oddConsecPartitions_eq,
    OeisA285901Proof.octantSubparts_eq (Finset.mem_Icc.mp hk).1]
