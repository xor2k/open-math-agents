import OMAStatements.S_mo_251560
import Mathlib.Tactic

/-!
Crossing polynomials of red-blue perfect matchings:
equivalence of closed segment intersection with the bounding-box and orientation test,
multivariate expansion over crossing masks weighted by partial-injection factorials,
characterization of attainable crossing polynomials via realized profiles, and n = 2.
-/

namespace Mo251560Proof

open OMA.S_mo_251560 Polynomial
open scoped Classical

private lemma closedMeet_symm {a b c d : Point} (h : closedMeet a b c d) :
    closedMeet c d a b := by
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  exact ⟨s, t, hs0, hs1, ht0, ht1, hx.symm, hy.symm⟩

private lemma intervalOverlap_symm {a b c d : ℝ} (h : intervalOverlap a b c d) :
    intervalOverlap c d a b := by
  unfold intervalOverlap at h ⊢
  rwa [max_comm (min c d) (min a b), min_comm (max c d) (max a b)]

private lemma testMeet_symm {a b c d : Point} (h : testMeet a b c d) :
    testMeet c d a b := by
  rcases h with ⟨⟨hbx, hby⟩, h1, h2⟩
  exact ⟨⟨intervalOverlap_symm hbx, intervalOverlap_symm hby⟩, h2, h1⟩

private lemma mem_Icc_of_convex {x y t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min x y ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ max x y := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy]
    constructor <;> nlinarith
  · rw [min_eq_right hxy, max_eq_left hxy]
    constructor <;> nlinarith

private lemma orient_mul_nonpos_of_closedMeet {a b c d : Point}
    (h : closedMeet a b c d) : orient a b c * orient a b d ≤ 0 := by
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  have hlin : (1 - s) * orient a b c + s * orient a b d = 0 := by
    have h1 : (1 - s) * orient a b c + s * orient a b d =
        (b.1 - a.1) * ((c.2 + s * (d.2 - c.2)) - a.2) -
        (b.2 - a.2) * ((c.1 + s * (d.1 - c.1)) - a.1) := by
      simp only [orient]
      ring
    rw [h1, ← hx, ← hy]
    ring
  have hid : orient a b c * orient a b d + s * (orient a b d) ^ 2 +
      (1 - s) * (orient a b c) ^ 2 =
      (orient a b c + orient a b d) * ((1 - s) * orient a b c + s * orient a b d) := by
    ring
  rw [hlin, mul_zero] at hid
  nlinarith [sq_nonneg (orient a b c), sq_nonneg (orient a b d)]

private lemma closedMeet_imp_testMeet {a b c d : Point} (h : closedMeet a b c d) :
    testMeet a b c d := by
  refine ⟨⟨?_, ?_⟩, orient_mul_nonpos_of_closedMeet h,
    orient_mul_nonpos_of_closedMeet (closedMeet_symm h)⟩
  · rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, _⟩
    have h1 := mem_Icc_of_convex (x := a.1) (y := b.1) ht0 ht1
    have h2 := mem_Icc_of_convex (x := c.1) (y := d.1) hs0 hs1
    rw [hx] at h1
    exact le_trans (max_le h1.1 h2.1) (le_min h1.2 h2.2)
  · rcases h with ⟨t, s, ht0, ht1, hs0, hs1, _, hy⟩
    have h1 := mem_Icc_of_convex (x := a.2) (y := b.2) ht0 ht1
    have h2 := mem_Icc_of_convex (x := c.2) (y := d.2) hs0 hs1
    rw [hy] at h1
    exact le_trans (max_le h1.1 h2.1) (le_min h1.2 h2.2)

private lemma unit_interval_of_mul_sub_nonneg {t : ℝ} (h : 0 ≤ t * (1 - t)) :
    0 ≤ t ∧ t ≤ 1 := by
  constructor <;> nlinarith

private lemma between_param {x y z : ℝ} (hxy : x ≠ y) (h1 : min x y ≤ z) (h2 : z ≤ max x y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x + t * (y - x) = z := by
  have hmul : 0 ≤ ((z - x) / (y - x)) * (1 - (z - x) / (y - x)) := by
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hid : ((z - x) / (y - x)) * (1 - (z - x) / (y - x)) =
        ((z - x) * (y - z)) / (y - x) ^ 2 := by
      field_simp
      ring
    rw [hid]
    apply div_nonneg _ (sq_nonneg _)
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle] at h1
      rw [max_eq_right hle] at h2
      nlinarith
    · rw [min_eq_right hle] at h1
      rw [max_eq_left hle] at h2
      nlinarith
  refine ⟨(z - x) / (y - x), (unit_interval_of_mul_sub_nonneg hmul).1,
    (unit_interval_of_mul_sub_nonneg hmul).2, ?_⟩
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  field_simp
  ring

private lemma testMeet_imp_closedMeet_of_ne {a b c d : Point}
    (h : testMeet a b c d) (hab : a.1 ≠ b.1 ∨ a.2 ≠ b.2) :
    closedMeet a b c d := by
  rcases h with ⟨⟨hbx, hby⟩, ho1, ho2⟩
  set D : ℝ := (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)
  have hD1 : orient a b d - orient a b c = D := by
    simp only [orient, D]
    ring
  have hD2 : orient c d a - orient c d b = D := by
    simp only [orient, D]
    ring
  by_cases hD : D ≠ 0
  · have hm_t : 0 ≤ (orient c d a / D) * (1 - orient c d a / D) := by
      have hid : (orient c d a / D) * (1 - orient c d a / D) =
          -(orient c d a * orient c d b) / D ^ 2 := by
        have hb : orient c d b = orient c d a - D := by linarith [hD2]
        rw [hb]
        field_simp
        ring
      rw [hid]
      exact div_nonneg (neg_nonneg.mpr ho2) (sq_nonneg D)
    have hm_s : 0 ≤ (-orient a b c / D) * (1 - -orient a b c / D) := by
      have hid : (-orient a b c / D) * (1 - -orient a b c / D) =
          -(orient a b c * orient a b d) / D ^ 2 := by
        have hd : orient a b d = orient a b c + D := by linarith [hD1]
        rw [hd]
        field_simp
        ring
      rw [hid]
      exact div_nonneg (neg_nonneg.mpr ho1) (sq_nonneg D)
    refine ⟨orient c d a / D, -orient a b c / D,
      (unit_interval_of_mul_sub_nonneg hm_t).1,
      (unit_interval_of_mul_sub_nonneg hm_t).2,
      (unit_interval_of_mul_sub_nonneg hm_s).1,
      (unit_interval_of_mul_sub_nonneg hm_s).2, ?_, ?_⟩
    · field_simp
      simp only [orient, D]
      ring
    · field_simp
      simp only [orient, D]
      ring
  · push Not at hD
    have hor1 : orient a b c = 0 := by
      have hsq : orient a b c * orient a b c ≤ 0 := by
        have : orient a b d = orient a b c := by linarith [hD1, hD]
        simpa [this] using ho1
      nlinarith [sq_nonneg (orient a b c)]
    rcases hab with hab1 | hab2
    · by_cases hdc1 : d.1 = c.1
      · have hdc2 : d.2 = c.2 := by
          have hsub : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab1.symm
          have hmul : (b.1 - a.1) * (d.2 - c.2) = 0 := by
            have : D = (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) := rfl
            rw [hdc1, sub_self, mul_zero, sub_zero] at this
            linarith [this, hD]
          rcases mul_eq_zero.mp hmul with h0 | h0
          · exact absurd h0 hsub
          · exact sub_eq_zero.mp h0
        have hcmin : min c.1 d.1 = c.1 := by rw [hdc1, min_self]
        have hcmax : max c.1 d.1 = c.1 := by rw [hdc1, max_self]
        have hbox' : max (min a.1 b.1) c.1 ≤ min (max a.1 b.1) c.1 := by
          simpa [intervalOverlap, hcmin, hcmax] using hbx
        have hc_ge : min a.1 b.1 ≤ c.1 :=
          le_trans (le_max_left (min a.1 b.1) c.1) (le_trans hbox' (min_le_right _ _))
        have hc_le : c.1 ≤ max a.1 b.1 :=
          le_trans (le_max_right (min a.1 b.1) c.1) (le_trans hbox' (min_le_left _ _))
        rcases between_param hab1 hc_ge hc_le with ⟨t, ht0, ht1, htx⟩
        refine ⟨t, 0, ht0, ht1, le_rfl, zero_le_one, ?_, ?_⟩
        · simp [htx]
        · have hyid : (b.1 - a.1) * (a.2 + t * (b.2 - a.2) - c.2) =
              (b.2 - a.2) * (a.1 + t * (b.1 - a.1) - c.1) - orient a b c := by
            simp only [orient]
            ring
          rw [htx, sub_self, mul_zero, hor1, sub_zero] at hyid
          rcases mul_eq_zero.mp hyid with h0 | h0
          · exact absurd h0 (sub_ne_zero.mpr hab1.symm)
          · simp [sub_eq_zero.mp h0]
      · set x : ℝ := max (min a.1 b.1) (min c.1 d.1)
        have hxa1 : min a.1 b.1 ≤ x := le_max_left _ _
        have hxa2 : x ≤ max a.1 b.1 := le_trans hbx (min_le_left _ _)
        have hxc1 : min c.1 d.1 ≤ x := le_max_right _ _
        have hxc2 : x ≤ max c.1 d.1 := le_trans hbx (min_le_right _ _)
        rcases between_param hab1 hxa1 hxa2 with ⟨t, ht0, ht1, htx⟩
        rcases between_param (Ne.symm hdc1) hxc1 hxc2 with ⟨s, hs0, hs1, hsx⟩
        refine ⟨t, s, ht0, ht1, hs0, hs1, ?_, ?_⟩
        · rw [htx, hsx]
        · have hyid : (b.1 - a.1) * ((a.2 + t * (b.2 - a.2)) - (c.2 + s * (d.2 - c.2))) =
              (b.2 - a.2) * ((a.1 + t * (b.1 - a.1)) - (c.1 + s * (d.1 - c.1))) -
              orient a b c - s * D := by
            simp only [orient, D]
            ring
          rw [htx, hsx, sub_self, mul_zero, hor1, hD, mul_zero, sub_zero, sub_zero] at hyid
          rcases mul_eq_zero.mp hyid with h0 | h0
          · exact absurd h0 (sub_ne_zero.mpr hab1.symm)
          · exact sub_eq_zero.mp h0
    · by_cases hdc2 : d.2 = c.2
      · have hdc1 : d.1 = c.1 := by
          have hsub : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hab2.symm
          have hmul : (b.2 - a.2) * (d.1 - c.1) = 0 := by
            have : D = (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) := rfl
            rw [hdc2, sub_self, mul_zero, zero_sub] at this
            linarith [this, hD]
          rcases mul_eq_zero.mp hmul with h0 | h0
          · exact absurd h0 hsub
          · exact sub_eq_zero.mp h0
        have hcmin : min c.2 d.2 = c.2 := by rw [hdc2, min_self]
        have hcmax : max c.2 d.2 = c.2 := by rw [hdc2, max_self]
        have hbox' : max (min a.2 b.2) c.2 ≤ min (max a.2 b.2) c.2 := by
          simpa [intervalOverlap, hcmin, hcmax] using hby
        have hc_ge : min a.2 b.2 ≤ c.2 :=
          le_trans (le_max_left _ _) (le_trans hbox' (min_le_right _ _))
        have hc_le : c.2 ≤ max a.2 b.2 :=
          le_trans (le_max_right _ _) (le_trans hbox' (min_le_left _ _))
        rcases between_param hab2 hc_ge hc_le with ⟨t, ht0, ht1, hty⟩
        refine ⟨t, 0, ht0, ht1, le_rfl, zero_le_one, ?_, ?_⟩
        · have hxid : (b.2 - a.2) * (a.1 + t * (b.1 - a.1) - c.1) =
              (b.1 - a.1) * (a.2 + t * (b.2 - a.2) - c.2) + orient a b c := by
            simp only [orient]
            ring
          rw [hty, sub_self, mul_zero, hor1, add_zero] at hxid
          rcases mul_eq_zero.mp hxid with h0 | h0
          · exact absurd h0 (sub_ne_zero.mpr hab2.symm)
          · simp [sub_eq_zero.mp h0]
        · simp [hty]
      · set y : ℝ := max (min a.2 b.2) (min c.2 d.2)
        have hya1 : min a.2 b.2 ≤ y := le_max_left _ _
        have hya2 : y ≤ max a.2 b.2 := le_trans hby (min_le_left _ _)
        have hyc1 : min c.2 d.2 ≤ y := le_max_right _ _
        have hyc2 : y ≤ max c.2 d.2 := le_trans hby (min_le_right _ _)
        rcases between_param hab2 hya1 hya2 with ⟨t, ht0, ht1, hty⟩
        rcases between_param (Ne.symm hdc2) hyc1 hyc2 with ⟨s, hs0, hs1, hsy⟩
        refine ⟨t, s, ht0, ht1, hs0, hs1, ?_, ?_⟩
        · have hxid : (b.2 - a.2) * ((a.1 + t * (b.1 - a.1)) - (c.1 + s * (d.1 - c.1))) =
              (b.1 - a.1) * ((a.2 + t * (b.2 - a.2)) - (c.2 + s * (d.2 - c.2))) +
              orient a b c + s * D := by
            simp only [orient, D]
            ring
          rw [hty, hsy, sub_self, mul_zero, hor1, hD, mul_zero, add_zero, add_zero] at hxid
          rcases mul_eq_zero.mp hxid with h0 | h0
          · exact absurd h0 (sub_ne_zero.mpr hab2.symm)
          · exact sub_eq_zero.mp h0
        · rw [hty, hsy]

private lemma testMeet_imp_closedMeet {a b c d : Point} (h : testMeet a b c d) :
    closedMeet a b c d := by
  by_cases hab : a.1 ≠ b.1 ∨ a.2 ≠ b.2
  · exact testMeet_imp_closedMeet_of_ne h hab
  · by_cases hcd : c.1 ≠ d.1 ∨ c.2 ≠ d.2
    · exact closedMeet_symm (testMeet_imp_closedMeet_of_ne (testMeet_symm h) hcd)
    · push Not at hab hcd
      rcases h with ⟨⟨hbx, hby⟩, _, _⟩
      have hx : a.1 = c.1 := by
        have hbx' : a.1 ≤ c.1 ∧ c.1 ≤ a.1 := by
          have : max a.1 c.1 ≤ min a.1 c.1 := by
            simpa [intervalOverlap, ← hab.1, ← hcd.1, min_self, max_self] using hbx
          exact ⟨le_trans (le_max_left _ _) (le_trans this (min_le_right _ _)),
            le_trans (le_max_right _ _) (le_trans this (min_le_left _ _))⟩
        linarith
      have hy : a.2 = c.2 := by
        have hby' : a.2 ≤ c.2 ∧ c.2 ≤ a.2 := by
          have : max a.2 c.2 ≤ min a.2 c.2 := by
            simpa [intervalOverlap, ← hab.2, ← hcd.2, min_self, max_self] using hby
          exact ⟨le_trans (le_max_left _ _) (le_trans this (min_le_right _ _)),
            le_trans (le_max_right _ _) (le_trans this (min_le_left _ _))⟩
        linarith
      refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ?_, ?_⟩ <;> simp [hx, hy]

private lemma closedMeet_iff_testMeet (a b c d : Point) :
    closedMeet a b c d ↔ testMeet a b c d :=
  ⟨closedMeet_imp_testMeet, testMeet_imp_closedMeet⟩

private lemma fitsMark_iff_eq_on_domain {n : ℕ} {U : Mask n} {p₀ p : Equiv.Perm (Fin n)}
    (hp₀ : ∀ m ∈ U, fitsMark p₀ m) :
    (∀ m ∈ U, fitsMark p m) ↔ ∀ i ∈ domain U, p i = p₀ i := by
  constructor
  · intro hp i hi
    simp only [domain, Finset.mem_union, Finset.mem_image] at hi
    rcases hi with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact (hp m hm).1.trans (hp₀ m hm).1.symm
    · exact (hp m hm).2.trans (hp₀ m hm).2.symm
  · intro hi m hm
    have h1 : m.1.1 ∈ domain U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
    have h2 : m.1.2 ∈ domain U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    exact ⟨(hi m.1.1 h1).trans (hp₀ m hm).1, (hi m.1.2 h2).trans (hp₀ m hm).2⟩

private def extendPerm {n : ℕ} (S : Finset (Fin n)) (r : Equiv.Perm {i : Fin n // i ∉ S}) :
    Equiv.Perm (Fin n) where
  toFun i := if hi : i ∈ S then i else (r ⟨i, hi⟩).1
  invFun i := if hi : i ∈ S then i else (r.symm ⟨i, hi⟩).1
  left_inv i := by
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hnot : (r ⟨i, hi⟩).1 ∉ S := (r ⟨i, hi⟩).2
      simp only [hnot, ↓reduceDIte]
      exact congrArg Subtype.val (r.symm_apply_apply ⟨i, hi⟩)
  right_inv i := by
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hnot : (r.symm ⟨i, hi⟩).1 ∉ S := (r.symm ⟨i, hi⟩).2
      simp only [hnot, ↓reduceDIte]
      exact congrArg Subtype.val (r.apply_symm_apply ⟨i, hi⟩)

private def permFixingDomainEquiv {n : ℕ} (S : Finset (Fin n)) (p₀ : Equiv.Perm (Fin n)) :
    {p : Equiv.Perm (Fin n) // ∀ i ∈ S, p i = p₀ i} ≃
      Equiv.Perm {i : Fin n // i ∉ S} where
  toFun p :=
    { toFun := fun ⟨i, hi⟩ => ⟨p₀.symm (p.1 i), by
        intro hmem
        have hp : p.1 (p₀.symm (p.1 i)) = p₀ (p₀.symm (p.1 i)) := p.2 _ hmem
        rw [p₀.apply_symm_apply] at hp
        have hinj : p₀.symm (p.1 i) = i := p.1.injective hp
        exact hi (hinj ▸ hmem)⟩
      invFun := fun ⟨i, hi⟩ => ⟨p.1.symm (p₀ i), by
        intro hmem
        have hp : p.1 (p.1.symm (p₀ i)) = p₀ (p.1.symm (p₀ i)) := p.2 _ hmem
        rw [p.1.apply_symm_apply] at hp
        have hinj : p.1.symm (p₀ i) = i := p₀.symm.injective (by simpa using congrArg p₀.symm hp.symm)
        exact hi (hinj ▸ hmem)⟩
      left_inv := by
        intro ⟨i, hi⟩
        ext
        simp
      right_inv := by
        intro ⟨i, hi⟩
        ext
        simp }
  invFun r := ⟨p₀ * extendPerm S r, fun i hi => by simp [Equiv.Perm.mul_apply, extendPerm, hi]⟩
  left_inv p := by
    ext i
    simp only [Equiv.Perm.mul_apply, extendPerm, Equiv.coe_fn_mk]
    by_cases hi : i ∈ S
    · simp [hi, p.2 i hi]
    · simp [hi]
  right_inv r := by
    ext ⟨i, hi⟩
    simp [Equiv.Perm.mul_apply, extendPerm, hi]

private lemma card_filter_fitsMark {n : ℕ} (U : Mask n) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m).card = weight U := by
  unfold weight
  split_ifs with h
  · rcases h with ⟨p₀, hp₀⟩
    have heq : (Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m) =
        Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ i ∈ domain U, p i = p₀ i := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact fitsMark_iff_eq_on_domain hp₀
    rw [heq, ← Fintype.card_subtype]
    rw [Fintype.card_congr (permFixingDomainEquiv (domain U) p₀), Fintype.card_perm]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    exact h ⟨p, hp⟩

private lemma prod_one_add {α R : Type*} [CommRing R] (s : Finset α) (f : α → R) :
    ∏ a ∈ s, (1 + f a) = ∑ t ∈ s.powerset, ∏ a ∈ t, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [add_mul, one_mul, Finset.sum_image]
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun hmem => ha (Finset.mem_powerset.mp ht hmem)
        rw [Finset.prod_insert hat]
      · intro t₁ ht₁ t₂ ht₂ h12
        have h1 : a ∉ t₁ := fun hmem => ha (Finset.mem_powerset.mp ht₁ hmem)
        have h2 : a ∉ t₂ := fun hmem => ha (Finset.mem_powerset.mp ht₂ hmem)
        have := congrArg (fun u => Finset.erase u a) h12
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      rcases ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

private lemma mem_geomMask {n : ℕ} (A B : Fin n → Point) (m : Mark n) :
    m ∈ geomMask A B ↔ valid m ∧ testMeet (A m.1.1) (B m.2.1) (A m.1.2) (B m.2.2) := by
  unfold geomMask
  simp

private lemma mem_crosses {n : ℕ} (A B : Fin n → Point) (p : Equiv.Perm (Fin n)) (ij : Pair n) :
    ij ∈ crosses A B p ↔ ij.1 < ij.2 ∧ closedMeet (A ij.1) (B (p ij.1)) (A ij.2) (B (p ij.2)) := by
  unfold crosses
  simp

private lemma part1_identity (n : ℕ) (A B : Fin n → Point) (R : Type) [CommRing R]
    (z : Pair n → R) :
    ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij =
      ∑ U ∈ (geomMask A B).powerset, (weight U : R) * ∏ m ∈ U, (z m.1 - 1) := by
  have hterm : ∀ p : Equiv.Perm (Fin n),
      ∏ ij ∈ crosses A B p, z ij =
        ∑ U ∈ (geomMask A B).powerset,
          if (∀ m ∈ U, fitsMark p m) then ∏ m ∈ U, (z m.1 - 1) else 0 := by
    intro p
    let Mp : Mask n := (geomMask A B).filter fun m => fitsMark p m
    have hMp : Mp = (crosses A B p).image (fun ij => (ij, (p ij.1, p ij.2))) := by
      ext m
      rw [Finset.mem_filter, Finset.mem_image, mem_geomMask]
      simp only [mem_crosses, valid, fitsMark, closedMeet_iff_testMeet]
      constructor
      · rintro ⟨⟨⟨hlt, hne⟩, htm⟩, hp1, hp2⟩
        refine ⟨m.1, ⟨hlt, ?_⟩, ?_⟩
        · simpa [hp1, hp2] using htm
        · ext <;> simp [hp1, hp2]
      · rintro ⟨ij, ⟨hlt, htm⟩, rfl⟩
        refine ⟨⟨⟨hlt, fun heq => absurd (p.injective heq) (ne_of_lt hlt)⟩, ?_⟩, rfl, rfl⟩
        simpa using htm
    have hprod1 : ∏ ij ∈ crosses A B p, z ij = ∏ m ∈ Mp, z m.1 := by
      rw [hMp, Finset.prod_image (fun x _ y _ hxy => congrArg Prod.fst hxy)]
    have hprod2 : ∏ m ∈ Mp, z m.1 = ∏ m ∈ Mp, (1 + (z m.1 - 1)) := by
      refine Finset.prod_congr rfl fun m _ => by ring
    have hpow : Mp.powerset = (geomMask A B).powerset.filter fun U => ∀ m ∈ U, fitsMark p m := by
      ext U
      simp only [Mp, Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
      constructor
      · intro hU
        exact ⟨fun m hm => (hU hm).1, fun m hm => (hU hm).2⟩
      · rintro ⟨h1, h2⟩ m hm
        exact ⟨h1 hm, h2 m hm⟩
    rw [hprod1, hprod2, prod_one_add, hpow, Finset.sum_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hsum : (∑ p : Equiv.Perm (Fin n),
      if ∀ m ∈ U, fitsMark p m then ∏ m ∈ U, (z m.1 - 1) else 0) =
      ((Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m).card : R) *
        ∏ m ∈ U, (z m.1 - 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_filter_fitsMark]

private lemma crossingPolynomial_eq_profile_comp {n : ℕ} (A B : Fin n → Point) :
    crossingPolynomial A B = (profile (geomMask A B)).comp (X - 1) := by
  have h := part1_identity n A B (Polynomial ℤ) (fun _ => X)
  have hlhs : crossingPolynomial A B =
      ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, (X : Polynomial ℤ) := by
    simp only [crossingPolynomial, Finset.prod_const]
  have hrhs : (profile (geomMask A B)).comp (X - 1) =
      ∑ U ∈ (geomMask A B).powerset, (weight U : Polynomial ℤ) * ∏ _m ∈ U, (X - 1) := by
    change (Polynomial.compRingHom (X - 1)) (profile (geomMask A B)) = _
    have hX : (X - 1 : Polynomial ℤ).compRingHom X = X - 1 := X_comp
    simp only [profile, map_sum, map_mul, map_pow, map_natCast, Finset.prod_const, hX]
  rw [hlhs, hrhs]
  exact h

private lemma realization_iff_exists_geomMask {n : ℕ} (T : Mask n) :
    realization T ↔ ∃ A B : Fin n → Point, distinct A B ∧ geomMask A B = T := by
  constructor
  · rintro ⟨A, B, hd, hT⟩
    refine ⟨A, B, hd, ?_⟩
    ext m
    rw [mem_geomMask]
    exact (hT m).symm
  · rintro ⟨A, B, hd, rfl⟩
    exact ⟨A, B, hd, mem_geomMask A B⟩

private lemma comp_X_sub_one_injective :
    Function.Injective (fun g : Polynomial ℤ => g.comp (X - 1)) := by
  intro g₁ g₂ h
  have h' := congrArg (fun p : Polynomial ℤ => p.comp (X + 1)) h
  dsimp only at h'
  rw [comp_assoc, comp_assoc] at h'
  have hX : (X - 1 : Polynomial ℤ).comp (X + 1) = X := by
    simp only [sub_comp, X_comp, one_comp]
    ring
  simpa [hX] using h'

private lemma part2_identity (n : ℕ) :
    attainable n = ↑((profiles n).image (fun g => g.comp (X - 1))) ∧
      Nat.card (attainable n) = (profiles n).card := by
  have hatt : attainable n = ↑((profiles n).image (fun g => g.comp (X - 1))) := by
    ext f
    simp only [attainable, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      profiles, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨A, B, hd, rfl⟩
      refine ⟨profile (geomMask A B), ⟨geomMask A B, ?_, rfl⟩,
        (crossingPolynomial_eq_profile_comp A B).symm⟩
      exact (realization_iff_exists_geomMask (geomMask A B)).mpr ⟨A, B, hd, rfl⟩
    · rintro ⟨g, ⟨T, hT, rfl⟩, rfl⟩
      rcases (realization_iff_exists_geomMask T).mp hT with ⟨A, B, hd, rfl⟩
      exact ⟨A, B, hd, crossingPolynomial_eq_profile_comp A B⟩
  refine ⟨hatt, ?_⟩
  rw [hatt, Nat.card_eq_fintype_card]
  simpa using Finset.card_image_of_injective (profiles n) comp_X_sub_one_injective

private lemma univ_perm_fin2 :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases hfin2 (p 0) with h0 | h0
  · left
    ext i
    fin_cases i
    · simp [h0]
    · have h1 : p 1 ≠ p 0 := p.injective.ne (by decide)
      rw [h0] at h1
      rcases hfin2 (p 1) with h1v | h1v
      · exact absurd h1v h1
      · simp [h1v]
  · right
    ext i
    fin_cases i
    · simp [h0]
    · have h1 : p 1 ≠ p 0 := p.injective.ne (by decide)
      rw [h0] at h1
      rcases hfin2 (p 1) with h1v | h1v
      · simp [h1v]
      · exact absurd h1v h1

private lemma crosses_fin2 (A B : Fin 2 → Point) (p : Equiv.Perm (Fin 2)) :
    crosses A B p =
      if closedMeet (A 0) (B (p 0)) (A 1) (B (p 1)) then {(0, 1)} else ∅ := by
  ext ⟨i, j⟩
  rw [mem_crosses]
  split_ifs with hm
  · simp only [Finset.mem_singleton, Prod.ext_iff]
    fin_cases i <;> fin_cases j <;> simp [hm]
  · simp only [Finset.notMem_empty, iff_false, not_and]
    fin_cases i <;> fin_cases j <;> simp [hm]

private lemma crossingPolynomial_fin2 (A B : Fin 2 → Point) :
    crossingPolynomial A B =
      (if closedMeet (A 0) (B 0) (A 1) (B 1) then X else 1) +
        (if closedMeet (A 0) (B 1) (A 1) (B 0) then X else 1) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
    simp at this
  rw [crossingPolynomial, univ_perm_fin2, Finset.sum_pair hne]
  rw [crosses_fin2 A B 1, crosses_fin2 A B (Equiv.swap 0 1)]
  have h10 : ((1 : Equiv.Perm (Fin 2)) 0) = 0 := rfl
  have h11 : ((1 : Equiv.Perm (Fin 2)) 1) = 1 := rfl
  have hs0 : (Equiv.swap (0 : Fin 2) 1 0) = 1 := by decide
  have hs1 : (Equiv.swap (0 : Fin 2) 1 1) = 0 := by decide
  congr 1
  · by_cases hm : closedMeet (A 0) (B 0) (A 1) (B 1)
    · have hm' : closedMeet (A 0) (B ((1 : Equiv.Perm (Fin 2)) 0))
          (A 1) (B ((1 : Equiv.Perm (Fin 2)) 1)) := by simpa [h10, h11] using hm
      rw [if_pos hm', if_pos hm]
      simp
    · have hm' : ¬ closedMeet (A 0) (B ((1 : Equiv.Perm (Fin 2)) 0))
          (A 1) (B ((1 : Equiv.Perm (Fin 2)) 1)) := by simpa [h10, h11] using hm
      rw [if_neg hm', if_neg hm]
      simp
  · by_cases hm : closedMeet (A 0) (B 1) (A 1) (B 0)
    · have hm' : closedMeet (A 0) (B ((Equiv.swap 0 1) 0))
          (A 1) (B ((Equiv.swap 0 1) 1)) := by simpa [hs0, hs1] using hm
      rw [if_pos hm', if_pos hm]
      simp
    · have hm' : ¬ closedMeet (A 0) (B ((Equiv.swap 0 1) 0))
          (A 1) (B ((Equiv.swap 0 1) 1)) := by simpa [hs0, hs1] using hm
      rw [if_neg hm', if_neg hm]
      simp

private lemma distinct_of_points {A B : Fin 2 → Point}
    (h01 : A 0 ≠ A 1) (h02 : A 0 ≠ B 0) (h03 : A 0 ≠ B 1)
    (h12 : A 1 ≠ B 0) (h13 : A 1 ≠ B 1) (h23 : B 0 ≠ B 1) :
    distinct A B := by
  intro x y hxy
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · fin_cases i <;> fin_cases j <;> simp_all

private lemma part3_classification :
    attainable 2 = {(2 : Polynomial ℤ), 1 + X, 2 * X} := by
  ext f
  simp only [attainable, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, B, _, rfl⟩
    rw [crossingPolynomial_fin2]
    split_ifs
    · right; right; ring
    · right; left; ring
    · right; left; ring
    · left; ring
  · rintro (rfl | rfl | rfl)
    · let A : Fin 2 → Point := ![(0, 0), (0, 2)]
      let B : Fin 2 → Point := ![(1, 0), (0, 1)]
      refine ⟨A, B, distinct_of_points ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
      · simp [A]
      · simp [A, B]
      · simp [A, B]
      · simp [A, B]
      · simp [A, B]
      · simp [B]
      · rw [crossingPolynomial_fin2]
        have hm1 : ¬ closedMeet (A 0) (B 0) (A 1) (B 1) := by
          rw [closedMeet_iff_testMeet]
          rintro ⟨⟨_, hby⟩, _⟩
          simp [A, B, intervalOverlap] at hby
          norm_num at hby
        have hm2 : ¬ closedMeet (A 0) (B 1) (A 1) (B 0) := by
          rw [closedMeet_iff_testMeet]
          rintro ⟨_, _, ho2⟩
          simp [A, B, orient] at ho2
        rw [if_neg hm1, if_neg hm2]
        ring
    · let A : Fin 2 → Point := ![(0, 0), (0, 1)]
      let B : Fin 2 → Point := ![(1, 0), (1, 1)]
      refine ⟨A, B, distinct_of_points ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
      · simp [A]
      · simp [A, B]
      · simp [A, B]
      · simp [A, B]
      · simp [A, B]
      · simp [B]
      · rw [crossingPolynomial_fin2]
        have hm1 : ¬ closedMeet (A 0) (B 0) (A 1) (B 1) := by
          rw [closedMeet_iff_testMeet]
          rintro ⟨⟨_, hby⟩, _⟩
          simp [A, B, intervalOverlap] at hby
          norm_num at hby
        have hm2 : closedMeet (A 0) (B 1) (A 1) (B 0) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
          · simp [A, B]
          · simp [A, B]
            norm_num
        rw [if_neg hm1, if_pos hm2]
    · let A : Fin 2 → Point := ![(0, 0), (1, 0)]
      let B : Fin 2 → Point := ![(2, 0), (3, 0)]
      refine ⟨A, B, distinct_of_points ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
      · simp [A]
      · simp [A, B]
      · simp [A, B]
      · simp [A, B]
      · simp [A, B]
      · simp [B]
      · rw [crossingPolynomial_fin2]
        have hm1 : closedMeet (A 0) (B 0) (A 1) (B 1) := by
          refine ⟨1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
            simp [A, B]
        have hm2 : closedMeet (A 0) (B 1) (A 1) (B 0) := by
          refine ⟨1 / 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
            simp [A, B]
        rw [if_pos hm1, if_pos hm2]
        ring

theorem solution : type_of% @OMA.S_mo_251560.main :=
  ⟨part1_identity, part2_identity, part3_classification⟩

end Mo251560Proof

theorem OMA.solution : type_of% @OMA.S_mo_251560.main :=
  Mo251560Proof.solution
