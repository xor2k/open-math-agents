import OMAStatements.S_mo_312857
import Mathlib

open OMA.S_mo_312857

namespace OMA.S_mo_312857_proof

variable {k : Type} [Field k] {n : ℕ}

lemma left_le_right (I : Interval n) : left I ≤ right I := by
  have := I.2.isLt
  simp only [left, right]
  omega

lemma interval_ext {I J : Interval n} (h1 : right I = right J) (h2 : left I = left J) : I = J := by
  obtain ⟨b, a⟩ := I
  obtain ⟨b', a'⟩ := J
  simp only [right, left] at h1 h2
  have hb : b = b' := Fin.ext h1
  subst hb
  have : a = a' := Fin.ext h2
  subst this
  rfl

/-- the same notion with the interval endpoints as plain numbers -/
def IsMapN (k : Type) [Field k] (aI bI aJ bJ : ℕ) (f : ℕ → k) : Prop :=
  (∀ t, ¬((aI ≤ t ∧ t ≤ bI) ∧ (aJ ≤ t ∧ t ≤ bJ)) → f t = 0) ∧
  ∀ s t, s ≤ t →
    (if (aJ ≤ s ∧ s ≤ bJ) ∧ (aJ ≤ t ∧ t ≤ bJ) then (1 : k) else 0) * f s =
      f t * (if (aI ≤ s ∧ s ≤ bI) ∧ (aI ≤ t ∧ t ≤ bI) then (1 : k) else 0)

lemma isMap_iff (I J : Interval n) (f : ℕ → k) :
    IsMap k I J f ↔ IsMapN k (left I) (right I) (left J) (right J) f := Iff.rfl

lemma canonical_eq (I J : Interval n) :
    canonical k I J = fun t => if (left I ≤ t ∧ t ≤ right I) ∧ (left J ≤ t ∧ t ≤ right J)
      then (1 : k) else 0 := rfl

lemma isMapN_self (a b : ℕ) (hab : a ≤ b) (f : ℕ → k) :
    IsMapN k a b a b f ↔ ∃ c : k, f = fun t => c * (if (a ≤ t ∧ t ≤ b) ∧ (a ≤ t ∧ t ≤ b)
      then (1 : k) else 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨f a, funext fun t => ?_⟩
    by_cases ht : a ≤ t ∧ t ≤ b
    · have := h2 a t ht.1
      have e : (a ≤ a ∧ a ≤ b) ∧ (a ≤ t ∧ t ≤ b) := ⟨⟨le_refl _, hab⟩, ht⟩
      simp only [e, and_self, if_true, one_mul, mul_one] at this
      simp [ht, this]
    · simp [ht, h1 t (by tauto)]
  · rintro ⟨c, rfl⟩
    refine ⟨fun t ht => ?_, fun s t hst => ?_⟩
    · simp; tauto
    · by_cases hs : a ≤ s ∧ s ≤ b <;> by_cases ht : a ≤ t ∧ t ≤ b <;> simp [hs, ht]

lemma hom_iff_nat (aI bI aJ bJ : ℕ) (hI : aI ≤ bI) (hJ : aJ ≤ bJ) :
    (∃ g : ℕ → k, g ≠ 0 ∧ ∀ f, IsMapN k aI bI aJ bJ f ↔ ∃ c : k, f = fun t => c * g t) ↔
      (aJ ≤ aI ∧ aI ≤ bJ ∧ bJ ≤ bI) := by
  constructor
  · rintro ⟨g, hg, hiff⟩
    have hgm : IsMapN k aI bI aJ bJ g := (hiff g).2 ⟨1, by simp⟩
    obtain ⟨t0, ht0⟩ : ∃ t0, g t0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (funext h)
    obtain ⟨h1, h2⟩ := hgm
    have hin : (aI ≤ t0 ∧ t0 ≤ bI) ∧ (aJ ≤ t0 ∧ t0 ≤ bJ) := by
      by_contra h
      exact ht0 (h1 t0 h)
    refine ⟨?_, by omega, ?_⟩
    · by_contra hlt
      have := h2 aI t0 (by omega)
      have e1 : ¬ ((aJ ≤ aI ∧ aI ≤ bJ) ∧ (aJ ≤ t0 ∧ t0 ≤ bJ)) := by omega
      have e2 : (aI ≤ aI ∧ aI ≤ bI) ∧ (aI ≤ t0 ∧ t0 ≤ bI) := by omega
      rw [if_neg e1, if_pos e2, zero_mul, mul_one] at this
      exact ht0 this.symm
    · by_contra hlt
      have := h2 t0 bJ (by omega)
      have e1 : (aJ ≤ t0 ∧ t0 ≤ bJ) ∧ (aJ ≤ bJ ∧ bJ ≤ bJ) := by omega
      have e2 : ¬ ((aI ≤ t0 ∧ t0 ≤ bI) ∧ (aI ≤ bJ ∧ bJ ≤ bI)) := by omega
      rw [if_pos e1, if_neg e2, mul_zero, one_mul] at this
      exact ht0 this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t => if (aI ≤ t ∧ t ≤ bI) ∧ (aJ ≤ t ∧ t ≤ bJ) then (1 : k) else 0, ?_, fun f => ?_⟩
    · intro h
      have := congrFun h aI
      have e : (aI ≤ aI ∧ aI ≤ bI) ∧ (aJ ≤ aI ∧ aI ≤ bJ) := by omega
      simp [e] at this
    · constructor
      · rintro ⟨hf1, hf2⟩
        refine ⟨f aI, funext fun t => ?_⟩
        by_cases ht : (aI ≤ t ∧ t ≤ bI) ∧ (aJ ≤ t ∧ t ≤ bJ)
        · have := hf2 aI t (by omega)
          have e : (aI ≤ aI ∧ aI ≤ bI) ∧ (aJ ≤ aI ∧ aI ≤ bJ) := by omega
          have e1 : (aJ ≤ aI ∧ aI ≤ bJ) ∧ (aJ ≤ t ∧ t ≤ bJ) := by omega
          have e2 : (aI ≤ aI ∧ aI ≤ bI) ∧ (aI ≤ t ∧ t ≤ bI) := by omega
          rw [if_pos e1, if_pos e2, one_mul, mul_one] at this
          simp [ht, this]
        · simp [ht, hf1 t ht]
      · rintro ⟨c, rfl⟩
        refine ⟨fun t ht => by simp [ht], fun s t hst => ?_⟩
        beta_reduce
        by_cases p1 : (aJ ≤ s ∧ s ≤ bJ) ∧ (aJ ≤ t ∧ t ≤ bJ) <;>
        by_cases p2 : (aI ≤ s ∧ s ≤ bI) ∧ (aJ ≤ s ∧ s ≤ bJ) <;>
        by_cases p3 : (aI ≤ t ∧ t ≤ bI) ∧ (aJ ≤ t ∧ t ≤ bJ) <;>
        by_cases p4 : (aI ≤ s ∧ s ≤ bI) ∧ (aI ≤ t ∧ t ≤ bI) <;>
        (first | rw [if_pos p1] | rw [if_neg p1]) <;>
        (first | rw [if_pos p2] | rw [if_neg p2]) <;>
        (first | rw [if_pos p3] | rw [if_neg p3]) <;>
        (first | rw [if_pos p4] | rw [if_neg p4]) <;>
        first | (exfalso; omega) | ring

lemma isMapN_zero (a b c d : ℕ) : IsMapN k a b c d 0 := by
  refine ⟨fun _ _ => rfl, fun s t _ => by simp⟩

lemma zero_iff_nat (aI bI aJ bJ : ℕ) (h1 : aJ ≤ aI) (h2 : aI ≤ bJ) (h3 : bJ ≤ bI)
    (hne : ¬ (aI = aJ ∧ bI = bJ)) (f : ℕ → k) :
    IsMapN k aJ bJ aI bI f ↔ f = 0 := by
  constructor
  · rintro ⟨hf1, hf2⟩
    funext t
    by_cases ht : (aJ ≤ t ∧ t ≤ bJ) ∧ (aI ≤ t ∧ t ≤ bI)
    · by_cases hlt : aJ < aI
      · have := hf2 aJ t (by omega)
        have e1 : ¬ ((aI ≤ aJ ∧ aJ ≤ bI) ∧ (aI ≤ t ∧ t ≤ bI)) := by omega
        have e2 : (aJ ≤ aJ ∧ aJ ≤ bJ) ∧ (aJ ≤ t ∧ t ≤ bJ) := by omega
        rw [if_neg e1, if_pos e2, zero_mul, mul_one] at this
        simpa using this.symm
      · have hlt' : bJ < bI := by omega
        have := hf2 t bI (by omega)
        have e1 : (aI ≤ t ∧ t ≤ bI) ∧ (aI ≤ bI ∧ bI ≤ bI) := by omega
        have e2 : ¬ ((aJ ≤ t ∧ t ≤ bJ) ∧ (aJ ≤ bI ∧ bI ≤ bJ)) := by omega
        rw [if_pos e1, if_neg e2, mul_zero, one_mul] at this
        simpa using this
    · simpa using hf1 t ht
  · rintro rfl
    exact isMapN_zero _ _ _ _

lemma oae_iff (I J : Interval n) (hne : I ≠ J) :
    OneArrowEnd k I J ↔ (left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) := by
  have hI := left_le_right I
  have hJ := left_le_right J
  have hne' : ¬ (left I = left J ∧ right I = right J) := fun h => hne (interval_ext h.2 h.1)
  constructor
  · rintro ⟨_, _, h3, _⟩
    exact (hom_iff_nat _ _ _ _ hI hJ).1 h3
  · intro h
    refine ⟨fun f => isMapN_self _ _ hI f, fun f => isMapN_self _ _ hJ f,
      (hom_iff_nat _ _ _ _ hI hJ).2 h, fun f => ?_⟩
    constructor
    · intro hf
      exact (zero_iff_nat _ _ _ _ h.1 h.2.1 h.2.2 hne' f).1 hf
    · rintro rfl
      exact isMapN_zero _ _ _ _

lemma card_J (m : ℕ) (I : Interval (m+1)) :
    ((Finset.univ : Finset (Interval (m+1))).filter
      (fun J => I ≠ J ∧ (left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I))).card
      = (left I + 1) * (right I + 1 - left I) - 1 := by
  have hI := left_le_right I
  have hIm : right I < m + 1 := I.1.isLt
  have hD : ((Finset.range (left I + 1) ×ˢ Finset.Icc (left I) (right I)).erase
      (left I, right I)).card = (left I + 1) * (right I + 1 - left I) - 1 := by
    rw [Finset.card_erase_of_mem (by simp [hI]), Finset.card_product, Finset.card_range,
      Nat.card_Icc]
  rw [← hD]
  refine Finset.card_bij (fun J _ => (left J, right J)) ?_ ?_ ?_
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    obtain ⟨hne, h1, h2, h3⟩ := hJ
    simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, ne_eq,
      Prod.mk.injEq]
    refine ⟨?_, by omega, by omega, by omega⟩
    rintro ⟨e1, e2⟩
    exact hne (interval_ext e2.symm e1.symm)
  · intro J _ J' _ h
    simp only [Prod.mk.injEq] at h
    exact interval_ext h.2 h.1
  · intro q hq
    simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, ne_eq,
      Prod.ext_iff] at hq
    obtain ⟨hne, hq1, hq2, hq3⟩ := hq
    have hy : q.2 < m + 1 := by omega
    have hx : q.1 < q.2 + 1 := by omega
    refine ⟨⟨⟨q.2, hy⟩, ⟨q.1, hx⟩⟩, ?_, rfl⟩
    have hl : left (⟨⟨q.2, hy⟩, ⟨q.1, hx⟩⟩ : Interval (m+1)) = q.1 := rfl
    have hr : right (⟨⟨q.2, hy⟩, ⟨q.1, hx⟩⟩ : Interval (m+1)) = q.2 := rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => hne ?_, by omega, by omega, by omega⟩
    have e1 := congrArg (fun J : Interval (m+1) => left J) h
    have e2 := congrArg (fun J : Interval (m+1) => right J) h
    simp only [hl, hr] at e1 e2
    exact ⟨e1.symm, e2.symm⟩

lemma sum_interval (m : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ I : Interval (m+1), f (left I) (right I) =
      ∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), f a b := by
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range (b+1), f a b) (m+1)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun a => f a b) (b.val+1)]

lemma tri_sum (n : ℕ) : 2 * ∑ a ∈ Finset.range (n+1), (a + 1) = (n+1) * (n+2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma u_formula (n : ℕ) :
    6 * ∑ a ∈ Finset.range (n+1), (a + 1) * (n + 1 - a) = (n+1) * (n+2) * (n+3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∑ a ∈ Finset.range (n+1+1), (a + 1) * (n + 1 + 1 - a)
        = ∑ a ∈ Finset.range (n+1), (a + 1) * (n + 1 - a) +
          ∑ a ∈ Finset.range (n+1), (a + 1) + (n + 2) := by
      rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
      have : ∀ a ∈ Finset.range (n+1), (a + 1) * (n + 1 + 1 - a)
          = (a + 1) * (n + 1 - a) + (a + 1) := by
        intro a ha
        have := Finset.mem_range.1 ha
        have e : n + 1 + 1 - a = (n + 1 - a) + 1 := by omega
        rw [e]; ring
      rw [Finset.sum_congr rfl this]
      have e2 : n + 1 + 1 - (n + 1) = 1 := by omega
      rw [e2]; ring
    rw [e]
    have h2 := tri_sum n
    nlinarith [ih, h2]

lemma U_formula (m : ℕ) :
    24 * ∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), (a + 1) * (b + 1 - a)
      = (m+1) * (m+2) * (m+3) * (m+4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have := u_formula (m+1)
    nlinarith [this]

lemma count_formula (m : ℕ) :
    24 * ∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), ((a + 1) * (b + 1 - a) - 1)
      = m * (m+1) * (m+2) * (m+7) := by
  have h1 : ∀ b ∈ Finset.range (m+1), ∀ a ∈ Finset.range (b+1),
      (a + 1) * (b + 1 - a) = ((a + 1) * (b + 1 - a) - 1) + 1 := by
    intro b _ a ha
    have := Finset.mem_range.1 ha
    have : 0 < (a + 1) * (b + 1 - a) := Nat.mul_pos (by omega) (by omega)
    omega
  have h2 : ∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), (a + 1) * (b + 1 - a)
      = ∑ b ∈ Finset.range (m+1), ∑ a ∈ Finset.range (b+1), ((a + 1) * (b + 1 - a) - 1)
        + ∑ b ∈ Finset.range (m+1), (b + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_congr rfl (h1 b hb), Finset.sum_add_distrib]
    simp
  have h3 := tri_sum m
  have h4 := U_formula m
  rw [h2] at h4
  nlinarith [h3, h4]

end OMA.S_mo_312857_proof

open OMA.S_mo_312857_proof in
theorem OMA.solution : type_of% @OMA.S_mo_312857.main := by
  intro k _ m
  have e : Nat.card {p : Interval (m+1) × Interval (m+1) // p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2}
      = Nat.card {p : Interval (m+1) × Interval (m+1) //
          p.1 ≠ p.2 ∧ (left p.2 ≤ left p.1 ∧ left p.1 ≤ right p.2 ∧ right p.2 ≤ right p.1)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p =>
      and_congr_right fun hne => oae_iff p.1 p.2 hne)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  have e2 : ∀ I : Interval (m+1), ∑ J : Interval (m+1),
      (if (I ≠ J ∧ (left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I)) then 1 else 0)
      = (left I + 1) * (right I + 1 - left I) - 1 := by
    intro I
    rw [← card_J m I, Finset.card_filter]
  simp only [e2]
  have h := sum_interval m (fun a b => (a + 1) * (b + 1 - a) - 1)
  beta_reduce at h
  rw [h]
  exact count_formula m
