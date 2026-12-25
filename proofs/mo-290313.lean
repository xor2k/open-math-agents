import OMAStatements.S_mo_290313
import Mathlib

open OMA.S_mo_290313

open Finset

variable {n : ℕ} {M : Type*} [AddCommGroup M]

def cone (c : Finset (Fin (n + 1)) → M) (I : Finset (Fin (n + 1))) : M :=
  if (0 : Fin (n + 1)) ∈ I then 0 else c (insert 0 I)

theorem homotopy (c : Finset (Fin (n + 1)) → M) (I : Finset (Fin (n + 1))) :
    delta (cone c) I + cone (delta c) I = c I := by
  by_cases h : (0 : Fin (n + 1)) ∈ I
  · have h2 : cone (delta c) I = 0 := by simp [cone, h]
    rw [h2, add_zero]
    unfold delta
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · have hf : I.filter (· < 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _
        exact Fin.not_lt_zero x
      simp [hf, cone, Finset.insert_erase h]
    · intro j _ hj
      have : (0 : Fin (n + 1)) ∈ I.erase j := Finset.mem_erase.2 ⟨Ne.symm hj, h⟩
      simp [cone, this]
    · intro h'
      exact absurd h h'
  · have h2 : cone (delta c) I = delta c (insert 0 I) := by simp [cone, h]
    rw [h2]
    unfold delta
    rw [Finset.sum_insert h]
    have hf : (insert 0 I).filter (· < (0 : Fin (n + 1))) = ∅ := by
      apply Finset.filter_false_of_mem
      intro x _
      exact Fin.not_lt_zero x
    rw [hf, Finset.erase_insert h]
    simp only [card_empty, pow_zero, one_smul]
    rw [add_left_comm, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero, add_zero]
    intro j hj
    have hj0 : j ≠ 0 := fun e => h (e ▸ hj)
    have h0j : (0 : Fin (n + 1)) < j := Fin.pos_iff_ne_zero.2 hj0
    have h0e : (0 : Fin (n + 1)) ∉ I.erase j := fun x => h (Finset.mem_of_mem_erase x)
    have hc : ((insert 0 I).filter (· < j)).card = (I.filter (· < j)).card + 1 := by
      rw [Finset.filter_insert, if_pos h0j, Finset.card_insert_of_notMem]
      exact fun x => h (Finset.mem_filter.1 x).1
    have he : (insert 0 I).erase j = insert 0 (I.erase j) := by
      rw [Finset.erase_insert_of_ne (Ne.symm hj0)]
    have h1 : cone c (I.erase j) = c (insert 0 (I.erase j)) := by simp [cone, h0e]
    rw [h1, hc, he, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

theorem dd (c : Finset (Fin (n + 1)) → M) (J : Finset (Fin (n + 1))) : delta (delta c) J = 0 := by
  unfold delta
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    obtain ⟨hj, hkj, hk⟩ := hx
    have key : ∀ a b : Fin (n + 1), a ∈ J → a < b →
        ((J.erase a).filter (· < b)).card + 1 = (J.filter (· < b)).card := by
      intro a b ha hab
      rw [Finset.filter_erase, Finset.card_erase_add_one]
      exact Finset.mem_filter.2 ⟨ha, hab⟩
    have key2 : ∀ a b : Fin (n + 1), a < b →
        (J.erase b).filter (· < a) = J.filter (· < a) := by
      intro a b hab
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      intro h
      exact absurd (Finset.mem_filter.1 h).2 (not_lt.2 hab.le)
    have he : (J.erase j).erase k = (J.erase k).erase j := Finset.erase_right_comm
    simp only
    rw [he, ← add_smul]
    have : (-1 : ℤ) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < k)).card +
        (-1) ^ (J.filter (· < k)).card * (-1) ^ ((J.erase k).filter (· < j)).card = 0 := by
      rcases lt_or_gt_of_ne hkj with h | h
      · rw [key2 k j h, ← key k j hk h, pow_succ]
        ring
      · rw [key2 j k h, ← key j k hj h, pow_succ]
        ring
    rw [this, zero_smul]
  · rintro ⟨j, k⟩ hx _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst h)
  · rintro ⟨j, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
  · rintro ⟨j, k⟩ _
    rfl

theorem delta_congr (c c' : Finset (Fin (n + 1)) → M) (J : Finset (Fin (n + 1)))
    (h : ∀ j ∈ J, c (J.erase j) = c' (J.erase j)) : delta c J = delta c' J :=
  Finset.sum_congr rfl fun j hj => by rw [h j hj]

theorem OMA.solution : type_of% @OMA.S_mo_290313.main := by
  intro n M _
  refine ⟨fun c J => dd c J, ?_, ?_, ?_⟩
  · intro p hp c hc
    refine ⟨cone c, fun I hI => ?_⟩
    have h := homotopy c I
    have h2 : cone (delta c) I = 0 := by
      unfold cone
      split_ifs with h0
      · rfl
      · exact hc _ (by rw [Finset.card_insert_of_notMem h0, hI])
    rw [h2, add_zero] at h
    exact h.symm
  · intro c
    constructor
    · rintro ⟨b, hb⟩
      rw [delta_congr c (delta b) Finset.univ, dd]
      intro j _
      apply hb
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rfl
    · intro hc
      refine ⟨cone c, fun I hI => ?_⟩
      have h := homotopy c I
      have h2 : cone (delta c) I = 0 := by
        unfold cone
        split_ifs with h0
        · rfl
        · have : insert 0 I = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_insert_of_notMem h0, hI, Fintype.card_fin]
          rw [this, hc]
      rw [h2, add_zero] at h
      exact h.symm
  · intro m
    refine ⟨fun I => if I = Finset.univ.erase 0 then m else 0, ?_⟩
    unfold delta
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · have hf : (Finset.univ : Finset (Fin (n + 1))).filter (· < 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _
        exact Fin.not_lt_zero x
      simp [hf]
    · intro j _ hj
      dsimp only
      rw [if_neg, smul_zero]
      intro e
      have : (0 : Fin (n + 1)) ∈ Finset.univ.erase j :=
        Finset.mem_erase.2 ⟨Ne.symm hj, Finset.mem_univ _⟩
      rw [e] at this
      exact (Finset.mem_erase.1 this).1 rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
