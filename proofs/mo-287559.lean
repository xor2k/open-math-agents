import OMAStatements.S_mo_287559
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finite.Perm
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring

namespace Fowler
open Finset Subgroup MulAction
variable {G : Type} [Group G] [Finite G]

lemma bound (t : G) (ht : t * t = 1)
    (h : 2 * Nat.card (centralizer ({t} : Set G)) ≤ Nat.card G) :
    ∃ x : G, x ≠ 1 ∧ (centralizer ({x} : Set G)).index <
      2 * Nat.card (centralizer ({t} : Set G)) ^ 2 := by
  classical
  let _ := Fintype.ofFinite G
  let n := Nat.card (centralizer ({t} : Set G))
  let S := (orbit (ConjAct G) t).toFinset
  have hn : 0 < n := Nat.card_pos
  have hc : S.card * n = Nat.card G := by
    have hs : S.card = Nat.card (orbit (ConjAct G) t) := by
      simp [S, Nat.card_eq_fintype_card]
    rw [hs, Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) t)]
    have he : n = Nat.card (stabilizer (ConjAct G) t) := by
      unfold n
      rw [centralizer_eq_comap_stabilizer]
      rfl
    rw [he]
    exact (stabilizer (ConjAct G) t).index_mul_card
  have hk : 2 ≤ S.card := Nat.le_of_mul_le_mul_right (hc.symm ▸ h : 2 * n ≤ S.card * n) hn
  have hi (a : G) (ha : a ∈ S) : a * a = 1 := by
    obtain ⟨g, rfl⟩ := Set.mem_toFinset.mp ha
    rw [← smul_mul', ht, smul_one]
  let T := (univ : Finset G).erase 1
  let f : G × G → G := fun p => p.1 * p.2
  have hf (p : G × G) (hp : p ∈ S.offDiag) : f p ∈ T := by
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    exact mem_erase.mpr ⟨fun e => hab (mul_left_cancel ((hi _ ha).trans e.symm)), mem_univ _⟩
  have hcount : T.card • Nat.card G < ∑ _p ∈ S.offDiag, 2 * n ^ 2 := by
    rw [sum_const, smul_eq_mul, smul_eq_mul, offDiag_card]
    have ht' : T.card < Nat.card G := by
      rw [Nat.card_eq_fintype_card, ← card_univ]
      exact card_erase_lt_of_mem (mem_univ _)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht' Nat.card_pos)
    rw [← hc, ← Nat.mul_sub_one]
    calc
      _ = S.card * S.card * n ^ 2 := by ring
      _ ≤ S.card * ((S.card - 1) * 2) * n ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  obtain ⟨x, hx, hx'⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum hf hcount
  rw [sum_const, smul_eq_mul] at hx'
  let F := S.offDiag.filter fun p => f p = x
  have hpos : 0 < F.card := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hx')
  obtain ⟨q, hq⟩ := card_pos.mp hpos
  have hinv (p : G × G) (hp : p ∈ F) : p.1 * x = x⁻¹ * p.1 := by
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hs
    rw [← he]
    dsimp [f]
    rw [← mul_assoc, hi _ ha, one_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel, mul_one, inv_eq_of_mul_eq_one_right (hi _ hb)]
  let C := centralizer ({x} : Set G)
  have hle : F.card ≤ Nat.card C := by
    rw [show F.card = Nat.card ↥F by simp [Nat.card_eq_fintype_card]]
    refine Nat.card_le_card_of_injective
      (fun p => (⟨q.1⁻¹ * p.val.1, ?_⟩ : C)) ?_
    · apply mem_centralizer_singleton_iff.mpr
      rw [mul_assoc, hinv _ p.property, ← mul_assoc,
        show q.1⁻¹ * x⁻¹ = x * q.1⁻¹ from by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hinv q hq, mul_assoc,
            mul_inv_cancel, mul_one], mul_assoc]
    · intro p r e
      have e₁ : p.val.1 = r.val.1 := mul_left_cancel (congrArg Subtype.val e)
      apply Subtype.ext
      refine Prod.ext e₁ ?_
      have e₂ := (mem_filter.mp p.property).2.trans (mem_filter.mp r.property).2.symm
      dsimp [f] at e₂
      rw [e₁] at e₂
      exact mul_left_cancel e₂
  refine ⟨x, (mem_erase.mp hx).1, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left
  calc
    Nat.card C * C.index = Nat.card G := C.card_mul_index
    _ < F.card * (2 * n ^ 2) := hx'
    _ ≤ _ := Nat.mul_le_mul_right _ hle

lemma simple [IsSimpleGroup G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card G ≤ H.index.factorial := by
  have hb : H.normalCore = ⊥ := by
    rcases (inferInstance : H.normalCore.Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact (hH (top_unique (h ▸ H.normalCore_le))).elim
  rw [Subgroup.normalCore_eq_ker] at hb
  have hi := ((MonoidHom.ker_eq_bot_iff _).mp hb)
  have he := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_perm] at he
  exact he

end Fowler

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_287559.main := by
  constructor
  · intro G _ _ t ht _ n h
    exact Fowler.bound t ht h
  · intro G _ _ _ t ht _ n
    by_cases h : 2 * n ≤ Nat.card G
    · obtain ⟨x, hx, hi⟩ := Fowler.bound t ht h
      have hp : centralizer ({x} : Set G) ≠ ⊤ := by
        intro he
        have hx' : x ∈ center G :=
          (centralizer_eq_top_iff_subset.mp he) (Set.mem_singleton x)
        rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with hb | hb
        · rw [hb] at hx'
          exact hx hx'
        · have he' : centralizer ({t} : Set G) = ⊤ :=
            centralizer_eq_top_iff_subset.mpr (by rw [hb]; exact Set.subset_univ _)
          have hn : n = Nat.card G := by
            unfold n
            rw [he', Subgroup.card_top]
          have hg : 0 < Nat.card G := Nat.card_pos
          omega
      exact (Fowler.simple _ hp).trans (Nat.factorial_le hi.le)
    · apply le_trans _ (Nat.self_le_factorial _)
      exact (lt_of_not_ge h).le.trans (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) n))
