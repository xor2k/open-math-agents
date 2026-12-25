import OMAStatements.S_mo_129201
import Mathlib

open OMA.S_mo_129201

private lemma arfCount_rec (g : ℕ) :
    arfCount (g + 1) 0 = 3 * arfCount g 0 + arfCount g 1 ∧
    arfCount (g + 1) 1 = arfCount g 0 + 3 * arfCount g 1 := by
  have hstep : ∀ p : ZMod 2,
      arfCount (g + 1) p =
        ∑ ab : ZMod 2 × ZMod 2, arfCount g (p - ab.1 * ab.2) := by
    intro p
    let e : ((Fin (g + 1) → ZMod 2) × (Fin (g + 1) → ZMod 2)) ≃
        ((ZMod 2 × ZMod 2) × ((Fin g → ZMod 2) × (Fin g → ZMod 2))) :=
      { toFun := fun v => ((v.1 (Fin.last g), v.2 (Fin.last g)), (Fin.init v.1, Fin.init v.2))
        invFun := fun q => (Fin.snoc q.2.1 q.1.1, Fin.snoc q.2.2 q.1.2)
        left_inv := fun ⟨x, y⟩ => Prod.ext
          (by funext i; refine Fin.lastCases (by simp) (fun j => by simp [Fin.init]) i)
          (by funext i; refine Fin.lastCases (by simp) (fun j => by simp [Fin.init]) i)
        right_inv := fun ⟨⟨a, b⟩, ⟨x, y⟩⟩ => Prod.ext
          (Prod.ext (by simp) (by simp))
          (Prod.ext (by funext j; simp [Fin.init]) (by funext j; simp [Fin.init])) }
    have harf : ∀ v : (Fin (g + 1) → ZMod 2) × (Fin (g + 1) → ZMod 2),
        arfQ (g + 1) v = arfQ g (e v).2 + (e v).1.1 * (e v).1.2 := fun ⟨x, y⟩ => by
      unfold arfQ
      rw [Fin.sum_univ_castSucc]
      rfl
    unfold arfCount
    have hbij : (Finset.univ.filter fun v : (Fin (g + 1) → ZMod 2) × (Fin (g + 1) → ZMod 2) =>
        arfQ (g + 1) v = p).card =
        ((Finset.univ : Finset (ZMod 2 × ZMod 2)).sigma fun ab =>
          Finset.univ.filter fun w : (Fin g → ZMod 2) × (Fin g → ZMod 2) =>
            arfQ g w = p - ab.1 * ab.2).card := by
      refine Finset.card_bij (fun v _ => ⟨(e v).1, (e v).2⟩) ?_ ?_ ?_
      · intro v hv
        have hp : arfQ (g + 1) v = p := (Finset.mem_filter.mp hv).2
        rw [harf v] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_sub_of_add_eq hp⟩⟩
      · intro v1 _ v2 _ h
        have h1 : (e v1).1 = (e v2).1 := congrArg Sigma.fst h
        have h2 : (e v1).2 = (e v2).2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        exact e.injective (Prod.ext h1 h2)
      · intro q hq
        have hw : arfQ g q.2 = p - q.1.1 * q.1.2 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
        refine ⟨e.symm (q.1, q.2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [harf, e.apply_symm_apply, hw, sub_add_cancel]
        · rw [e.apply_symm_apply]
    rw [hbij, Finset.card_sigma]
  have hsum : ∀ p : ZMod 2,
      (∑ ab : ZMod 2 × ZMod 2, arfCount g (p - ab.1 * ab.2)) =
        3 * arfCount g p + arfCount g (p - 1) := fun p => by
    have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
      decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, not_or, not_false_eq_true, mul_zero, sub_zero, mul_one,
      show ¬ ((0 : ZMod 2) = 1) by decide, show ¬ ((1 : ZMod 2) = 0) by decide,
      false_and, and_false, and_self]
    ring
  refine ⟨?_, ?_⟩
  · rw [hstep 0, hsum 0, show (0 : ZMod 2) - 1 = 1 by decide]
  · rw [hstep 1, hsum 1, show (1 : ZMod 2) - 1 = 0 by decide]; ring

private lemma arfCount_formula : ∀ k : ℕ,
    arfCount (k + 1) 0 = 2 ^ k * (2 ^ (k + 1) + 1) ∧
    arfCount (k + 1) 1 = 2 ^ k * (2 ^ (k + 1) - 1) := by
  intro k
  induction k with
  | zero =>
    have h0 : arfCount 0 0 = 1 := by
      unfold arfCount arfQ
      decide
    have h1 : arfCount 0 1 = 0 := by
      unfold arfCount arfQ
      decide
    have ⟨r0, r1⟩ := arfCount_rec 0
    rw [h0, h1] at r0 r1
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    have ⟨r0, r1⟩ := arfCount_rec (k + 1)
    rw [ih.1, ih.2] at r0 r1
    have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hge2 : 1 ≤ 2 ^ (k + 1 + 1) := Nat.one_le_pow _ _ (by omega)
    constructor
    · zify [hge, hge2] at r0 ⊢
      nlinarith [show (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k by ring,
        show (2 : ℤ) ^ (k + 1 + 1) = 4 * (2 : ℤ) ^ k by ring]
    · zify [hge, hge2] at r1 ⊢
      nlinarith [show (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k by ring,
        show (2 : ℤ) ^ (k + 1 + 1) = 4 * (2 : ℤ) ^ k by ring]

theorem OMA.solution : type_of% @OMA.S_mo_129201.main := by
  have hmain : ∀ g : ℕ, 1 ≤ g →
      arfCount g 0 = 2 ^ (g - 1) * (2 ^ g + 1) ∧
      arfCount g 1 = 2 ^ (g - 1) * (2 ^ g - 1) ∧
      arfCount g 0 + arfCount g 1 = 2 ^ (2 * g) ∧
      (arfCount g 0 : ℤ) - (arfCount g 1 : ℤ) = (2 : ℤ) ^ g := by
    intro g hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    obtain ⟨he, ho⟩ := arfCount_formula k
    have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    refine ⟨he, ho, ?_, ?_⟩
    · rw [he, ho, ← mul_add, show (2 ^ (k + 1) + 1) + (2 ^ (k + 1) - 1) = 2 * 2 ^ (k + 1) by omega]
      rw [show 2 * (k + 1) = k + 1 + (k + 1) by omega, pow_add]
      ring
    · rw [he, ho]
      push_cast [Nat.cast_sub hge]
      rw [pow_succ]
      ring
  refine ⟨hmain, ?_, ?_⟩
  · have h1 := hmain 1 (by omega)
    have h2 := hmain 2 (by omega)
    have h3 := hmain 3 (by omega)
    have h4 := hmain 4 (by omega)
    exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h3.1, h3.2.1, h4.1, h4.2.1⟩
  · intro g v w
    unfold arfQ
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (v.1 i + w.1 i) * (v.2 i + w.2 i) - v.1 i * v.2 i - w.1 i * w.2 i =
      v.1 i * w.2 i + v.2 i * w.1 i
    ring
