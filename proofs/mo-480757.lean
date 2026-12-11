import OMAStatements.S_mo_480757
import Mathlib.Tactic
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators
open Finset
open OMA.S_mo_480757

namespace OMA.Proof480757

variable {R : Type*} [CommRing R] {n : ℕ}

private def atom (S : Finset (Fin n)) (c : R) (T : Finset (Fin n)) : R :=
  if T = S then c else 0

private def scale (c : R) (f : Finset (Fin n) → R) : Finset (Fin n) → R :=
  fun S => c * f S

private def D (j : Fin n) (f : Finset (Fin n) → R) (S : Finset (Fin n)) : R :=
  if j ∈ S then 0 else (-1 : R) ^ posIn j S * f (insert j S)

private theorem sum_atom (f : Finset (Fin n) → R) :
    (∑ S : Finset (Fin n), atom S (f S)) = f := by
  ext T
  simp [atom, Finset.sum_apply]

private theorem wedge_atom (S T : Finset (Fin n)) (c d : R) :
    wedge (atom S c) (atom T d) =
      if Disjoint S T then atom (S ∪ T) ((-1 : R) ^ invCount S T * c * d) else 0 := by
  classical
  ext U
  unfold wedge
  by_cases hs : S ⊆ U
  · rw [Finset.sum_eq_single_of_mem S (Finset.mem_powerset.mpr hs)]
    · by_cases ht : U \ S = T
      · have hd : Disjoint S T := ht ▸ Finset.disjoint_sdiff
        have he : U = S ∪ T := by rw [← ht, Finset.union_sdiff_of_subset hs]
        simp only [atom, if_pos ht, if_pos hd, if_pos he, if_true]
        rw [ht]
      · have hn : ¬ (Disjoint S T ∧ U = S ∪ T) := by
          rintro ⟨hd, rfl⟩
          exact ht (Finset.union_sdiff_cancel_left hd)
        by_cases hd : Disjoint S T
        · have he : U ≠ S ∪ T := fun e => hn ⟨hd, e⟩
          simp [atom, ht, hd, he]
        · simp [atom, ht, hd]
    · intro V _ hVS
      simp [atom, hVS]
  · have hz : (∑ V ∈ U.powerset, (-1 : R) ^ invCount V (U \ V) *
          atom S c V * atom T d (U \ V)) = 0 := by
      apply Finset.sum_eq_zero
      intro V hV
      have hVS : V ≠ S := fun e => hs (e ▸ Finset.mem_powerset.mp hV)
      simp [atom, hVS]
    rw [hz]
    have hn : U ≠ S ∪ T := fun e => hs (e.symm ▸ Finset.subset_union_left)
    split_ifs <;> simp [atom, hn]

private theorem D_atom (j : Fin n) (S : Finset (Fin n)) (c : R) :
    D j (atom S c) =
      if j ∈ S then atom (S.erase j) ((-1 : R) ^ posIn j (S.erase j) * c) else 0 := by
  ext U
  by_cases hj : j ∈ U
  · have hne : U ≠ S.erase j := by
      intro h
      rw [h] at hj
      simp at hj
    by_cases hs : j ∈ S <;> simp [D, atom, hj, hs, hne]
  · by_cases hs : j ∈ S
    · have h : insert j U = S ↔ U = S.erase j := by
        constructor
        · intro e
          rw [← e, Finset.erase_insert hj]
        · intro e
          rw [e, Finset.insert_erase hs]
      by_cases he : U = S.erase j
      · simp [D, atom, hs, he]
      · simp [D, atom, hj, hs, he, mt h.mp he]
    · have he : insert j U ≠ S := fun e => hs (e ▸ Finset.mem_insert_self _ _)
      simp [D, atom, hj, hs, he]

private theorem wedge_add_left (f g h : Finset (Fin n) → R) :
    wedge (f + g) h = wedge f h + wedge g h := by
  ext U
  simp only [wedge, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem wedge_add_right (f g h : Finset (Fin n) → R) :
    wedge f (g + h) = wedge f g + wedge f h := by
  ext U
  simp only [wedge, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem D_add (j : Fin n) (f g : Finset (Fin n) → R) :
    D j (f + g) = D j f + D j g := by
  ext U
  by_cases hj : j ∈ U <;> simp [D, hj, mul_add]

private theorem D_scale (j : Fin n) (c : R) (f : Finset (Fin n) → R) :
    D j (scale c f) = scale c (D j f) := by
  ext U
  by_cases hj : j ∈ U <;> simp [D, scale, hj, mul_left_comm]

private theorem contract_sum (X : Fin n → R) (f : Finset (Fin n) → R) :
    contract X f = ∑ j : Fin n, scale (X j) (D j f) := by
  ext U
  simp only [contract, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ U <;> simp [D, scale, hj, mul_assoc]

private theorem contract_coord (j : Fin n) (f : Finset (Fin n) → R) :
    contract (fun i => if i = j then 1 else 0) f = D j f := by
  ext U
  rw [contract_sum]
  simp [Finset.sum_apply, scale, ite_mul]

private theorem wedge_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n) → R) (g : Finset (Fin n) → R) :
    wedge (∑ i ∈ s, f i) g = ∑ i ∈ s, wedge (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => ext U; simp [wedge]
  | insert i s hi ih => simp [Finset.sum_insert hi, wedge_add_left, ih]

private theorem wedge_sum_right {ι : Type*} (s : Finset ι)
    (f : Finset (Fin n) → R) (g : ι → Finset (Fin n) → R) :
    wedge f (∑ i ∈ s, g i) = ∑ i ∈ s, wedge f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext U; simp [wedge]
  | insert i s hi ih => simp [Finset.sum_insert hi, wedge_add_right, ih]

private theorem D_sum {ι : Type*} (j : Fin n) (s : Finset ι)
    (f : ι → Finset (Fin n) → R) :
    D j (∑ i ∈ s, f i) = ∑ i ∈ s, D j (f i) := by
  ext U
  by_cases hj : j ∈ U <;> simp [D, hj, Finset.sum_apply, Finset.mul_sum]

private theorem scale_wedge_left (c : R) (f g : Finset (Fin n) → R) :
    scale c (wedge f g) = wedge (scale c f) g := by
  ext U
  simp only [scale, wedge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

private theorem scale_wedge_right (c : R) (f g : Finset (Fin n) → R) :
    scale c (wedge f g) = wedge f (scale c g) := by
  ext U
  simp only [scale, wedge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

private theorem scale_sum {ι : Type*} (c : R) (s : Finset ι)
    (f : ι → Finset (Fin n) → R) :
    scale c (∑ i ∈ s, f i) = ∑ i ∈ s, scale c (f i) := by
  ext U
  simp only [scale, Finset.sum_apply, Finset.mul_sum]

private theorem scale_add (c : R) (f g : Finset (Fin n) → R) :
    scale c (f + g) = scale c f + scale c g := by
  ext U
  simp [scale, mul_add]

private theorem scale_comp (c d : R) (f : Finset (Fin n) → R) :
    scale c (scale d f) = scale (c * d) f := by
  ext U
  simp [scale, mul_assoc]

private theorem card_filter_union {p : Fin n → Prop} [DecidablePred p]
    {S T : Finset (Fin n)} (h : Disjoint S T) :
    ((S ∪ T).filter p).card = (S.filter p).card + (T.filter p).card := by
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem pos_insert (j i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    posIn j (insert i S) = posIn j S + if i < j then 1 else 0 := by
  unfold posIn
  by_cases h : i < j
  · rw [Finset.filter_insert, if_pos h, if_pos h, Finset.card_insert_of_notMem]
    simp [hi]
  · simp [Finset.filter_insert, h]

private theorem pos_union (j : Fin n) {S T : Finset (Fin n)} (h : Disjoint S T) :
    posIn j (S ∪ T) = posIn j S + posIn j T :=
  card_filter_union h

private theorem inv_insert_left (j : Fin n) (S T : Finset (Fin n)) (hj : j ∉ S) :
    invCount (insert j S) T = invCount S T + posIn j T := by
  have he : (insert j S) ×ˢ T = (S ×ˢ T) ∪ (({j} : Finset (Fin n)) ×ˢ T) := by
    ext x
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hd : Disjoint (S ×ˢ T) ((({j} : Finset (Fin n)) ×ˢ T)) := by
    rw [Finset.disjoint_product]
    simp [hj]
  change (((insert j S) ×ˢ T).filter fun p => p.2 < p.1).card =
    ((S ×ˢ T).filter fun p => p.2 < p.1).card + (T.filter fun i => i < j).card
  rw [he, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  have hf : (((({j} : Finset (Fin n)) ×ˢ T)).filter fun p => p.2 < p.1) =
      ({j} : Finset (Fin n)) ×ˢ (T.filter fun i => i < j) := by
    ext x
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h, ht⟩, hl⟩
      exact ⟨h, ht, h ▸ hl⟩
    · rintro ⟨h, ht, hl⟩
      exact ⟨⟨h, ht⟩, h.symm ▸ hl⟩
  rw [hf, Finset.card_product]
  simp

private theorem inv_insert_right (j : Fin n) (S T : Finset (Fin n)) (hj : j ∉ T) :
    invCount S (insert j T) = invCount S T + (S.filter fun i => j < i).card := by
  have he : S ×ˢ (insert j T) = (S ×ˢ T) ∪ (S ×ˢ ({j} : Finset (Fin n))) := by
    ext x
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hd : Disjoint (S ×ˢ T) ((S ×ˢ ({j} : Finset (Fin n)))) := by
    rw [Finset.disjoint_product]
    simp [hj]
  change ((S ×ˢ (insert j T)).filter fun p => p.2 < p.1).card =
    ((S ×ˢ T).filter fun p => p.2 < p.1).card + (S.filter fun i => j < i).card
  rw [he, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  have hf : (((S ×ˢ ({j} : Finset (Fin n)))).filter fun p => p.2 < p.1) =
      (S.filter fun i => j < i) ×ˢ ({j} : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hs, h⟩, hl⟩
      exact ⟨⟨hs, h ▸ hl⟩, h⟩
    · rintro ⟨⟨hs, hl⟩, h⟩
      exact ⟨⟨hs, h⟩, h.symm ▸ hl⟩
  rw [hf, Finset.card_product]
  simp

private theorem card_split (j : Fin n) (S : Finset (Fin n)) (hj : j ∉ S) :
    S.card = posIn j S + (S.filter fun i => j < i).card := by
  unfold posIn
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < j)]
  congr 1
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hne : i ≠ j := fun e => hj (e ▸ hi)
  exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hne.symm, not_lt_of_gt⟩

private theorem wedge_zero_left (f : Finset (Fin n) → R) :
    wedge 0 f = 0 := by
  ext U
  simp [wedge]

private theorem wedge_zero_right (f : Finset (Fin n) → R) :
    wedge f 0 = 0 := by
  ext U
  simp [wedge]

private theorem D_zero (j : Fin n) : D j (0 : Finset (Fin n) → R) = 0 := by
  ext U
  simp [D]

private theorem scale_zero (c : R) : scale c (0 : Finset (Fin n) → R) = 0 := by
  ext U
  simp [scale]

private theorem neg_pow_twice (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul]
  simp

private theorem cartan_atoms (j : Fin n) (S T : Finset (Fin n)) (c d : R) :
    D j (wedge (atom S c) (atom T d)) =
      wedge (D j (atom S c)) (atom T d) +
        scale ((-1 : R) ^ S.card) (wedge (atom S c) (D j (atom T d))) := by
  classical
  by_cases hs : j ∈ S
  · obtain ⟨A, ha, rfl⟩ : ∃ A : Finset (Fin n), j ∉ A ∧ S = insert j A :=
      ⟨S.erase j, Finset.notMem_erase _ _, (Finset.insert_erase hs).symm⟩
    clear hs
    by_cases ht : j ∈ T
    · obtain ⟨B, hb, rfl⟩ : ∃ B : Finset (Fin n), j ∉ B ∧ T = insert j B :=
        ⟨T.erase j, Finset.notMem_erase _ _, (Finset.insert_erase ht).symm⟩
      clear ht
      by_cases h : Disjoint A B
      · simp only [wedge_atom, D_atom, Finset.disjoint_insert_left,
          Finset.disjoint_insert_right, Finset.mem_insert_self, not_true_eq_false, false_and,
          ha, hb, not_false_eq_true, true_and, h, if_true, if_false, D_zero,
          Finset.erase_insert ha, Finset.erase_insert hb, Finset.insert_union, Finset.union_insert,
          Finset.card_insert_of_notMem ha, inv_insert_right j A B hb, inv_insert_left j A B ha]
        ext U
        simp only [atom, scale, Pi.zero_apply, Pi.add_apply, mul_ite, mul_zero]
        split_ifs
        · have e₁ : (-1 : R) ^ (invCount A B + (A.filter fun i => j < i).card) *
                (-1 : R) ^ posIn j A = (-1 : R) ^ (A.card + invCount A B) := by
              rw [← pow_add]
              congr 1
              have hc := card_split j A ha
              omega
          have e₂ : (-1 : R) ^ (A.card + 1) * (-1 : R) ^ (invCount A B + posIn j B) *
                (-1 : R) ^ posIn j B = -((-1 : R) ^ (A.card + invCount A B)) := by
              rw [← pow_add, ← pow_add, show A.card + 1 + (invCount A B + posIn j B) +
                  posIn j B = (A.card + invCount A B + 1) + 2 * posIn j B by omega,
                neg_pow_twice, pow_succ]
              ring
          rw [show (-1 : R) ^ (invCount A B + (A.filter fun i => j < i).card) *
              ((-1 : R) ^ posIn j A * c) * d =
                ((-1 : R) ^ (invCount A B + (A.filter fun i => j < i).card) *
                  (-1 : R) ^ posIn j A) * c * d by ring, e₁,
            show (-1 : R) ^ (A.card + 1) * ((-1 : R) ^ (invCount A B + posIn j B) *
              c * ((-1 : R) ^ posIn j B * d)) =
                ((-1 : R) ^ (A.card + 1) * (-1 : R) ^ (invCount A B + posIn j B) *
                  (-1 : R) ^ posIn j B) * c * d by ring, e₂]
          ring
        · simp
      · simp [wedge_atom, D_atom, Finset.disjoint_insert_left, Finset.disjoint_insert_right,
          ha, hb, h, D_zero, scale_zero]
    · by_cases h : Disjoint A T
      · have hj : j ∉ A ∪ T := by simp [ha, ht]
        simp only [wedge_atom, D_atom, Finset.disjoint_insert_left, ht, not_false_eq_true,
          true_and, h, if_true, if_false, Finset.mem_insert_self, Finset.erase_insert ha,
          Finset.insert_union, Finset.erase_insert hj, wedge_zero_right, scale_zero, add_zero,
          inv_insert_left j A T ha, pos_union j h]
        have he : (-1 : R) ^ (posIn j A + posIn j T) *
              (-1 : R) ^ (invCount A T + posIn j T) =
            (-1 : R) ^ invCount A T * (-1 : R) ^ posIn j A := by
          rw [← pow_add, ← pow_add, show posIn j A + posIn j T +
            (invCount A T + posIn j T) = invCount A T + posIn j A + 2 * posIn j T by omega,
            neg_pow_twice]
        congr 1
        calc
          _ = ((-1 : R) ^ (posIn j A + posIn j T) *
                (-1 : R) ^ (invCount A T + posIn j T)) * c * d := by ring
          _ = _ := by rw [he]; ring
      · simp [wedge_atom, D_atom, Finset.disjoint_insert_left, ha, ht, h, D_zero,
          wedge_zero_right, scale_zero]
  · by_cases ht : j ∈ T
    · obtain ⟨B, hb, rfl⟩ : ∃ B : Finset (Fin n), j ∉ B ∧ T = insert j B :=
        ⟨T.erase j, Finset.notMem_erase _ _, (Finset.insert_erase ht).symm⟩
      clear ht
      by_cases h : Disjoint S B
      · have hj : j ∉ S ∪ B := by simp [hs, hb]
        simp only [wedge_atom, D_atom, Finset.disjoint_insert_right, hs, not_false_eq_true,
          true_and, h, if_true, if_false, Finset.mem_insert_self, Finset.erase_insert hb,
          Finset.union_insert, Finset.erase_insert hj, wedge_zero_left, zero_add,
          inv_insert_right j S B hb, pos_union j h]
        have he : (-1 : R) ^ (posIn j S + posIn j B) *
              (-1 : R) ^ (invCount S B + (S.filter fun i => j < i).card) =
            (-1 : R) ^ S.card * (-1 : R) ^ invCount S B * (-1 : R) ^ posIn j B := by
          simp only [← pow_add]
          congr 1
          have hc := card_split j S hs
          omega
        ext U
        simp only [atom, scale, mul_ite, mul_zero]
        split_ifs
        · calc
            _ = ((-1 : R) ^ (posIn j S + posIn j B) *
                  (-1 : R) ^ (invCount S B + (S.filter fun i => j < i).card)) * c * d := by ring
            _ = _ := by rw [he]; ring
        · rfl
      · simp [wedge_atom, D_atom, Finset.disjoint_insert_right, hs, hb, h, D_zero,
          wedge_zero_left, scale_zero]
    · by_cases h : Disjoint S T <;>
        simp [wedge_atom, D_atom, hs, ht, h, D_zero, wedge_zero_left, wedge_zero_right, scale_zero]

private theorem cartan_D (j : Fin n) (p : ℕ) (f g : Finset (Fin n) → R)
    (hf : ∀ S, S.card ≠ p → f S = 0) :
    D j (wedge f g) = wedge (D j f) g + scale ((-1 : R) ^ p) (wedge f (D j g)) := by
  rw [← sum_atom f, ← sum_atom g]
  simp only [wedge_sum_left, wedge_sum_right, D_sum, scale_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S.card = p
  · simpa only [hS] using cartan_atoms j S T (f S) (g T)
  · have hz : atom S (f S) = 0 := by
      rw [hf S hS]
      ext U
      simp [atom]
    simp [hz, wedge_zero_left, D_zero, scale_zero]

private theorem cartan (X : Fin n → R) (p : ℕ) (f g : Finset (Fin n) → R)
    (hf : ∀ S, S.card ≠ p → f S = 0) :
    contract X (wedge f g) =
      wedge (contract X f) g + scale ((-1 : R) ^ p) (wedge f (contract X g)) := by
  simp only [contract_sum, cartan_D _ p f g hf, scale_add, Finset.sum_add_distrib,
    wedge_sum_left, wedge_sum_right, scale_sum, ← scale_wedge_left, ← scale_wedge_right]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [scale_comp, scale_comp, mul_comm (X j)]

private theorem D_self (j : Fin n) (f : Finset (Fin n) → R) :
    D j (D j f) = 0 := by
  ext U
  by_cases hj : j ∈ U <;> simp [D, hj]

private theorem D_swap (i j : Fin n) (f : Finset (Fin n) → R) :
    D i (D j f) + D j (D i f) = 0 := by
  by_cases he : i = j
  · subst j
    rw [D_self, add_zero]
  ext U
  by_cases hi : i ∈ U
  · simp [D, hi]
  by_cases hj : j ∈ U
  · simp [D, hj]
  simp only [Pi.add_apply, Pi.zero_apply, D, if_neg hi, if_neg hj, Finset.mem_insert,
    he, Ne.symm he, false_or]
  rw [Finset.insert_comm j i U]
  simp only [← mul_assoc, ← pow_add]
  rw [← add_mul]
  have h : posIn i U + posIn j (insert i U) = posIn j U + posIn i (insert j U) + 1 ∨
      posIn j U + posIn i (insert j U) = posIn i U + posIn j (insert i U) + 1 := by
    rw [pos_insert j i U hi, pos_insert i j U hj]
    rcases lt_or_gt_of_ne he with h | h
    · simp only [h, not_lt_of_gt h, if_true, if_false]
      omega
    · simp only [h, not_lt_of_gt h, if_true, if_false]
      omega
  rcases h with h | h
  · rw [h, pow_succ]
    ring
  · rw [h, pow_succ]
    ring

private theorem contract_square (X : Fin n → R) (f : Finset (Fin n) → R) :
    contract X (contract X f) = 0 := by
  classical
  simp only [contract_sum, D_sum, D_scale, scale_sum, scale_comp]
  rw [← Finset.sum_product']
  apply Finset.sum_ninvolution Prod.swap
  · intro p
    have hc : X p.1 * X p.2 = X p.2 * X p.1 := mul_comm _ _
    dsimp
    rw [← hc, ← scale_add, D_swap, scale_zero]
  · intro p hp hfix
    have he : p.2 = p.1 := congrArg Prod.fst hfix
    apply hp
    rw [he, D_self, scale_zero]
  · intro p
    simp
  · intro p
    cases p
    rfl

private theorem contract_zero (X : Fin n → R) :
    contract X (0 : Finset (Fin n) → R) = 0 := by
  ext U
  simp [contract]

private theorem contract_add (X : Fin n → R) (f g : Finset (Fin n) → R) :
    contract X (f + g) = contract X f + contract X g := by
  ext U
  simp only [contract, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ U <;> simp [hj]

private theorem contract_scale (X : Fin n → R) (c : R) (f : Finset (Fin n) → R) :
    contract X (scale c f) = scale c (contract X f) := by
  ext U
  simp only [contract, scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ U
  · simp [hj]
  · simp only [if_neg hj]
    ring

private theorem contract_part (X : Fin n → R) (p : ℕ) (f : Finset (Fin n) → R) :
    contract X (homogPart (p + 1) f) = homogPart p (contract X f) := by
  ext U
  by_cases h : U.card = p
  · simp only [homogPart, if_pos h, contract]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ U
    · simp [hj]
    · simp [hj, Finset.card_insert_of_notMem hj, h]
  · simp only [homogPart, if_neg h, contract]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ U
    · simp [hj]
    · simp [hj, Finset.card_insert_of_notMem hj, h]

private theorem contract_part_zero (X : Fin n → R) (f : Finset (Fin n) → R) :
    contract X (homogPart 0 f) = 0 := by
  ext U
  simp only [contract, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ U
  · simp [hj]
  · simp [hj, homogPart, Finset.card_insert_of_notMem hj]

private theorem sum_part (f : Finset (Fin n) → R) :
    (∑ p ∈ Finset.range (n + 1), homogPart p f) = f := by
  ext U
  have hc : U.card ≤ n := by simpa using Finset.card_le_univ U
  simp [Finset.sum_apply, homogPart, Nat.lt_succ_of_le hc]

private theorem sum_closed {ι M : Type*} [AddCommMonoid M] {J : Set M}
    (h0 : (0 : M) ∈ J) (ha : ∀ f g, f ∈ J → g ∈ J → f + g ∈ J)
    (s : Finset ι) (f : ι → M) (hf : ∀ i ∈ s, f i ∈ J) :
    (∑ i ∈ s, f i) ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ha _ _ (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private structure LinearHomog (J : Set (Finset (Fin n) → R)) : Prop where
  zero : (0 : Finset (Fin n) → R) ∈ J
  add : ∀ f g, f ∈ J → g ∈ J → f + g ∈ J
  scale : ∀ c f, f ∈ J → scale c f ∈ J
  part : ∀ f, f ∈ J → ∀ p, homogPart p f ∈ J

private theorem stage_linear {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I)
    (k : ℕ) : LinearHomog (symbolicPow I k) := by
  induction k with
  | zero => exact ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.2.2⟩
    | succ k =>
      refine ⟨⟨ih.zero, fun X => ?_⟩, ?_, ?_, ?_⟩
      · rw [contract_zero]
        exact ih.zero
      · rintro f g ⟨hf, hdf⟩ ⟨hg, hdg⟩
        refine ⟨ih.add _ _ hf hg, fun X => ?_⟩
        rw [contract_add]
        exact ih.add _ _ (hdf X) (hdg X)
      · rintro c f ⟨hf, hdf⟩
        refine ⟨ih.scale _ _ hf, fun X => ?_⟩
        rw [contract_scale]
        exact ih.scale _ _ (hdf X)
      · rintro f ⟨hf, hdf⟩ p
        refine ⟨ih.part _ hf p, fun X => ?_⟩
        cases p with
        | zero => rw [contract_part_zero]; exact ih.zero
        | succ p => rw [contract_part]; exact ih.part _ (hdf X) p

private theorem stage_down {I : Set (Finset (Fin n) → R)}
    {k : ℕ} {f : Finset (Fin n) → R} (hf : f ∈ symbolicPow I k) :
    f ∈ symbolicPow I (k - 1) ∧ ∀ X, contract X f ∈ symbolicPow I (k - 1) := by
  cases k with
  | zero => exact ⟨trivial, fun _ => trivial⟩
  | succ k =>
    cases k with
    | zero => exact ⟨trivial, fun _ => trivial⟩
    | succ k => exact hf

private theorem stage_mul {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I)
    (a b : ℕ) (f g : Finset (Fin n) → R)
    (hf : f ∈ symbolicPow I a) (hg : g ∈ symbolicPow I b) :
    wedge f g ∈ symbolicPow I (a + b) := by
  suffices H : ∀ m a b, a + b = m → ∀ f g,
      f ∈ symbolicPow I a → g ∈ symbolicPow I b → wedge f g ∈ symbolicPow I m by
    exact H _ a b rfl f g hf hg
  clear a b f g hf hg
  intro m
  induction m with
  | zero => exact fun _ _ _ _ _ _ _ => trivial
  | succ m ih =>
    intro a b hab f g hf hg
    cases m with
    | zero =>
      by_cases ha : a = 0
      · have hb : b = 1 := by omega
        subst b
        exact hI.2.2.2.2.1 _ _ hg
      · have he : a = 1 := by omega
        subst a
        exact hI.2.2.2.1 _ _ hf
    | succ m =>
      have lo := stage_linear hI (m + 1)
      have hi := stage_linear hI (m + 2)
      have wleft (ha : a ≠ 0) (u v : Finset (Fin n) → R)
          (hu : u ∈ symbolicPow I (a - 1)) (hv : v ∈ symbolicPow I b) :
          wedge u v ∈ symbolicPow I (m + 1) :=
        ih (a - 1) b (by omega) u v hu hv
      have wright (hb : b ≠ 0) (u v : Finset (Fin n) → R)
          (hu : u ∈ symbolicPow I a) (hv : v ∈ symbolicPow I (b - 1)) :
          wedge u v ∈ symbolicPow I (m + 1) :=
        ih a (b - 1) (by omega) u v hu hv
      rw [← sum_part f, wedge_sum_left]
      apply sum_closed hi.zero hi.add
      intro p _
      let u := homogPart p f
      have hu : u ∈ symbolicPow I a := (stage_linear hI a).part _ hf p
      have hp : ∀ S, S.card ≠ p → u S = 0 := by
        intro S h
        simp [u, homogPart, h]
      change wedge u g ∈ symbolicPow I (m + 1) ∧
        ∀ X, contract X (wedge u g) ∈ symbolicPow I (m + 1)
      have hdu := stage_down hu
      have hdg := stage_down hg
      constructor
      · by_cases ha : a = 0
        · exact wright (by omega) _ _ hu hdg.1
        · exact wleft ha _ _ hdu.1 hg
      · intro X
        rw [cartan X p u g hp]
        refine lo.add _ _ ?_ (lo.scale _ _ ?_)
        · by_cases ha : a = 0
          · have hz : contract X u ∈ symbolicPow I a := by rw [ha]; trivial
            exact wright (by omega) _ _ hz hdg.1
          · exact wleft ha _ _ (hdu.2 X) hg
        · by_cases hb : b = 0
          · have hz : contract X g ∈ symbolicPow I b := by rw [hb]; trivial
            exact wleft (by omega) _ _ hdu.1 hz
          · exact wright hb _ _ hu (hdg.2 X)

private theorem stage_ideal {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I)
    (k : ℕ) : IsHomogIdeal (symbolicPow I k) := by
  obtain ⟨hz, ha, hs, hh⟩ := stage_linear hI k
  refine ⟨hz, ha, hs, ?_, ?_, hh⟩
  · intro f g hf
    simpa only [Nat.add_zero] using stage_mul hI k 0 f g hf trivial
  · intro f g hg
    simpa only [Nat.zero_add] using stage_mul hI 0 k f g trivial hg

private theorem stage_iter (I : Set (Finset (Fin n) → R)) (k : ℕ)
    (f : Finset (Fin n) → R) :
    f ∈ symbolicPow I (k + 1) ↔
      ∀ L : List (Fin n → R), L.length < k + 1 → iterContract L f ∈ I := by
  induction k generalizing f with
  | zero =>
    change f ∈ I ↔ _
    constructor
    · intro hf L hL
      cases L with
      | nil => exact hf
      | cons X L => simp at hL
    · intro hf
      exact hf [] (by simp)
  | succ k ih =>
    change (f ∈ symbolicPow I (k + 1) ∧ ∀ X, contract X f ∈ symbolicPow I (k + 1)) ↔ _
    simp only [ih]
    constructor
    · rintro ⟨hf, hdf⟩ L hL
      cases L with
      | nil => exact hf [] (by simp)
      | cons X L =>
        exact hdf X L (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hL)
    · intro hf
      refine ⟨fun L hL => hf L (by omega), fun X L hL => ?_⟩
      exact hf (X :: L) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff])

private theorem ordinary_le_stage {I : Set (Finset (Fin n) → R)} (hI : IsHomogIdeal I)
    {k : ℕ} {f : Finset (Fin n) → R} (hf : InIdealPow I k f) :
    f ∈ symbolicPow I k := by
  induction hf with
  | base h => exact h
  | zero => exact (stage_linear hI _).zero
  | add _ _ h₁ h₂ => exact (stage_linear hI _).add _ _ h₁ h₂
  | mul h _ ih => simpa only [Nat.add_comm] using stage_mul hI 1 _ _ _ h ih

private def weight (P : Fin n → Prop) [DecidablePred P] (S : Finset (Fin n)) : ℕ :=
  (S.filter P).card

private def threshold (R : Type*) [CommRing R] (P : Fin n → Prop) [DecidablePred P]
    (d : ℕ) : Set (Finset (Fin n) → R) :=
  { f | ∀ S, weight P S < d → f S = 0 }

private theorem weight_insert (P : Fin n → Prop) [DecidablePred P]
    (j : Fin n) (S : Finset (Fin n)) (hj : j ∉ S) :
    weight P (insert j S) = weight P S + if P j then 1 else 0 := by
  unfold weight
  by_cases h : P j
  · rw [Finset.filter_insert, if_pos h, if_pos h, Finset.card_insert_of_notMem]
    simp [hj]
  · simp [Finset.filter_insert, h]

private theorem weight_split (P : Fin n → Prop) [DecidablePred P]
    {S U : Finset (Fin n)} (hs : S ⊆ U) :
    weight P U = weight P S + weight P (U \ S) := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hs]
  exact card_filter_union Finset.disjoint_sdiff

private theorem threshold_mul (P : Fin n → Prop) [DecidablePred P]
    {a b : ℕ} {f g : Finset (Fin n) → R}
    (hf : f ∈ threshold R P a) (hg : g ∈ threshold R P b) :
    wedge f g ∈ threshold R P (a + b) := by
  intro U hU
  unfold wedge
  apply Finset.sum_eq_zero
  intro S hs
  have he := weight_split P (Finset.mem_powerset.mp hs)
  by_cases ha : weight P S < a
  · simp [hf S ha]
  · have hb : weight P (U \ S) < b := by omega
    simp [hg (U \ S) hb]

private theorem threshold_ideal (P : Fin n → Prop) [DecidablePred P] (d : ℕ) :
    IsHomogIdeal (threshold R P d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _
    rfl
  · intro f g hf hg S hS
    simp [hf S hS, hg S hS]
  · intro c f hf S hS
    simp [hf S hS]
  · intro f g hf
    have hg : g ∈ threshold R P 0 := fun _ h => (Nat.not_lt_zero _ h).elim
    simpa only [Nat.add_zero] using threshold_mul P hf hg
  · intro f g hg
    have hf : f ∈ threshold R P 0 := fun _ h => (Nat.not_lt_zero _ h).elim
    simpa only [Nat.zero_add] using threshold_mul P hf hg
  · intro f hf p S hS
    simp [homogPart, hf S hS]

private theorem threshold_next (P : Fin n → Prop) [DecidablePred P]
    (m : ℕ) (hm : 0 < m) (f : Finset (Fin n) → R) :
    f ∈ threshold R P (m + 1) ↔
      f ∈ threshold R P m ∧ ∀ X, contract X f ∈ threshold R P m := by
  constructor
  · intro hf
    refine ⟨fun S h => hf S (by omega), fun X S hS => ?_⟩
    unfold contract
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · simp [hj]
    · have he := weight_insert P j S hj
      have hb : weight P (insert j S) < m + 1 := by
        by_cases hp : P j <;> simp [hp] at he <;> omega
      simp [hj, hf _ hb]
  · rintro ⟨hf, hc⟩ S hS
    by_cases h : weight P S < m
    · exact hf S h
    · have he : weight P S = m := by omega
      have hpos : 0 < (S.filter P).card := by
        change 0 < weight P S
        rw [he]
        exact hm
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      obtain ⟨hjS, hjP⟩ := Finset.mem_filter.mp hj
      have hins := weight_insert P j (S.erase j) (Finset.notMem_erase _ _)
      rw [Finset.insert_erase hjS, if_pos hjP] at hins
      have hlt : weight P (S.erase j) < m := by omega
      have hz := hc (fun i => if i = j then 1 else 0) (S.erase j) hlt
      rw [contract_coord] at hz
      simpa [D, Finset.insert_erase hjS] using hz

private theorem threshold_symbolic (P : Fin n → Prop) [DecidablePred P]
    (d : ℕ) (hd : 0 < d) (k : ℕ) :
    symbolicPow (threshold R P d) (k + 1) = threshold R P (d + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext f
    change (f ∈ symbolicPow (threshold R P d) (k + 1) ∧
        ∀ X, contract X f ∈ symbolicPow (threshold R P d) (k + 1)) ↔
      f ∈ threshold R P (d + k + 1)
    rw [ih]
    exact (threshold_next P (d + k) (by omega) f).symm

private theorem threshold_forward (P : Fin n → Prop) [DecidablePred P]
    (d : ℕ) {k : ℕ} {f : Finset (Fin n) → R} (hf : InIdealPow (threshold R P d) k f) :
    f ∈ threshold R P (k * d) := by
  induction hf with
  | base h => simpa only [one_mul] using h
  | zero => exact (threshold_ideal P _).1
  | add _ _ h₁ h₂ => exact (threshold_ideal P _).2.1 _ _ h₁ h₂
  | mul h _ ih =>
    simpa only [Nat.add_mul, one_mul, Nat.add_comm] using threshold_mul P h ih

private theorem threshold_atom (P : Fin n → Prop) [DecidablePred P]
    {d : ℕ} (S : Finset (Fin n)) (c : R) (hS : d ≤ weight P S) :
    atom S c ∈ threshold R P d := by
  intro U hU
  have hne : U ≠ S := fun e => (Nat.not_lt_of_ge hS) (e ▸ hU)
  simp [atom, hne]

private theorem threshold_atom_pow (P : Fin n → Prop) [DecidablePred P]
    (d k : ℕ) (S : Finset (Fin n)) (c : R) (hS : (k + 1) * d ≤ weight P S) :
    InIdealPow (threshold R P d) (k + 1) (atom S c) := by
  induction k generalizing S c with
  | zero => exact InIdealPow.base (threshold_atom P S c (by simpa using hS))
  | succ k ih =>
    have hbound : (k + 1) * d + d ≤ weight P S := by
      simpa only [Nat.succ_eq_add_one, Nat.add_mul, one_mul] using hS
    have hd : d ≤ (S.filter P).card := by change d ≤ weight P S; omega
    obtain ⟨A, hA, hAd⟩ := Finset.exists_subset_card_eq hd
    have hAS : A ⊆ S := hA.trans (Finset.filter_subset _ _)
    have hweightA : weight P A = d := by
      unfold weight
      rw [Finset.filter_eq_self.mpr (fun i hi => (Finset.mem_filter.mp (hA hi)).2), hAd]
    let B := S \ A
    have hAB : Disjoint A B := Finset.disjoint_sdiff
    have hUnion : A ∪ B = S := Finset.union_sdiff_of_subset hAS
    have hw := weight_split P hAS
    have hB : (k + 1) * d ≤ weight P B := by
      change (k + 1) * d ≤ weight P (S \ A)
      omega
    let s : R := (-1 : R) ^ invCount A B
    have hs : s * s = 1 := by
      dsimp [s]
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    have h := InIdealPow.mul (threshold_atom P A s hweightA.ge) (ih B c hB)
    rw [wedge_atom, if_pos hAB, hUnion] at h
    change InIdealPow (threshold R P d) (k + 1 + 1) (atom S (s * s * c)) at h
    rwa [hs, one_mul] at h

private theorem threshold_ordinary (P : Fin n → Prop) [DecidablePred P]
    (d k : ℕ) (f : Finset (Fin n) → R) :
    InIdealPow (threshold R P d) (k + 1) f ↔ f ∈ threshold R P ((k + 1) * d) := by
  refine ⟨threshold_forward P d, fun hf => ?_⟩
  rw [← sum_atom f]
  apply sum_closed InIdealPow.zero (fun _ _ => InIdealPow.add)
  intro S _
  by_cases hS : weight P S < (k + 1) * d
  · have hz : atom S (f S) = 0 := by
      rw [hf S hS]
      ext U
      simp [atom]
    rw [hz]
    exact InIdealPow.zero
  · exact threshold_atom_pow P d k S (f S) (Nat.le_of_not_gt hS)

end OMA.Proof480757

open OMA.Proof480757

theorem OMA.solution : type_of% @OMA.S_mo_480757.main := by
  intro R inst n
  refine ⟨cartan, contract_square, ?_, ?_, ?_⟩
  · intro I hI
    refine ⟨fun k _ => stage_ideal hI k, ?_, ?_, fun _ _ _ hf => ordinary_le_stage hI hf⟩
    · intro k hk f
      cases k with
      | zero => omega
      | succ k => exact stage_iter I k f
    · intro a _ b _ f g hf hg
      exact stage_mul hI a b f g hf hg
  · intro r k _ hk
    let P : Fin n → Prop := fun i => i.val < r
    letI : DecidablePred P := fun i => inferInstanceAs (Decidable (i.val < r))
    have he : pfaffianIdeal R n r = threshold R P 1 := by
      ext f
      change (∀ S, weight P S = 0 → f S = 0) ↔ (∀ S, weight P S < 1 → f S = 0)
      simp [Nat.lt_one_iff]
    rw [he]
    cases k with
    | zero => omega
    | succ k =>
      have hs : symbolicPow (threshold R P 1) (k + 1) = threshold R P (k + 1) := by
        simpa only [Nat.add_comm] using threshold_symbolic (R := R) P 1 (by decide) k
      refine ⟨threshold_ideal P 1, ?_, ?_⟩
      · rw [hs]
        intro f
        rfl
      · rw [hs]
        intro f
        simpa only [Nat.mul_one] using (threshold_ordinary P 1 k f).symm
  · intro d k hd hk
    let P : Fin n → Prop := fun _ => True
    letI : DecidablePred P := fun _ => inferInstanceAs (Decidable True)
    have hw (S : Finset (Fin n)) : weight P S = S.card := by
      simp [weight, P]
    have he (m : ℕ) : degIdeal R n m = threshold R P m := by
      ext f
      change (∀ S : Finset (Fin n), S.card < m → f S = 0) ↔
        (∀ S : Finset (Fin n), weight P S < m → f S = 0)
      simp only [hw]
    cases k with
    | zero => omega
    | succ k =>
      have hdeg : d + (k + 1) - 1 = d + k := by omega
      have hsym (f : Finset (Fin n) → R) :
          f ∈ symbolicPow (degIdeal R n d) (k + 1) ↔
            f ∈ degIdeal R n (d + (k + 1) - 1) := by
        rw [hdeg, he d, he (d + k), threshold_symbolic P d hd k]
      have hord (f : Finset (Fin n) → R) :
          InIdealPow (degIdeal R n d) (k + 1) f ↔ f ∈ degIdeal R n ((k + 1) * d) := by
        rw [he d, he ((k + 1) * d)]
        exact threshold_ordinary P d k f
      refine ⟨he d ▸ threshold_ideal P d, hsym, hord, ?_⟩
      intro hR hd₂ hk₂ hn
      letI := hR
      have hcard : d + k ≤ (Finset.univ : Finset (Fin n)).card := by
        simpa [hdeg] using hn
      obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hcard
      have hmul := Nat.mul_le_mul_left k hd₂
      rw [Nat.mul_two] at hmul
      have hlt : d + k < (k + 1) * d := by
        rw [Nat.add_mul, one_mul]
        omega
      refine ⟨atom S 1, (hsym _).mpr ?_, fun hp => ?_⟩
      · rw [he, hdeg]
        exact threshold_atom P S 1 (by rw [hw, hS])
      · have hz := (hord _).mp hp S (hS ▸ hlt)
        simpa [atom] using hz
