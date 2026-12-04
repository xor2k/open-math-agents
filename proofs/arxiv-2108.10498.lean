import OMAStatements.S_arxiv_2108_10498
import Mathlib

open OMA.S_arxiv_2108_10498

lemma erase_comm_aux {V : Type*} [DecidableEq V] (S : Finset V) (u v : V) :
    (S.erase u).erase v = (S.erase v).erase u := by
  ext x
  simp only [Finset.mem_erase]
  exact ⟨fun ⟨hxv, hxu, hxS⟩ => ⟨hxu, hxv, hxS⟩, fun ⟨hxu, hxv, hxS⟩ => ⟨hxv, hxu, hxS⟩⟩

lemma ite_sum_zero {V R : Type*} [Fintype V] [AddCommMonoid R]
    (P : Prop) [Decidable P] (f : V → R) :
    (if P then (∑ v, f v) else 0) = ∑ v, (if P then f v else 0) := by
  by_cases h : P <;> simp [h]

lemma ite_ite_zero {R : Type*} [AddCommMonoid R]
    (P Q : Prop) [Decidable P] [Decidable Q] (x : R) :
    (if P then (if Q then x else 0) else 0) = if P ∧ Q then x else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma ite_prop_eq {R : Type*}
    (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) (x y : R) :
    (if P then x else y) = (if Q then x else y) := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.mp hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP (h.mpr hQ))]

lemma summand_comm {V R : Type*} [DecidableEq V] [AddCommMonoid R]
    (valence : V → ℕ) (coeff : Finset V → R) (S : Finset V) (m n : ℕ) (u v : V) :
    (if u ∈ S ∧ valence u = m then
      (if v ∈ S.erase u ∧ valence v = n then coeff ((S.erase u).erase v) else 0)
    else 0) =
    (if v ∈ S ∧ valence v = n then
      (if u ∈ S.erase v ∧ valence u = m then coeff ((S.erase v).erase u) else 0)
    else 0) := by
  rw [erase_comm_aux S u v, ite_ite_zero, ite_ite_zero]
  apply ite_prop_eq
  simp only [Finset.mem_erase]
  exact ⟨fun ⟨⟨huS, hum⟩, ⟨⟨hvu, hvS⟩, hvn⟩⟩ => ⟨⟨hvS, hvn⟩, ⟨⟨Ne.symm hvu, huS⟩, hum⟩⟩,
         fun ⟨⟨hvS, hvn⟩, ⟨⟨huv, huS⟩, hum⟩⟩ => ⟨⟨huS, hum⟩, ⟨⟨Ne.symm huv, hvS⟩, hvn⟩⟩⟩

lemma hollow_comp_apply {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    (valence : V → ℕ) (m n : ℕ) (coeff : Finset V → R) (S : Finset V) :
    (hollow valence m ∘ hollow valence n) coeff S =
      ∑ u, ∑ v,
        if u ∈ S ∧ valence u = m then
          (if v ∈ S.erase u ∧ valence v = n then coeff ((S.erase u).erase v) else 0)
        else 0 := by
  simp only [Function.comp_apply, hollow]
  exact Finset.sum_congr rfl fun u _ => ite_sum_zero (u ∈ S ∧ valence u = m) _

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_10498.main := by
  intro V R _ _ _ valence m n _hm _hn
  funext coeff S
  rw [hollow_comp_apply, hollow_comp_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  exact summand_comm valence coeff S m n u v
