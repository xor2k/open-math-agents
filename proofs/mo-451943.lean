import OMAStatements.S_mo_451943
import Mathlib

namespace OMA.Sol451943
open OMA.S_mo_451943

theorem diffBig {α : Type} (A B : Set α) (hA : A.Infinite) (hB : B ∈ Big A) (b : α) :
    B \ {b} ∈ Big A := by
  obtain ⟨hBA, ⟨e⟩⟩ := hB
  refine ⟨fun x hx => hBA hx.1, ?_⟩
  have hBi : B.Infinite := fun hf => hA (by
    have := hf.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv B e))
  have hDi : (B \ {b}).Infinite := hBi.sdiff (Set.finite_singleton b)
  have key : Cardinal.mk (B \ {b} : Set α) = Cardinal.mk B := by
    by_cases hb : b ∈ B
    · have h2 := Cardinal.mk_sdiff_add_mk (S := B) (T := {b}) (by simpa using hb)
      rw [Cardinal.mk_singleton] at h2
      have : Cardinal.aleph0 ≤ Cardinal.mk (B \ {b} : Set α) :=
        Cardinal.infinite_iff.mp hDi.to_subtype
      rw [Cardinal.add_one_eq this] at h2
      exact h2
    · rw [Set.sdiff_singleton_eq_self hb]
  have : Cardinal.mk (B \ {b} : Set α) = Cardinal.mk A := key.trans (Cardinal.mk_congr e)
  exact Cardinal.eq.mp this

noncomputable def U (α : Type) : Ultrafilter (Finset α) := Ultrafilter.of Filter.atTop

open Classical in
def Ev {α : Type} (C : Set α) : Set (Finset α) := {F | Even (F.filter (· ∈ C)).card}

theorem memF {α : Type} (b : α) : {F : Finset α | b ∈ F} ∈ U α := by
  apply Ultrafilter.of_le
  filter_upwards [Filter.eventually_ge_atTop ({b} : Finset α)] with F hF
  exact hF (Finset.mem_singleton_self b)

open Classical in
theorem flip {α : Type} (C : Set α) (b : α) (hb : b ∈ C) :
    (Ev (C \ {b}) ∈ U α) ↔ ¬ (Ev C ∈ U α) := by
  rw [← Ultrafilter.compl_mem_iff_notMem]
  constructor
  · intro h
    filter_upwards [h, memF b] with F h1 h2
    intro h3
    simp only [Ev, Set.mem_ofPred_eq] at h1 h3
    have e : F.filter (· ∈ C) = insert b (F.filter (· ∈ C \ {b})) := by
      ext x; by_cases hx : x = b <;> simp [hx, hb, h2]
    rw [e, Finset.card_insert_of_notMem (by simp)] at h3
    exact (Nat.not_even_iff_odd.mpr h1.add_one) (by convert h3)
  · intro h
    filter_upwards [h, memF b] with F h1 h2
    simp only [Ev, Set.mem_ofPred_eq, Set.mem_compl_iff] at h1 ⊢
    have e : F.filter (· ∈ C) = insert b (F.filter (· ∈ C \ {b})) := by
      ext x; by_cases hx : x = b <;> simp [hx, hb, h2]
    rw [e, Finset.card_insert_of_notMem (by simp)] at h1
    rcases Nat.even_or_odd (F.filter (· ∈ C \ {b})).card with h4 | h4
    · convert h4
    · exact absurd (by convert h4.add_one) h1

end OMA.Sol451943

theorem OMA.solution : type_of% @OMA.S_mo_451943.main := by
  intro α A hA
  refine ⟨{C | C ∈ OMA.S_mo_451943.Big A ∧ OMA.Sol451943.Ev C ∈ OMA.Sol451943.U α},
    fun C hC => hC.1, ?_⟩
  intro B hB hM
  obtain ⟨hBA, ⟨e⟩⟩ := hB
  have hne : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA.nonempty
    exact ⟨(e.symm ⟨a, ha⟩).1, (e.symm ⟨a, ha⟩).2⟩
  obtain ⟨b, hb⟩ := hne
  have hB' : B ∈ OMA.S_mo_451943.Big A := ⟨hBA, ⟨e⟩⟩
  have hD := OMA.Sol451943.diffBig A B hA hB' b
  have hf := OMA.Sol451943.flip B b hb
  rcases hM with h | h
  · by_cases hE : OMA.Sol451943.Ev B ∈ OMA.Sol451943.U α
    · exact h B le_rfl ⟨hB', hE⟩
    · exact h (B \ {b}) Set.sdiff_subset ⟨hD, hf.mpr hE⟩
  · have h1 := (h B le_rfl hB').2
    have h2 := (h (B \ {b}) Set.sdiff_subset hD).2
    exact (hf.mp h2) h1
