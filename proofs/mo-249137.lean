import OMAStatements.S_mo_249137
import Mathlib

namespace P249137
open OMA.S_mo_249137
open Matrix

lemma ker_card {a : ℕ} {m : Type} [Fintype m] (A : Matrix m (Fin a) (ZMod 3)) :
    Nat.card {x : Fin a → ZMod 3 // A *ᵥ x = 0} = 3 ^ (a - A.rank) := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Nat.card {x : Fin a → ZMod 3 // A *ᵥ x = 0} = Nat.card (LinearMap.ker A.mulVecLin) := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun x => by simp)
  rw [h2, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  rw [Module.finrank_fin_fun] at h1
  unfold Matrix.rank
  congr 1
  omega

lemma unit_dot {a : ℕ} (i : Fin a) (x : Coloring a) : unitRow i ⬝ᵥ x = x i := by
  simp [unitRow, dotProduct]

lemma cross_dot {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    crossRow p ⬝ᵥ x = x (p 1) + x (p 2) - 2 • x (p 0) := by
  unfold crossRow
  rw [sub_dotProduct, add_dotProduct, smul_dotProduct, unit_dot, unit_dot, unit_dot]

lemma vertex_dot {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    vertexRow p ⬝ᵥ x = x (p 0) + x (p 1) + x (p 2) := by
  unfold vertexRow
  rw [add_dotProduct, add_dotProduct, unit_dot, unit_dot, unit_dot]

lemma cross_iff (u v w : ZMod 3) :
    (v + w - 2 • u = 0) ↔ ((u = v ∧ v = w) ∨ Function.Injective ![u, v, w]) := by
  revert u v w; decide

lemma vert_iff (u v w : ZMod 3) :
    Function.Injective ![u, v, w] ↔ (u + v + w = 0 ∧ ¬ (u - v = 0 ∧ u - w = 0)) := by
  revert u v w; decide

lemma fun_eq {a : ℕ} (x : Coloring a) (p : ArcTriple a) :
    (fun j => x (p j)) = ![x (p 0), x (p 1), x (p 2)] := by
  funext j; fin_cases j <;> rfl

def Lin {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (x : Coloring a) : Prop :=
  (∀ i, x (crossings i 1) + x (crossings i 2) - 2 • x (crossings i 0) = 0) ∧
    ∀ i, x (vertices i 0) + x (vertices i 1) + x (vertices i 2) = 0

def Mono {a v : ℕ} (vertices : Fin v → ArcTriple a) (i : Fin v) (x : Coloring a) : Prop :=
  x (vertices i 0) - x (vertices i 1) = 0 ∧ x (vertices i 0) - x (vertices i 2) = 0

lemma cond_iff {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (S : Finset (Fin v)) (x : Coloring a) :
    (fun i : Fin (constraintRows vertices crossings S).length =>
        (constraintRows vertices crossings S).get i) *ᵥ x = 0 ↔
      Lin vertices crossings x ∧ ∀ i ∈ S, Mono vertices i x := by
  have step : (fun i : Fin (constraintRows vertices crossings S).length =>
        (constraintRows vertices crossings S).get i) *ᵥ x = 0 ↔
      ∀ row ∈ constraintRows vertices crossings S, row ⬝ᵥ x = 0 := by
    rw [funext_iff]
    constructor
    · intro h row hrow
      obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hrow
      exact h k
    · intro h k
      exact h _ (List.get_mem _ _)
  rw [step]
  simp only [constraintRows, List.mem_append, List.mem_ofFn, List.mem_flatMap,
    Finset.mem_toList, List.mem_cons, List.not_mem_nil, or_false]
  simp only [Lin, Mono]
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
    · have := h _ (Or.inl (Or.inl ⟨i, rfl⟩))
      simpa only [cross_dot] using this
    · have := h _ (Or.inl (Or.inr ⟨i, rfl⟩))
      simpa only [vertex_dot] using this
    · have := h _ (Or.inr ⟨i, hi, Or.inl rfl⟩)
      simpa [sub_dotProduct, unit_dot] using this
    · have := h _ (Or.inr ⟨i, hi, Or.inr rfl⟩)
      simpa [sub_dotProduct, unit_dot] using this
  · rintro ⟨⟨h1, h2⟩, h3⟩ row hrow
    rcases hrow with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hi, rfl | rfl⟩
    · simpa only [cross_dot] using h1 i
    · simpa only [vertex_dot] using h2 i
    · simpa [sub_dotProduct, unit_dot] using (h3 i hi).1
    · simpa [sub_dotProduct, unit_dot] using (h3 i hi).2

lemma col_iff {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (x : Coloring a) :
    IsColoring vertices crossings x ↔ Lin vertices crossings x ∧ ∀ i, ¬ Mono vertices i x := by
  unfold IsColoring Lin Mono
  simp only [fun_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => (cross_iff _ _ _).2 (h2 i), fun i => ((vert_iff _ _ _).1 (h1 i)).1⟩,
      fun i => ((vert_iff _ _ _).1 (h1 i)).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i => (vert_iff _ _ _).2 ⟨h2 i, h3 i⟩, fun i => (cross_iff _ _ _).1 (h1 i)⟩

lemma sum_subset_pow {v : ℕ} (B : Finset (Fin v)) :
    ∑ S ∈ (Finset.univ : Finset (Fin v)).powerset, (if S ⊆ B then (-1 : ℤ) ^ S.card else 0) =
      if B = ∅ then 1 else 0 := by
  rw [← Finset.sum_powerset_neg_one_pow_card, ← Finset.sum_filter]
  congr 1
  ext S
  simp

end P249137

open OMA.S_mo_249137 P249137 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_249137.main := by
  classical
  intro a v c vertices crossings
  have hS : ∀ S : Finset (Fin v), (3 : ℤ) ^ (a - constraintRank vertices crossings S) =
      ((Finset.univ.filter (fun x : Coloring a =>
        Lin vertices crossings x ∧ ∀ i ∈ S, Mono vertices i x)).card : ℤ) := by
    intro S
    let A : Matrix (Fin (constraintRows vertices crossings S).length) (Fin a) (ZMod 3) :=
      fun i => (constraintRows vertices crossings S).get i
    have e : constraintRank vertices crossings S = A.rank := rfl
    have h := ker_card A
    have h2 : Nat.card {x // A *ᵥ x = 0} = (Finset.univ.filter (fun x : Coloring a =>
        Lin vertices crossings x ∧ ∀ i ∈ S, Mono vertices i x)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact cond_iff vertices crossings S x
    rw [e]
    exact_mod_cast h.symm.trans h2
  simp_rw [hS]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hL : Lin vertices crossings x
  · have hB := sum_subset_pow (Finset.univ.filter (fun i => Mono vertices i x))
    have e : ∀ S ∈ (Finset.univ : Finset (Fin v)).powerset,
        (-1 : ℤ) ^ S.card * ((if Lin vertices crossings x ∧ ∀ i ∈ S, Mono vertices i x then 1 else 0 : ℕ) : ℤ)
          = if S ⊆ Finset.univ.filter (fun i => Mono vertices i x) then (-1 : ℤ) ^ S.card else 0 := by
      intro S _
      have : (∀ i ∈ S, Mono vertices i x) ↔ S ⊆ Finset.univ.filter (fun i => Mono vertices i x) := by
        constructor
        · intro h i hi; simp [h i hi]
        · intro h i hi; simpa using h hi
      by_cases hs : S ⊆ Finset.univ.filter (fun i => Mono vertices i x)
      · have hm := this.2 hs
        rw [if_pos ⟨hL, hm⟩, if_pos hs]
        simp
      · have hn : ¬ (∀ i ∈ S, Mono vertices i x) := fun h => hs (this.1 h)
        simp [hn, hs]
    rw [Finset.sum_congr rfl e, hB]
    have hc : IsColoring vertices crossings x ↔ Finset.univ.filter (fun i => Mono vertices i x) = ∅ := by
      rw [col_iff, Finset.filter_eq_empty_iff]
      simp [hL]
    by_cases h : IsColoring vertices crossings x
    · simp [h, hc.1 h]
    · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
      simp
  · have h : ¬ IsColoring vertices crossings x := fun h => hL ((col_iff _ _ _).1 h).1
    simp [h, hL]
