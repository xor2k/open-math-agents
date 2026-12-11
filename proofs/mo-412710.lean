import OMAStatements.S_mo_412710

namespace OMA.H412710
open OMA.S_mo_412710

variable {d : ℕ}

lemma mem_neighbors {gs : List (Generator d)} {x y : Vec d} :
    y ∈ neighbors gs x ↔ (∃ g ∈ gs, applyColumns g.forward x = y) ∨
      (∃ g ∈ gs, applyColumns g.backward x = y) := by
  simp [neighbors, List.mem_map]

lemma neighbors_orbit {gs : List (Generator d)} {x y : Vec d} (h : y ∈ neighbors gs x) :
    SameOrbit gs x y := by
  rw [mem_neighbors] at h
  rcases h with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · exact Relation.EqvGen.rel _ _ ⟨g, hg, rfl⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨g, hg, g.rightInverse x⟩)

lemma explore_sub (gs : List (Generator d)) : ∀ n (s : Finset (Vec d)), s ⊆ explore gs n s
  | 0, s => by simp [explore]
  | n+1, s => by
    simp only [explore]
    split_ifs with h
    · exact le_refl _
    · exact (Finset.subset_union_left).trans (explore_sub gs n _)

lemma explore_orbit (gs : List (Generator d)) (x : Vec d) : ∀ n (s : Finset (Vec d)),
    (∀ z ∈ s, SameOrbit gs x z) → ∀ z ∈ explore gs n s, SameOrbit gs x z
  | 0, s, hs => by simpa [explore] using hs
  | n+1, s, hs => by
    simp only [explore]
    split_ifs with h
    · exact hs
    · apply explore_orbit gs x n
      intro z hz
      simp only [expand, Finset.mem_union, Finset.mem_biUnion] at hz
      rcases hz with hz | ⟨w, hw, hz⟩
      · exact hs z hz
      · exact Relation.EqvGen.trans _ _ _ (hs w hw) (neighbors_orbit hz)

def Closed (gs : List (Generator d)) (s : Finset (Vec d)) : Prop :=
  ∀ y ∈ s, neighbors gs y ⊆ s

lemma explore_closed (gs : List (Generator d)) : ∀ n (s : Finset (Vec d)),
    2 ^ d < s.card + n → Closed gs (explore gs n s)
  | 0, s, hs => by
    exfalso
    have := Finset.card_le_univ s
    simp at this hs
    omega
  | n+1, s, hs => by
    simp only [explore]
    split_ifs with h
    · intro y hy z hz
      rw [← h]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, hz⟩)
    · apply explore_closed gs n
      have h1 : s ⊆ expand gs s := Finset.subset_union_left
      have h2 : s ⊂ expand gs s := Finset.ssubset_iff_subset_ne.2 ⟨h1, Ne.symm h⟩
      have := Finset.card_lt_card h2
      omega

lemma closed_orbit {gs : List (Generator d)} {s : Finset (Vec d)} (hc : Closed gs s) :
    ∀ a b, SameOrbit gs a b → (a ∈ s ↔ b ∈ s) := by
  intro a b h
  unfold SameOrbit at h
  induction h with
  | rel a b hab =>
    obtain ⟨g, hg, rfl⟩ := hab
    constructor
    · intro ha
      exact hc a ha (mem_neighbors.2 (Or.inl ⟨g, hg, rfl⟩))
    · intro hb
      have := hc _ hb (mem_neighbors.2 (Or.inr ⟨g, hg, rfl⟩))
      rwa [g.leftInverse a] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma found_iff (gs : List (Generator d)) (x y : Vec d) :
    y ∈ found gs x ↔ SameOrbit gs x y := by
  constructor
  · intro hy
    refine explore_orbit gs x _ {x} ?_ y hy
    intro z hz
    rw [Finset.mem_singleton.1 hz]
    exact Relation.EqvGen.refl x
  · intro h
    have hc : Closed gs (found gs x) :=
      explore_closed gs _ _ (by rw [Finset.card_singleton]; omega)
    have hx : x ∈ found gs x := explore_sub gs _ _ (Finset.mem_singleton_self x)
    exact (closed_orbit hc x y h).1 hx

end OMA.H412710

open OMA.S_mo_412710 OMA.H412710 in
theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  intro d gs x
  have hne : ∀ z, (found gs z).Nonempty :=
    fun z => ⟨z, (found_iff gs z z).2 (Relation.EqvGen.refl z)⟩
  have hrep : ∀ z, representative gs z = (found gs z).min' (hne z) := fun z => by
    simp [representative, hne z]
  have hmem : ∀ z, SameOrbit gs z (representative gs z) := fun z => by
    rw [hrep]; exact (found_iff gs z _).1 (Finset.min'_mem _ _)
  refine ⟨found_iff gs x, hmem x, ?_, ?_⟩
  · intro y hy
    rw [hrep]; exact Finset.min'_le _ _ ((found_iff gs x y).2 hy)
  · intro y
    constructor
    · intro h
      have := Relation.EqvGen.symm _ _ (hmem y)
      rw [← h] at this
      exact Relation.EqvGen.trans _ _ _ (hmem x) this
    · intro h
      have : found gs x = found gs y := by
        ext z
        rw [found_iff, found_iff]
        exact ⟨fun h' => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) h',
          fun h' => Relation.EqvGen.trans _ _ _ h h'⟩
      rw [hrep, hrep]
      simp only [this]
