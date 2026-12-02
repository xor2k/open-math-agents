import OMAStatements.S_oeis_a294224
import Mathlib

namespace A294224Aux
open OMA.S_oeis_a294224

lemma pair_inj (z : ℕ) : Function.Injective (fun x : ℕ => ({z, x} : Finset ℕ)) := by
  intro x y h
  simp only at h
  have hx : x ∈ ({z, y} : Finset ℕ) := by rw [← h]; simp
  have hy : y ∈ ({z, x} : Finset ℕ) := by rw [h]; simp
  simp at hx hy
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · rw [hx, hy]
    · exact hy.symm
  · exact hx

lemma move_card {K L : Mesh} (h : Move K L) :
    (L.vertices.card = K.vertices.card + 1 ∧ L.edges.card = K.edges.card + 3) ∨
    (L.vertices.card = K.vertices.card ∧ L.edges.card = K.edges.card) := by
  cases h with
  | split f z hf h3 hv hz fresh =>
    left
    refine ⟨Finset.card_insert_of_notMem hz, ?_⟩
    show (K.edges ∪ spokes f z).card = _
    rw [Finset.card_union_of_disjoint fresh, spokes, Finset.card_image_of_injective _ (pair_inj z), h3]
  | flip d e hd he hs ht disj adjacent =>
    right
    refine ⟨rfl, ?_⟩
    show (insert e (K.edges.erase d)).card = _
    have : e ∉ K.edges.erase d := fun h => he (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem this, Finset.card_erase_of_mem hd]
    have : 0 < K.edges.card := Finset.card_pos.mpr ⟨d, hd⟩
    omega

lemma sphere_card {K : Mesh} (h : Sphere K) : K.edges.card + 6 = 3 * K.vertices.card := by
  induction h with
  | tetra v hv =>
    simp [tetrahedron, Finset.card_powersetCard, hv]; rfl
  | forward h step ih =>
    rcases move_card step with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | backward h step valid ih =>
    rcases move_card step with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma construct (m : ℕ) (hm : 4 ≤ m) : ∃ K : Mesh, Sphere K ∧ K.vertices = Finset.range m ∧
    K.edges ⊆ (Finset.range m).powersetCard 2 ∧ ({0, 1, m - 1} : Finset ℕ) ∈ K.faces := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨tetrahedron (Finset.range 4), Sphere.tetra _ (by simp), rfl, le_refl _, ?_⟩
    simp [tetrahedron]
    decide
  | succ m hm ih =>
    obtain ⟨K, hK, hv, he, hf⟩ := ih
    have h3 : ({0, 1, m - 1} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    have hsub : ({0, 1, m - 1} : Finset ℕ) ⊆ K.vertices := by
      rw [hv]; intro x hx; simp at hx; simp; omega
    have hz : m ∉ K.vertices := by simp [hv]
    have fresh : Disjoint K.edges (spokes {0, 1, m - 1} m) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have := he he1
      simp only [spokes, Finset.mem_image] at he2
      obtain ⟨x, -, rfl⟩ := he2
      simp at this
      have := this.1 (Finset.mem_insert_self m {x})
      simp at this
    refine ⟨splitFace K {0, 1, m - 1} m, Sphere.forward hK (Move.split K _ m hf h3 hsub hz fresh), ?_, ?_, ?_⟩
    · simp [splitFace, hv, Finset.range_add_one]
    · intro e hee
      simp only [splitFace, Finset.mem_union] at hee
      rcases hee with hee | hee
      · have := he hee
        simp only [Finset.mem_powersetCard] at this ⊢
        exact ⟨fun y hy => by have := this.1 hy; simp at this ⊢; omega, this.2⟩
      · simp only [spokes, Finset.mem_image] at hee
        obtain ⟨x, hx, rfl⟩ := hee
        simp at hx
        simp only [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro y hy; simp at hy; simp; omega
        · rw [Finset.card_pair (by omega)]
    · simp only [splitFace, Finset.mem_union, cone, Finset.mem_image]
      right
      refine ⟨{0, 1}, ?_, ?_⟩
      · simp only [Finset.mem_powersetCard]
        refine ⟨?_, by simp⟩
        intro y hy; simp at hy; simp; omega
      · ext y; simp; omega

end A294224Aux

open A294224Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a294224.main := by
  intro n hn
  open OMA.S_oeis_a294224 in
  obtain ⟨K0, hK0, hv0, he0, -⟩ := construct n (by omega)
  have hc0 := sphere_card hK0
  rw [hv0, Finset.card_range] at hc0
  set G := (Finset.range n).powersetCard 2 with hG
  have hGc : G.card = n.choose 2 := by simp [hG]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hch : (k + 4).choose 2 = k * (k + 1) / 2 + (3 * k + 6) := by
    rw [Nat.choose_two_right]
    have : (k + 4) * (k + 4 - 1) = k * (k + 1) + (3 * k + 6) * 2 := by
      rw [show k + 4 - 1 = k + 3 by omega]; ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  have key : ∀ e ⊆ G, OMA.S_oeis_a294224.planar (Finset.range (k + 4)) e →
      k * (k + 1) / 2 ≤ (G \ e).card := by
    intro e heG ⟨K, hK, hKv, heK⟩
    have := sphere_card hK
    rw [hKv, Finset.card_range] at this
    have := Finset.card_le_card heK
    rw [Finset.card_sdiff_of_subset heG]
    omega
  have hS : (G \ K0.edges).card = k * (k + 1) / 2 := by
    rw [Finset.card_sdiff_of_subset he0]; omega
  have hpl : ∀ e ⊆ K0.edges, OMA.S_oeis_a294224.planar (Finset.range (k + 4)) e :=
    fun e he => ⟨K0, hK0, hv0, he⟩
  simp only [show k + 4 - 4 = k by omega]
  constructor
  · refine ⟨G, le_refl _, k * (k + 1) / 2, ⟨⟨K0.edges, he0, hpl _ (le_refl _), hS⟩, ?_⟩, by ring⟩
    rintro s ⟨e, heG, hpe, rfl⟩
    exact key e heG hpe
  · rintro len ⟨g, hg, k', ⟨-, hlow⟩, rfl⟩
    have hmem : (g \ (g ∩ K0.edges)).card ∈ OMA.S_oeis_a294224.deletionCounts (Finset.range (k + 4)) g :=
      ⟨g ∩ K0.edges, Finset.inter_subset_left, hpl _ Finset.inter_subset_right, rfl⟩
    have h1 := hlow hmem
    rw [Finset.sdiff_inter_self_left] at h1
    have h2 : (g \ K0.edges).card ≤ (G \ K0.edges).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff hg (le_refl _))
    omega
