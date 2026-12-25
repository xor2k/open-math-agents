import OMAStatements.S_mo_313443

open OMA.S_mo_313443

namespace O280RP2

variable {V : Type} [DecidableEq V]

lemma face_sub (T : Finset (Finset V)) (k : ℕ) (s : Finset V)
    (h : s ∈ T.biUnion fun t => t.powersetCard k) : s ⊆ verts T ∧ s.card = k := by
  obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.mp h
  rw [Finset.mem_powersetCard] at hs
  exact ⟨hs.1.trans (Finset.subset_biUnion_of_mem id ht), hs.2⟩

lemma tet_sub (T : Finset (Finset V)) (t : Finset V) (ht : t ∈ T) : t ⊆ verts T :=
  Finset.subset_biUnion_of_mem id ht

lemma dc (T S : Finset (Finset V)) (k : ℕ) (hS : ∀ s ∈ S, s ⊆ verts T ∧ s.card = k) :
    ∑ v ∈ verts T, ((S.filter fun s => v ∈ s).card : ℤ) = k * S.card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := verts T) (t := S)
    (r := fun v s => v ∈ s)
  have h2 : ∑ s ∈ S, ((verts T).bipartiteBelow (fun v s => v ∈ s) s).card = ∑ s ∈ S, k := by
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.bipartiteBelow]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hS s hs).1, (hS s hs).2]
  simp only [Finset.bipartiteAbove] at h
  rw [h2, Finset.sum_const, smul_eq_mul] at h
  have h' : (∑ v ∈ verts T, (S.filter fun s => v ∈ s).card) = k * S.card := by
    rw [h]; ring
  exact_mod_cast h'

lemma card_split {α : Type} (s : Finset α) (q : α → Prop) [DecidablePred q] :
    (s.filter q).card + (s.filter fun x => ¬ q x).card = s.card := by
  exact Finset.card_filter_add_card_filter_not q

lemma bdTris_sub (T : Finset (Finset V)) : bdTris T ⊆ tris T := Finset.filter_subset _ _

lemma bdVerts_sub (T : Finset (Finset V)) : bdVerts T ⊆ verts T := by
  intro v hv
  obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
  exact (face_sub T 3 f (bdTris_sub T hf)).1 hvf

theorem chi (T : Finset (Finset V)) (hT : IsCombMfd T) : bdEuler T = 2 * euler T := by
  obtain ⟨h4, h12, hbe, hlink⟩ := hT
  -- vertex links
  have hA1 : ∑ v ∈ verts T, linkEuler T v =
      2 * ((edges T).card : ℤ) - 3 * (tris T).card + 4 * T.card := by
    simp only [linkEuler, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [dc T (edges T) 2 (fun s hs => face_sub T 2 s hs),
      dc T (tris T) 3 (fun s hs => face_sub T 3 s hs),
      dc T T 4 (fun s hs => ⟨tet_sub T s hs, h4 s hs⟩)]
    push_cast; ring
  have hA2 : ∑ v ∈ verts T, linkEuler T v =
      ∑ v ∈ verts T, (if v ∈ bdVerts T then (1 : ℤ) else 2) :=
    Finset.sum_congr rfl hlink
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (bdVerts_sub T)] at hA2
  have hV := card_split (verts T) (fun v => v ∈ bdVerts T)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (bdVerts_sub T)] at hV
  simp only [nsmul_eq_mul, mul_one] at hA2
  -- triangle / tetrahedron incidences
  have hB1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := tris T) (t := T)
    (r := fun f t => f ⊆ t)
  have hB2 : ∑ t ∈ T, ((tris T).bipartiteBelow (fun f t => f ⊆ t) t).card = ∑ t ∈ T, 4 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.bipartiteBelow]
    have e : ((tris T).filter fun f => f ⊆ t) = t.powersetCard 3 := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hf, hft⟩
        exact ⟨hft, (face_sub T 3 f hf).2⟩
      · rintro ⟨hft, hc⟩
        exact ⟨Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_powersetCard.mpr ⟨hft, hc⟩⟩, hft⟩
    rw [e, Finset.card_powersetCard, h4 t ht]
    rfl
  have hB3 : ∑ f ∈ tris T, ((T.bipartiteAbove (fun f t => f ⊆ t) f).card) =
      ∑ f ∈ tris T, (if cofaces T f = 1 then 1 else 2) := by
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [Finset.bipartiteAbove]
    rcases h12 f hf with h | h
    · rw [if_pos h]; exact h
    · rw [if_neg (by omega)]; exact h
  rw [hB3, hB2, Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_const] at hB1
  have hF := card_split (tris T) (fun f => cofaces T f = 1)
  simp only [smul_eq_mul, mul_one] at hB1
  have hbd : bdTris T = (tris T).filter fun f => cofaces T f = 1 := rfl
  rw [← hbd] at hB1 hF
  -- boundary edges and triangles
  have hC1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := bdEdges T)
    (t := bdTris T) (r := fun e f => e ⊆ f)
  have hC2 : ∑ f ∈ bdTris T, ((bdEdges T).bipartiteBelow (fun e f => e ⊆ f) f).card =
      ∑ f ∈ bdTris T, 3 := by
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [Finset.bipartiteBelow]
    have hf3 : f.card = 3 := (face_sub T 3 f (bdTris_sub T hf)).2
    have e : ((bdEdges T).filter fun e => e ⊆ f) = f.powersetCard 2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨he, hef⟩
        obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp he
        exact ⟨hef, (Finset.mem_powersetCard.mp hg).2⟩
      · rintro ⟨hef, hc⟩
        exact ⟨Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_powersetCard.mpr ⟨hef, hc⟩⟩, hef⟩
    rw [e, Finset.card_powersetCard, hf3]
    rfl
  have hC3 : ∑ e ∈ bdEdges T, ((bdTris T).bipartiteAbove (fun e f => e ⊆ f) e).card =
      ∑ e ∈ bdEdges T, 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [Finset.bipartiteAbove]
    exact hbe e he
  rw [hC2, hC3, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hC1
  unfold bdEuler euler
  omega

end O280RP2

open O280RP2 in
theorem OMA.solution : type_of% @OMA.S_mo_313443.main := by
  refine ⟨fun V _ T hT => chi T hT, fun V _ T hT => ?_, ?_⟩
  · rw [chi T hT]; omega
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
