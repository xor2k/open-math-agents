import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1
open SimpleGraph.TripartiteFromTriangles

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1.H2 := by
  classical
  unfold H2
  intro c hc
  have hε : 0 < c / 9 := div_pos hc (by norm_num)
  refine ⟨27 * SimpleGraph.triangleRemovalBound (c / 9),
    mul_pos (by norm_num) (SimpleGraph.triangleRemovalBound_pos hε), 0, ?_⟩
  intro P A _ hlarge hvertices hdisjoint

  let point : ↥P ↪ (ℝ × ℝ) := Function.Embedding.subtype (fun p => p ∈ P)
  let forget := point.prodMap (point.prodMap point)
  let D : Finset (↥P × ↥P × ↥P) := Finset.univ.filter (fun t => forget t ∈ A)
  have hmem (t : ↥P × ↥P × ↥P) : t ∈ D ↔ forget t ∈ A := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmap : D.map forget = A := by
    apply Finset.ext
    intro t
    rw [Finset.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hmem s).mp hs
    · intro ht
      rcases t with ⟨a, b, d⟩
      obtain ⟨ha, hb, hd⟩ := hvertices (a, b, d) ht
      let s : ↥P × ↥P × ↥P := (⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩)
      exact ⟨s, (hmem s).mpr ht, rfl⟩
  have hcard : D.card = A.card := by
    rw [← hmap, Finset.card_map]

  have hsame (u v : ↥P × ↥P × ↥P) (hu : u ∈ D) (hv : v ∈ D)
      (h : ((forget u).1 = (forget v).1 ∧ (forget u).2.1 = (forget v).2.1) ∨
        ((forget u).1 = (forget v).1 ∧ (forget u).2.2 = (forget v).2.2) ∨
        ((forget u).2.1 = (forget v).2.1 ∧ (forget u).2.2 = (forget v).2.2)) :
      u = v := by
    apply forget.injective
    by_contra hne
    exact hdisjoint (forget u) ((hmem u).mp hu) (forget v) ((hmem v).mp hv) hne h
  letI : ExplicitDisjoint D :=
    { inj₀ := by
        intro a b d a' ha ha'
        exact congrArg Prod.fst
          (hsame (a, b, d) (a', b, d) ha ha' (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      inj₁ := by
        intro a b d b' hb hb'
        exact congrArg (fun t : ↥P × ↥P × ↥P => t.2.1)
          (hsame (a, b, d) (a, b', d) hb hb' (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      inj₂ := by
        intro a b d d' hd hd'
        exact congrArg (fun t : ↥P × ↥P × ↥P => t.2.2)
          (hsame (a, b, d) (a, b, d') hd hd' (Or.inl ⟨rfl, rfl⟩)) }

  have hdensity : (c / 9) *
      (((Fintype.card ↥P + Fintype.card ↥P + Fintype.card ↥P) ^ 2 : ℕ) : ℝ)
      ≤ (D.card : ℝ) := by
    rw [hcard]
    simp only [Fintype.card_coe, Nat.cast_pow, Nat.cast_add]
    calc
      _ = c * (P.card : ℝ) ^ 2 := by ring
      _ ≤ _ := hlarge
  have hfar : (graph D).FarFromTriangleFree (c / 9) :=
    SimpleGraph.TripartiteFromTriangles.farFromTriangleFree D hdensity
  have hcount := SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset hfar
  simp only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add, add_assoc] at hcount

  let supported (t : ↥P × ↥P × ↥P) : Prop :=
    (graph D).Adj (Sum3.in₀ t.1) (Sum3.in₁ t.2.1) ∧
    (graph D).Adj (Sum3.in₀ t.1) (Sum3.in₂ t.2.2) ∧
    (graph D).Adj (Sum3.in₁ t.2.1) (Sum3.in₂ t.2.2)
  let C := Finset.univ.filter supported
  have hC (t : ↥P × ↥P × ↥P) : t ∈ C ↔ supported t := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcliques : (graph D).cliqueFinset 3 ⊆ C.map toTriangle := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, d, htriangle, hab, had, hbd⟩ := graph_triple hxy hxz hyz
    refine Finset.mem_map.mpr ⟨(a, b, d), (hC (a, b, d)).mpr ⟨hab, had, hbd⟩, ?_⟩
    simpa only [toTriangle_apply] using htriangle.trans heq.symm
  have hle : ((graph D).cliqueFinset 3).card ≤ C.card := by
    simpa only [Finset.card_map] using Finset.card_le_card hcliques

  refine ⟨C.map forget, ?_, ?_⟩
  · rw [Finset.card_map]
    calc
      _ = SimpleGraph.triangleRemovalBound (c / 9) *
          ((P.card : ℝ) + ((P.card : ℝ) + (P.card : ℝ))) ^ 3 := by ring
      _ ≤ _ := hcount.trans (by exact_mod_cast hle)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hab, had, hbd⟩ := (hC s).mp hs
    obtain ⟨d, hd⟩ := Graph.in₀₁_iff.mp hab
    obtain ⟨b, hb⟩ := Graph.in₀₂_iff.mp had
    obtain ⟨a, ha⟩ := Graph.in₁₂_iff.mp hbd
    exact ⟨forget (s.1, s.2.1, d), (hmem _).mp hd,
      forget (s.1, b, s.2.2), (hmem _).mp hb,
      forget (a, s.2.1, s.2.2), (hmem _).mp ha,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
