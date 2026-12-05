import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R1_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1_H2_R1

namespace Erdos101TriangleRemoval

open SimpleGraph.TripartiteFromTriangles

set_option maxHeartbeats 2000000 in
lemma count {A I : Type} [Fintype A] [Fintype I]
    (u v w : I → A)
    (huv : ∀ ⦃i j⦄, u i = u j → v i = v j → i = j)
    (hvw : ∀ ⦃i j⦄, v i = v j → w i = w j → i = j)
    (hwu : ∀ ⦃i j⦄, w i = w j → u i = u j → i = j)
    (ε : ℝ) (hdense : ε * (Fintype.card A : ℝ)^2 ≤ Fintype.card I) :
    ∃ S : Finset (A × A × A),
      27 * SimpleGraph.triangleRemovalBound (ε / 9) * (Fintype.card A : ℝ)^3 ≤
        (S.card : ℝ) + Fintype.card I ∧
      Fintype.card I ≤ Fintype.card A ^ 2 ∧
      ∀ x ∈ S, ∃ i j k : I, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        u i = x.1 ∧ v i = x.2.1 ∧ v j = x.2.1 ∧ w j = x.2.2 ∧
        w k = x.2.2 ∧ u k = x.1 := by
  classical
  let e : I ↪ A × A × A :=
    ⟨fun i => (u i, v i, w i), by
      intro i j h
      exact huv (congrArg Prod.fst h) (congrArg (fun x => x.2.1) h)⟩
  let D : Finset (A × A × A) := Finset.univ.map e
  have hD (x : A × A × A) :
      x ∈ D ↔ ∃ i : I, u i = x.1 ∧ v i = x.2.1 ∧ w i = x.2.2 := by
    change x ∈ Finset.univ.map e ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, congrArg Prod.fst hi, congrArg (fun y => y.2.1) hi,
        congrArg (fun y => y.2.2) hi⟩
    · rintro ⟨i, hu, hv, hw⟩
      exact ⟨i, Finset.mem_univ i, Prod.ext hu (Prod.ext hv hw)⟩
  have hDcard : D.card = Fintype.card I := by
    change (Finset.univ.map e).card = Fintype.card I
    rw [Finset.card_map, Finset.card_univ]
  letI : ExplicitDisjoint D := by
    constructor
    · intro a b c a' h h'
      obtain ⟨i, hi₁, hi₂, hi₃⟩ := (hD (a, b, c)).1 h
      obtain ⟨j, hj₁, hj₂, hj₃⟩ := (hD (a', b, c)).1 h'
      have hij := hvw (hi₂.trans hj₂.symm) (hi₃.trans hj₃.symm)
      subst j
      exact hi₁.symm.trans hj₁
    · intro a b c b' h h'
      obtain ⟨i, hi₁, hi₂, hi₃⟩ := (hD (a, b, c)).1 h
      obtain ⟨j, hj₁, hj₂, hj₃⟩ := (hD (a, b', c)).1 h'
      have hij := hwu (hi₃.trans hj₃.symm) (hi₁.trans hj₁.symm)
      subst j
      exact hi₂.symm.trans hj₂
    · intro a b c c' h h'
      obtain ⟨i, hi₁, hi₂, hi₃⟩ := (hD (a, b, c)).1 h
      obtain ⟨j, hj₁, hj₂, hj₃⟩ := (hD (a, b, c')).1 h'
      have hij := huv (hi₁.trans hj₁.symm) (hi₂.trans hj₂.symm)
      subst j
      exact hi₃.symm.trans hj₃
  have hfar : (graph D).FarFromTriangleFree (ε / 9) := by
    refine farFromTriangleFree D ?_
    simp only [Nat.cast_pow, Nat.cast_add, hDcard]
    calc
      _ = ε * (Fintype.card A : ℝ)^2 := by ring
      _ ≤ _ := hdense
  let C := (graph D).cliqueFinset 3
  have hC : 27 * SimpleGraph.triangleRemovalBound (ε / 9) *
      (Fintype.card A : ℝ)^3 ≤ (C.card : ℝ) := by
    have hrem := SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset hfar
    simp only [Fintype.card_sum, Nat.cast_add] at hrem
    calc
      _ = SimpleGraph.triangleRemovalBound (ε / 9) *
          ((Fintype.card A : ℝ) + ((Fintype.card A : ℝ) + (Fintype.card A : ℝ)))^3 := by
            ring
      _ ≤ _ := hrem
  let B : Finset (A × A × A) := Finset.univ.filter fun x => toTriangle x ∈ C
  have hB (x : A × A × A) : x ∈ B ↔ toTriangle x ∈ C := by
    change x ∈ Finset.univ.filter (fun t => toTriangle t ∈ C) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hBC : B.map toTriangle = C := by
    apply Finset.ext
    intro s
    constructor
    · intro hs
      obtain ⟨x, hx, heq⟩ := Finset.mem_map.1 hs
      rw [← heq]
      exact (hB x).1 hx
    · intro hs
      have hs' : (graph D).IsNClique 3 s := SimpleGraph.mem_cliqueFinset_iff.1 hs
      obtain ⟨x, y, z, hxy, hxz, hyz, hsxyz⟩ := SimpleGraph.is3Clique_iff.1 hs'
      obtain ⟨a, b, c, habc, _, _, _⟩ := graph_triple hxy hxz hyz
      have heq : toTriangle (a, b, c) = s := habc.trans hsxyz.symm
      exact Finset.mem_map.2 ⟨(a, b, c), (hB (a, b, c)).2 (heq.symm ▸ hs), heq⟩
  have hDB : D ⊆ B := by
    intro x hx
    exact (hB x).2 (SimpleGraph.mem_cliqueFinset_iff.2 (toTriangle_is3Clique hx))
  have hBcard : B.card = C.card := by
    rw [← hBC, Finset.card_map]
  have hcardNat : (B \ D).card + Fintype.card I = C.card := by
    simpa only [hDcard, hBcard] using Finset.card_sdiff_add_card_eq_card hDB
  have hcard : ((B \ D).card : ℝ) + Fintype.card I = (C.card : ℝ) := by
    exact_mod_cast hcardNat
  refine ⟨B \ D, ?_, ?_, ?_⟩
  · rw [hcard]
    exact hC
  · have hpair : Function.Injective (fun i : I => (u i, v i)) := by
      intro i j h
      exact huv (congrArg Prod.fst h) (congrArg Prod.snd h)
    simpa only [Fintype.card_prod, pow_two] using
      Fintype.card_le_of_injective (fun i : I => (u i, v i)) hpair
  · intro x hx
    obtain ⟨hxB, hxD⟩ := Finset.mem_sdiff.1 hx
    have htri : (graph D).IsNClique 3
        {Sum3.in₀ x.1, Sum3.in₁ x.2.1, Sum3.in₂ x.2.2} := by
      simpa only [toTriangle_apply] using
        (SimpleGraph.mem_cliqueFinset_iff.1 ((hB x).1 hxB) :
          (graph D).IsNClique 3 (toTriangle x))
    obtain ⟨h₀₁, h₀₂, h₁₂⟩ := SimpleGraph.is3Clique_triple_iff.1 htri
    obtain ⟨p, hp, hp₁, hp₂⟩ := Graph.in₀₁_iff'.1 h₀₁
    obtain ⟨q, hq, hq₂, hq₃⟩ := Graph.in₁₂_iff'.1 h₁₂
    obtain ⟨r, hr, hr₁, hr₃⟩ := Graph.in₀₂_iff'.1 h₀₂
    obtain ⟨i, hi₁, hi₂, _⟩ := (hD p).1 hp
    obtain ⟨j, _, hj₂, hj₃⟩ := (hD q).1 hq
    obtain ⟨k, hk₁, _, hk₃⟩ := (hD r).1 hr
    have hiu := hi₁.trans hp₁
    have hiv := hi₂.trans hp₂
    have hjv := hj₂.trans hq₂
    have hjw := hj₃.trans hq₃
    have hku := hk₁.trans hr₁
    have hkw := hk₃.trans hr₃
    have hnot (l : I) (hu : u l = x.1) (hv : v l = x.2.1) (hw : w l = x.2.2) :
        False := hxD ((hD x).2 ⟨l, hu, hv, hw⟩)
    refine ⟨i, j, k, ?_, ?_, ?_, hiu, hiv, hjv, hjw, hkw, hku⟩
    · intro hij
      exact hnot i hiu hiv ((congrArg w hij).trans hjw)
    · intro hjk
      exact hnot j ((congrArg u hjk).trans hku) hjv hjw
    · intro hki
      exact hnot k hku ((congrArg v hki).trans hiv) hkw

end Erdos101TriangleRemoval

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro ε hε
  let δ : ℝ := 27 * SimpleGraph.triangleRemovalBound (ε / 9) / 2
  have hε' : 0 < ε / 9 := div_pos hε (by norm_num)
  have hδ : 0 < δ :=
    div_pos (mul_pos (by norm_num) (SimpleGraph.triangleRemovalBound_pos hε')) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / δ)
  refine ⟨δ, hδ, N, ?_⟩
  intro α β P F u v w hP hF hmem hpair
  let u' (i : ↥F) : ↥P := ⟨u i.val, (hmem i.val i.property).1⟩
  let v' (i : ↥F) : ↥P := ⟨v i.val, (hmem i.val i.property).2.1⟩
  let w' (i : ↥F) : ↥P := ⟨w i.val, (hmem i.val i.property).2.2⟩
  have huv : ∀ ⦃i j : ↥F⦄, u' i = u' j → v' i = v' j → i = j := by
    intro i j hu hv
    apply Subtype.ext
    by_contra hne
    exact (hpair i.val i.property j.val j.property hne).1
      ⟨congrArg Subtype.val hu, congrArg Subtype.val hv⟩
  have hvw : ∀ ⦃i j : ↥F⦄, v' i = v' j → w' i = w' j → i = j := by
    intro i j hv hw
    apply Subtype.ext
    by_contra hne
    exact (hpair i.val i.property j.val j.property hne).2.1
      ⟨congrArg Subtype.val hv, congrArg Subtype.val hw⟩
  have hwu : ∀ ⦃i j : ↥F⦄, w' i = w' j → u' i = u' j → i = j := by
    intro i j hw hu
    apply Subtype.ext
    by_contra hne
    exact (hpair i.val i.property j.val j.property hne).2.2
      ⟨congrArg Subtype.val hw, congrArg Subtype.val hu⟩
  obtain ⟨S, hS, hsize, hgood⟩ :=
    Erdos101TriangleRemoval.count u' v' w' huv hvw hwu ε
      (by simpa only [Fintype.card_coe] using hF)
  simp only [Fintype.card_coe] at hS hsize
  have hP' : (N : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast hP
  have hscale : 1 ≤ δ * (P.card : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).1 (hN.trans hP')
  have hsmall : (F.card : ℝ) ≤ δ * (P.card : ℝ)^3 := by
    calc
      (F.card : ℝ) ≤ (P.card : ℝ)^2 := by exact_mod_cast hsize
      _ ≤ (δ * (P.card : ℝ)) * (P.card : ℝ)^2 := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hscale (sq_nonneg (P.card : ℝ))
      _ = δ * (P.card : ℝ)^3 := by ring
  let forget : (↥P × ↥P × ↥P) ↪ (α × α × α) :=
    ⟨fun x => (x.1.val, x.2.1.val, x.2.2.val), by
      intro x y h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Prod.ext (Subtype.ext (congrArg (fun t => t.2.1) h))
          (Subtype.ext (congrArg (fun t => t.2.2) h)))⟩
  refine ⟨S.map forget, ?_, ?_⟩
  · rw [Finset.card_map]
    have hfactor : 27 * SimpleGraph.triangleRemovalBound (ε / 9) *
        (P.card : ℝ)^3 = 2 * (δ * (P.card : ℝ)^3) := by
      dsimp [δ]
      ring
    rw [hfactor] at hS
    linarith only [hS, hsmall]
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨a, b, c, hab, hbc, hca, ha₁, ha₂, hb₂, hb₃, hc₃, hc₁⟩ := hgood x hx
    exact ⟨a.val, a.property, b.val, b.property, c.val, c.property,
      fun h => hab (Subtype.ext h), fun h => hbc (Subtype.ext h),
      fun h => hca (Subtype.ext h), congrArg Subtype.val ha₁, congrArg Subtype.val ha₂,
      congrArg Subtype.val hb₂, congrArg Subtype.val hb₃, congrArg Subtype.val hc₃,
      congrArg Subtype.val hc₁⟩
