import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1
open EuclideanGeometry

namespace OMA.Erdos101CutProof

lemma interpolation_mem {a d p : ℝ²} {s : ℝ}
    (h : p = (1 - s) • a + s • d) :
    p ∈ affineSpan ℝ ({a, d} : Set ℝ²) := by
  rw [h, ← AffineMap.lineMap_apply_module a d s]
  exact AffineMap.lineMap_mem_affineSpan_pair s a d

lemma determinant_eq_zero {x y a b c : ℝ²}
    (ha : a ∈ affineSpan ℝ ({x, y} : Set ℝ²))
    (hb : b ∈ affineSpan ℝ ({x, y} : Set ℝ²))
    (hc : c ∈ affineSpan ℝ ({x, y} : Set ℝ²)) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  obtain ⟨ra, hra⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨rb, hrb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  obtain ⟨rc, hrc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  rw [← hra, ← hrb, ← hrc]
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cut_order {u v x y s r t : ℝ}
    (hs : 0 < s) (hsr : s < r) (hr : r < 1)
    (hx : x = (1 - s) * u + s * v)
    (hy : y = (1 - r) * u + r * v)
    (hcut : min x y < t ∧ t < max x y) :
    (u < t ∧ x < t ∧ t < y ∧ t < v) ∨
    (v < t ∧ y < t ∧ t < x ∧ t < u) := by
  by_cases huv : u ≤ v
  · have hdiff : 0 ≤ v - u := sub_nonneg.mpr huv
    have hux : u ≤ x := by
      nlinarith only [hx, mul_nonneg hs.le hdiff]
    have hxy : x ≤ y := by
      nlinarith only [hx, hy, mul_nonneg (sub_nonneg.mpr hsr.le) hdiff]
    have hyv : y ≤ v := by
      nlinarith only [hy, mul_nonneg (sub_nonneg.mpr hr.le) hdiff]
    rw [min_eq_left hxy, max_eq_right hxy] at hcut
    exact Or.inl ⟨hux.trans_lt hcut.1, hcut.1, hcut.2, hcut.2.trans_le hyv⟩
  · have hdiff : 0 ≤ u - v := sub_nonneg.mpr (le_of_not_ge huv)
    have hxu : x ≤ u := by
      nlinarith only [hx, mul_nonneg hs.le hdiff]
    have hyx : y ≤ x := by
      nlinarith only [hx, hy, mul_nonneg (sub_nonneg.mpr hsr.le) hdiff]
    have hvy : v ≤ y := by
      nlinarith only [hy, mul_nonneg (sub_nonneg.mpr hr.le) hdiff]
    rw [min_eq_right hyx, max_eq_left hyx] at hcut
    exact Or.inr ⟨hvy.trans_lt hcut.1, hcut.1, hcut.2, hcut.2.trans_le hxu⟩

end OMA.Erdos101CutProof

open OMA.Erdos101CutProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1.H2 := by
  classical
  delta H2
  intro S Q sec χ hfive hquad huniq f t
  let vertices (q : ℝ² × ℝ² × ℝ² × ℝ²) : Finset ℝ² :=
    {q.1, q.2.1, q.2.2.1, q.2.2.2}
  let support (q : ℝ² × ℝ² × ℝ² × ℝ²) : AffineSubspace ℝ ℝ² :=
    affineSpan ℝ ({q.1, q.2.2.2} : Set ℝ²)
  let onLine (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
    S.filter (fun p => p ∈ L)
  have onLine_mem {p : ℝ²} {L : AffineSubspace ℝ ℝ²} :
      p ∈ onLine L ↔ p ∈ S ∧ p ∈ L := by
    exact Finset.mem_filter

  have card_onLine {x y : ℝ²} :
      (onLine (affineSpan ℝ ({x, y} : Set ℝ²))).card ≤ 4 := by
    by_contra hn
    have hlarge : 5 ≤ (onLine (affineSpan ℝ ({x, y} : Set ℝ²))).card := by
      omega
    obtain ⟨G, hG, hGcard⟩ := Finset.exists_subset_card_eq hlarge
    have hGS : G ⊆ S := by
      intro p hp
      exact (onLine_mem.mp (hG hp)).1
    have hGL : ∀ p ∈ G, p ∈ affineSpan ℝ ({x, y} : Set ℝ²) := by
      intro p hp
      exact (onLine_mem.mp (hG hp)).2
    exact hfive G hGS hGcard (fun a ha b hb c hc =>
      determinant_eq_zero (hGL a ha) (hGL b hb) (hGL c hc))

  have vertices_spec (q : ℝ² × ℝ² × ℝ² × ℝ²) (hq : q ∈ Q) :
      (vertices q).card = 4 ∧ vertices q = onLine (support q) := by
    obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
      s, r, hs, hsr, hr, hbs, hcr⟩ := hquad q hq
    have hcard : (vertices q).card = 4 := by
      simp [vertices, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
    have hsub : vertices q ⊆ onLine (support q) := by
      intro p hp
      change p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact onLine_mem.mpr ⟨ha, left_mem_affineSpan_pair ℝ _ _⟩
      · exact onLine_mem.mpr ⟨hb, interpolation_mem hbs⟩
      · exact onLine_mem.mpr ⟨hc, interpolation_mem hcr⟩
      · exact onLine_mem.mpr ⟨hd, right_mem_affineSpan_pair ℝ _ _⟩
    refine ⟨hcard, Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [hcard]
    exact card_onLine (x := q.1) (y := q.2.2.2)

  have sec_mem {T : Finset ℝ²} {a b : ℝ²}
      (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
      affineSpan ℝ ({a, b} : Set ℝ²) ∈ sec T := by
    unfold sec
    exact Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩

  apply Finset.card_le_card_of_injOn support
  · intro q hq
    have hqcut := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
      s, r, hs, hsr, hr, hbs, hcr⟩ := hquad q hqcut.1
    have hfb : f q.2.1 = (1 - s) * f q.1 + s * f q.2.2.2 := by
      simpa only [map_add, map_smul, smul_eq_mul] using congrArg (fun p : ℝ² => f p) hbs
    have hfc : f q.2.2.1 = (1 - r) * f q.1 + r * f q.2.2.2 := by
      simpa only [map_add, map_smul, smul_eq_mul] using congrArg (fun p : ℝ² => f p) hcr
    have haL : q.1 ∈ support q := left_mem_affineSpan_pair ℝ _ _
    have hbL : q.2.1 ∈ support q := interpolation_mem hbs
    have hcL : q.2.2.1 ∈ support q := interpolation_mem hcr
    have hdL : q.2.2.2 ∈ support q := right_mem_affineSpan_pair ℝ _ _
    have pair_mem {T : Finset ℝ²} {a b : ℝ²}
        (haT : a ∈ T) (hbT : b ∈ T)
        (haL : a ∈ support q) (hbL : b ∈ support q) (hne : a ≠ b) :
        support q ∈ sec T := by
      have he : affineSpan ℝ ({a, b} : Set ℝ²) = support q :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hne
      rw [← he]
      exact sec_mem haT hbT hne
    apply Finset.mem_coe.mpr
    apply Finset.mem_inter.mpr
    rcases cut_order hs hsr hr hfb hfc hqcut.2 with
      ⟨hat, hbt, htc, htd⟩ | ⟨hdt, hct, htb, hta⟩
    · exact
        ⟨pair_mem (Finset.mem_filter.mpr ⟨ha, hat⟩) (Finset.mem_filter.mpr ⟨hb, hbt⟩)
            haL hbL hab,
          pair_mem (Finset.mem_filter.mpr ⟨hc, htc⟩) (Finset.mem_filter.mpr ⟨hd, htd⟩)
            hcL hdL hcd⟩
    · exact
        ⟨pair_mem (Finset.mem_filter.mpr ⟨hc, hct⟩) (Finset.mem_filter.mpr ⟨hd, hdt⟩)
            hcL hdL hcd,
          pair_mem (Finset.mem_filter.mpr ⟨ha, hta⟩) (Finset.mem_filter.mpr ⟨hb, htb⟩)
            haL hbL hab⟩
  · intro q hq r hr hqr
    have hqQ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
    have hrQ := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1
    obtain ⟨hqcard, hqline⟩ := vertices_spec q hqQ
    have hrline := (vertices_spec r hrQ).2
    have hsame : vertices q = vertices r :=
      hqline.trans ((congrArg onLine hqr).trans hrline.symm)
    apply huniq q hqQ r hrQ
    change 2 ≤ (vertices q ∩ vertices r).card
    simpa only [← hsame, Finset.inter_self, hqcard] using (show (2 : ℕ) ≤ 4 by omega)
