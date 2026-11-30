import OMAStatements.S_mo_330890
import Mathlib

namespace OMA.P_mo_330890
open OMA.S_mo_330890 Finset

theorem mem_mono {V : Type*} [Fintype V] (k n : ℕ) (c : Finset V → Bool) (S : Finset V) :
    S ∈ monoSets k n c ↔ S.card = n ∧ Mono k c S := by
  classical
  unfold monoSets
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

theorem supers {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (q : ℕ) :
    ((univ.powersetCard q).filter (fun T => S ⊆ T)).card ≤
      (Fintype.card V - S.card).choose (q - S.card) := by
  have h := Finset.card_le_card_of_injOn (fun T => T \ S)
    (s := (univ.powersetCard q).filter (fun T => S ⊆ T)) (t := (univ \ S).powersetCard (q - S.card)) ?_ ?_
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ _), card_univ] at h
    exact h
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, subset_univ, true_and,
      Set.mem_setOf_eq] at hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hT.2, hT.1]
  · intro T1 h1 T2 h2 he
    simp only [Finset.coe_filter, Finset.mem_powersetCard, subset_univ, true_and,
      Set.mem_setOf_eq] at h1 h2
    have := congrArg (· ∪ S) he
    simpa [Finset.sdiff_union_of_subset h1.2, Finset.sdiff_union_of_subset h2.2] using this

theorem part1 (k n R N : ℕ) (hnR : n ≤ R) (hR : RamseyAt k n R) (c : Finset (Fin N) → Bool) :
    N.choose R ≤ (monoSets k n c).card * (N - n).choose (R - n) := by
  have hex : ∀ T ∈ (univ : Finset (Fin N)).powersetCard R, ∃ S ∈ monoSets k n c, S ⊆ T := by
    intro T hT
    have hTc : T.card = R := (mem_powersetCard.mp hT).2
    let emb : Fin R ↪ Fin N := (T.orderEmbOfFin hTc).toEmbedding
    obtain ⟨s, hs, b, hb⟩ := hR (fun e => c (e.map emb))
    refine ⟨s.map emb, (mem_mono _ _ _ _).mpr ⟨by rw [card_map, hs], b, ?_⟩, ?_⟩
    · intro e he hek
      let e' := s.filter (fun x => emb x ∈ e)
      have hee : e'.map emb = e := by
        ext y
        simp only [mem_map, mem_filter, e']
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hy
          obtain ⟨x, hx, rfl⟩ := mem_map.mp (he hy)
          exact ⟨x, ⟨hx, hy⟩, rfl⟩
      have := hb e' (filter_subset _ _) (by rw [← card_map emb, hee, hek])
      simpa [hee] using this
    · intro y hy
      obtain ⟨x, _, rfl⟩ := mem_map.mp hy
      exact T.orderEmbOfFin_mem hTc x
  calc N.choose R = ((univ : Finset (Fin N)).powersetCard R).card := by simp
    _ ≤ ((monoSets k n c).biUnion
          (fun S => ((univ : Finset (Fin N)).powersetCard R).filter (fun T => S ⊆ T))).card := by
        apply card_le_card
        intro T hT
        obtain ⟨S, hS, hST⟩ := hex T hT
        exact mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨hT, hST⟩⟩
    _ ≤ ∑ S ∈ monoSets k n c,
          (((univ : Finset (Fin N)).powersetCard R).filter (fun T => S ⊆ T)).card := card_biUnion_le
    _ ≤ ∑ S ∈ monoSets k n c, (N - n).choose (R - n) := by
        apply sum_le_sum
        intro S hS
        have := supers S R
        rwa [Fintype.card_fin, ((mem_mono _ _ _ _).mp hS).1] at this
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem part2 (k n h : ℕ) (hnR : ¬ RamseyAt k n h) (m : ℕ) :
    ∃ c : Finset (Fin h × Fin m) → Bool,
      (monoSets k n c).card ≤ (h * m.choose 2) * (h * m - 2).choose (n - 2) := by
  classical
  unfold RamseyAt at hnR
  push Not at hnR
  obtain ⟨c0, hc0⟩ := hnR
  let c : Finset (Fin h × Fin m) → Bool := fun e =>
    if (e.image Prod.fst).card = e.card then c0 (e.image Prod.fst) else true
  refine ⟨c, ?_⟩
  let pr : Fin h × Finset (Fin m) → Finset (Fin h × Fin m) := fun p =>
    p.2.map ⟨Prod.mk p.1, Prod.mk_right_injective p.1⟩
  let P := (univ : Finset (Fin h)) ×ˢ ((univ : Finset (Fin m)).powersetCard 2)
  have hbad : ∀ S ∈ monoSets k n c, ∃ p ∈ P, pr p ⊆ S := by
    intro S hS
    obtain ⟨hSn, b, hb⟩ := (mem_mono _ _ _ _).mp hS
    by_contra hno
    have hinj : Set.InjOn Prod.fst (S : Set (Fin h × Fin m)) := by
      intro x hx y hy hxy
      by_contra hne
      apply hno
      have h2 : x.2 ≠ y.2 := fun h2 => hne (Prod.ext hxy h2)
      refine ⟨(x.1, {x.2, y.2}), ?_, ?_⟩
      · simp only [P, mem_product, mem_univ, true_and, mem_powersetCard, subset_univ]
        exact card_pair h2
      · intro z hz
        simp only [pr, mem_map, mem_insert, mem_singleton, Function.Embedding.coeFn_mk] at hz
        obtain ⟨w, hw | hw, rfl⟩ := hz
        · subst hw; exact hx
        · subst hw; rw [hxy]; exact hy
    apply hc0 (S.image Prod.fst) (by rw [card_image_of_injOn hinj, hSn])
    refine ⟨b, fun e' he' hek => ?_⟩
    let e := S.filter (fun x => x.1 ∈ e')
    have himg : e.image Prod.fst = e' := by
      ext a
      simp only [mem_image, mem_filter, e]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (he' ha)
        exact ⟨x, ⟨hx, ha⟩, rfl⟩
    have hecard : e.card = k := by
      rw [← hek, ← himg, card_image_of_injOn (hinj.mono (fun x hx => (mem_filter.mp hx).1))]
    have := hb e (filter_subset _ _) hecard
    simp only [c] at this
    rw [if_pos (by rw [himg, hecard, hek]), himg] at this
    exact this
  calc (monoSets k n c).card
      ≤ (P.biUnion (fun p => ((univ : Finset (Fin h × Fin m)).powersetCard n).filter
          (fun T => pr p ⊆ T))).card := by
        apply card_le_card
        intro S hS
        obtain ⟨p, hp, hpS⟩ := hbad S hS
        refine mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨?_, hpS⟩⟩
        simp only [mem_powersetCard, subset_univ, true_and]
        exact ((mem_mono _ _ _ _).mp hS).1
    _ ≤ ∑ p ∈ P, (((univ : Finset (Fin h × Fin m)).powersetCard n).filter
          (fun T => pr p ⊆ T)).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, (h * m - 2).choose (n - 2) := by
        apply sum_le_sum
        intro p hp
        have h2 : (pr p).card = 2 := by
          simp only [P, mem_product, mem_univ, true_and, mem_powersetCard, subset_univ] at hp
          simp only [pr, card_map, hp]
        have := supers (pr p) n
        rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h2] at this
    _ = _ := by
        rw [sum_const, smul_eq_mul]
        simp [P, card_product, card_powersetCard]

end OMA.P_mo_330890

open OMA.P_mo_330890 in
theorem OMA.solution : type_of% @OMA.S_mo_330890.main := by
  intro k n _ _
  exact ⟨fun R N hnR _ hR c => part1 k n R N hnR hR c, fun h hnR m => part2 k n h hnR m⟩
