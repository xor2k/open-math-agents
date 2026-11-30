import OMAStatements.S_mo_162178
import Mathlib

namespace OMA.S_mo_162178.Aux
open OMA.S_mo_162178 Set
open scoped Classical

lemma hull_insert_eq {d} (B : Finset (Space d)) (hB : B.Nonempty) (x : Space d) :
    hull (insert x B) = convexJoin ℝ {x} (convexHull ℝ (B : Set (Space d))) := by
  unfold hull
  rw [Finset.coe_insert]
  exact convexHull_insert (by simpa using hB)

lemma not_mem_hull_insert {d} (B : Finset (Space d)) (hB : B.Nonempty) (x y : Space d)
    (hxB : x ∉ hull B) (hy : y ∈ hull (insert x B)) (hxy : x ≠ y) :
    x ∉ hull (insert y B) := by
  intro hx
  rw [hull_insert_eq B hB] at hx hy
  obtain ⟨p1, hp1, b', hb', hx'⟩ := mem_convexJoin.1 hx
  obtain ⟨p2, hp2, b, hb, hy'⟩ := mem_convexJoin.1 hy
  rw [mem_singleton_iff] at hp1 hp2
  rw [hp1] at hx'
  rw [hp2] at hy'
  obtain ⟨a, c, ha, hc, hac, hxe⟩ := hx'
  obtain ⟨a', c', ha', hc', hac', hye⟩ := hy'
  -- hxe : a • y + c • b' = x ; hye : a' • x + c' • b = y
  have key : (1 - a * a') • x = (a * c') • b + c • b' := by
    linear_combination (norm := module) (-1 : ℝ) • hxe - a • hye
  by_cases ht : 1 - a * a' = 0
  · have h1 : a = 1 := by nlinarith
    have h2 : a' = 1 := by nlinarith
    have : c = 0 := by linarith
    have : c' = 0 := by linarith
    apply hxy
    subst_vars
    simpa using hxe.symm
  · have hpos : 0 < 1 - a * a' := by
      have : a * a' ≤ 1 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (Ne.symm ht)
    apply hxB
    have hconv := convex_convexHull ℝ (B : Set (Space d))
    have hx2 : x = ((a * c') / (1 - a * a')) • b + (c / (1 - a * a')) • b' := by
      have : x = (1 - a * a')⁻¹ • ((1 - a * a') • x) := by
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [this, key, smul_add, smul_smul, smul_smul]
      simp only [div_eq_inv_mul]
    rw [hx2]
    refine hconv hb hb' (by positivity) (by positivity) ?_
    field_simp
    nlinarith

lemma span_hull {d} (B : Finset (Space d)) : affineSpan ℝ (hull B : Set (Space d)) = spanPts B := by
  unfold hull spanPts
  exact affineSpan_convexHull _

lemma contained_hull {d} {S B : Finset (Space d)} (h : fullClosed S B)
    (hint : ∀ x ∈ S, integral x) : contained S (hull B) := by
  refine ⟨convexHull_mono (by exact_mod_cast h.1), ?_, B, fun v hv => hint v (h.1 hv), rfl⟩
  rw [span_hull]; exact h.2.2

lemma nonempty_of_ne {d} {S B : Finset (Space d)} (h : fullClosed S B) (hne : B ≠ S) :
    B.Nonempty := by
  by_contra hB
  rw [Finset.not_nonempty_iff_eq_empty] at hB
  apply hne
  have h2 := h.2.2
  rw [hB] at h2
  have : spanPts S = ⊥ := by rw [← h2]; simp [spanPts]
  unfold spanPts at this
  rw [affineSpan_eq_bot] at this
  have : S = ∅ := by exact_mod_cast this
  rw [hB, this]

lemma ex_insert {d} {S B : Finset (Space d)} (h : fullClosed S B) (hne : B ≠ S) :
    ∃ x ∈ S \ B, fullClosed S (insert x B) := by
  have hBne := nonempty_of_ne h hne
  have hsdiff : (S \ B).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.Subset.antisymm h.1 hsub)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (S \ B)
    (fun x => (S.filter (fun z => z ∈ hull (insert x B))).card) hsdiff
  have hxS := Finset.mem_sdiff.1 hx
  have hsubS : insert x B ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hxS.1
    · exact h.1 hz
  refine ⟨x, hx, hsubS, ?_, ?_⟩
  · intro y hyS hy
    by_contra hyn
    have hyB : y ∉ B := fun hh => hyn (Finset.mem_insert_of_mem hh)
    have hxy : x ≠ y := fun hh => hyn (by rw [← hh]; exact Finset.mem_insert_self _ _)
    have hxB : x ∉ hull B := fun hh => hxS.2 (h.2.1 x hxS.1 hh)
    have hnx := not_mem_hull_insert B hBne x y hxB hy hxy
    have hmin' := hmin y (Finset.mem_sdiff.2 ⟨hyS, hyB⟩)
    have hsub : hull (insert y B) ⊆ hull (insert x B) := by
      unfold hull
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro z hz
      rcases Finset.mem_insert.1 (by exact_mod_cast hz : z ∈ insert y B) with rfl | hz
      · exact hy
      · exact subset_convexHull ℝ _ (by exact_mod_cast Finset.mem_insert_of_mem hz)
    have hlt : (S.filter (fun z => z ∈ hull (insert y B))).card <
        (S.filter (fun z => z ∈ hull (insert x B))).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, by simp only [Finset.mem_filter]; exact ⟨hxS.1, subset_convexHull ℝ _ (by simp)⟩,
          by simp only [Finset.mem_filter, not_and]; intro _; exact hnx⟩
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hsub hz.2⟩
    omega
  · apply le_antisymm
    · unfold spanPts
      exact affineSpan_mono ℝ (by exact_mod_cast hsubS)
    · rw [← h.2.2]
      unfold spanPts
      exact affineSpan_mono ℝ (by exact_mod_cast Finset.subset_insert x B)

end OMA.S_mo_162178.Aux

open OMA.S_mo_162178 OMA.S_mo_162178.Aux Set
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_162178.main := by
  intro d S hS
  have hint : ∀ x ∈ S, integral x := fun x hx => ((hS x).1 hx).1
  refine ⟨?_, ?_⟩
  · let f : {B // fullClosed S B} → {K // contained S K} :=
      fun B => ⟨hull B.1, contained_hull B.2 hint⟩
    have hinj : Function.Injective f := by
      intro B B' hBB
      have h : hull B.1 = hull B'.1 := congrArg Subtype.val hBB
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        exact B'.2.2.1 x (B.2.1 hx) (h ▸ subset_convexHull ℝ _ (by exact_mod_cast hx))
      · intro hx
        exact B.2.2.1 x (B'.2.1 hx) (h ▸ subset_convexHull ℝ _ (by exact_mod_cast hx))
    have hsurj : Function.Surjective f := by
      rintro ⟨K, hKS, hspan, V, hV, hKV⟩
      have hVK : ∀ v ∈ V, v ∈ K := fun v hv => hKV ▸ subset_convexHull ℝ _ (by exact_mod_cast hv)
      have hVS : ∀ v ∈ V, v ∈ S := fun v hv => (hS v).2 ⟨hV v hv, hKS (hVK v hv)⟩
      have hconv : Convex ℝ K := hKV ▸ convex_convexHull ℝ _
      have hh : hull (S.filter (fun x => x ∈ K)) = K := by
        apply Set.Subset.antisymm
        · unfold hull
          apply convexHull_min _ hconv
          intro z hz
          exact (Finset.mem_filter.1 (by exact_mod_cast hz)).2
        · intro z hz
          have hz' : z ∈ hull V := by rw [← hKV]; exact hz
          unfold hull at hz' ⊢
          refine convexHull_mono ?_ hz'
          intro v hv
          have hv' : v ∈ V := by exact_mod_cast hv
          exact_mod_cast Finset.mem_filter.2 ⟨hVS v hv', hVK v hv'⟩
      have hfc : fullClosed S (S.filter (fun x => x ∈ K)) := by
        refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
        · intro x hxS hx
          exact Finset.mem_filter.2 ⟨hxS, hh ▸ hx⟩
        · rw [← span_hull, hh]; exact hspan
      exact ⟨⟨_, hfc⟩, Subtype.ext hh⟩
    exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun B => rfl⟩
  · have hex : ∀ B : {B // fullClosed S B}, B.val ≠ S →
        ∃ x ∈ S \ B.val, fullClosed S (insert x B.val) := fun B hB => ex_insert B.2 hB
    let parent : {B // fullClosed S B} → {B // fullClosed S B} := fun B =>
      if hB : B.val = S then B else
        ⟨insert (Classical.choose (hex B hB)) B.val, (Classical.choose_spec (hex B hB)).2⟩
    refine ⟨parent, ?_, ?_, ?_⟩
    · intro B hB
      simp [parent, hB]
    · intro B hB
      refine ⟨Classical.choose (hex B hB), (Classical.choose_spec (hex B hB)).1, ?_⟩
      simp [parent, hB]
    · have hcard : ∀ B : {B // fullClosed S B}, B.val ≠ S →
          (parent B).val.card = B.val.card + 1 := by
        intro B hB
        have hx := (Classical.choose_spec (hex B hB)).1
        simp only [parent, hB, dif_neg, not_false_eq_true]
        exact Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hx).2
      have : ∀ k : ℕ, ∀ B : {B // fullClosed S B}, S.card - B.val.card = k →
          (parent^[k] B).val = S := by
        intro k
        induction k with
        | zero =>
          intro B hB
          show B.val = S
          exact Finset.eq_of_subset_of_card_le B.2.1 (by
            have := Finset.card_le_card B.2.1
            omega)
        | succ k ih =>
          intro B hB
          have hne : B.val ≠ S := by
            intro h; rw [h] at hB; omega
          rw [Function.iterate_succ_apply]
          apply ih
          have h1 := hcard B hne
          have h2 := Finset.card_le_card B.2.1
          omega
      intro B
      exact this _ B rfl
