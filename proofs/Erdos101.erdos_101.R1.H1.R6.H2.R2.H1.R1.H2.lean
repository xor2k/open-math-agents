import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1
open EuclideanGeometry Finset

namespace OMA.Erdos101Chart

lemma lift_mem_span {x y z : ℝ²} :
    z ∈ line[ℝ,x,y] ↔
      ((1,z) : ℝ × ℝ²) ∈ Submodule.span ℝ ({(1,x), (1,y)} : Set (ℝ × ℝ²)) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, Submodule.mem_span_pair]
  simp only [AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨1 - r, r, Prod.ext ?_ ?_⟩
    · change (1 - r) * 1 + r * 1 = (1 : ℝ)
      ring
    · exact hr
  · rintro ⟨a, b, hab⟩
    have hsum := congrArg Prod.fst hab
    change a * 1 + b * 1 = (1 : ℝ) at hsum
    have ha : 1 - b = a := by linarith
    refine ⟨b, ?_⟩
    rw [ha]
    exact congrArg Prod.snd hab

lemma normalized (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {x : ℝ²}
    (hx : (φ (1,x)).1 ≠ 0) :
    φ (1,x) = (φ (1,x)).1 • ((1, (φ (1,x)).1⁻¹ • (φ (1,x)).2) : ℝ × ℝ²) := by
  apply Prod.ext
  · change (φ (1,x)).1 = (φ (1,x)).1 * 1
    exact (mul_one _).symm
  · change (φ (1,x)).2 = (φ (1,x)).1 • ((φ (1,x)).1⁻¹ • (φ (1,x)).2)
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]

lemma chart_injective (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {x y : ℝ²}
    (hx : (φ (1,x)).1 ≠ 0) (hy : (φ (1,y)).1 ≠ 0) :
    let f (z : ℝ²) := (φ (1,z)).1⁻¹ • (φ (1,z)).2
    f x = f y → x = y := by
  intro f hxy
  let r : ℝ := (φ (1,x)).1 * (φ (1,y)).1⁻¹
  have hr : r * (φ (1,y)).1 = (φ (1,x)).1 := by
    change (φ (1,x)).1 * (φ (1,y)).1⁻¹ * (φ (1,y)).1 = _
    rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]
  have he : φ (1,x) = r • φ (1,y) := calc
    φ (1,x) = (φ (1,x)).1 • ((1,f x) : ℝ × ℝ²) := normalized φ hx
    _ = (φ (1,x)).1 • ((1,f y) : ℝ × ℝ²) := by rw [hxy]
    _ = r • ((φ (1,y)).1 • ((1,f y) : ℝ × ℝ²)) := by rw [smul_smul, hr]
    _ = r • φ (1,y) := congrArg (fun w : ℝ × ℝ² => r • w) (normalized φ hy).symm
  have hlift : ((1,x) : ℝ × ℝ²) = r • ((1,y) : ℝ × ℝ²) :=
    φ.injective (by simpa only [map_smul] using he)
  have hrone := congrArg Prod.fst hlift
  change (1 : ℝ) = r * 1 at hrone
  rw [mul_one] at hrone
  rw [← hrone, one_smul] at hlift
  exact congrArg Prod.snd hlift

lemma pair_span_le {u v : ℝ × ℝ²} {W : Submodule ℝ (ℝ × ℝ²)}
    (hu : u ∈ W) (hv : v ∈ W) :
    Submodule.span ℝ ({u,v} : Set (ℝ × ℝ²)) ≤ W := by
  rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hu, hv⟩

lemma chart_line (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {x y z : ℝ²}
    (hx : (φ (1,x)).1 ≠ 0) (hy : (φ (1,y)).1 ≠ 0) (hz : (φ (1,z)).1 ≠ 0) :
    let f (w : ℝ²) := (φ (1,w)).1⁻¹ • (φ (1,w)).2
    z ∈ line[ℝ,x,y] ↔ f z ∈ line[ℝ,f x,f y] := by
  intro f
  simp only [lift_mem_span]
  let P := Submodule.span ℝ ({(1,x), (1,y)} : Set (ℝ × ℝ²))
  let Q := Submodule.span ℝ ({(1,f x), (1,f y)} : Set (ℝ × ℝ²))
  change ((1,z) : ℝ × ℝ²) ∈ P ↔ ((1,f z) : ℝ × ℝ²) ∈ Q
  have hn (w : ℝ²) (hw : (φ (1,w)).1 ≠ 0) (W : Submodule ℝ (ℝ × ℝ²)) :
      φ (1,w) ∈ W ↔ ((1,f w) : ℝ × ℝ²) ∈ W := by
    have he : φ (1,w) = (φ (1,w)).1 • ((1,f w) : ℝ × ℝ²) := normalized φ hw
    rw [he]
    constructor
    · intro h
      have h' := W.smul_mem (φ (1,w)).1⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ hw, one_smul] at h'
    · exact W.smul_mem (φ (1,w)).1
  have hmap : P.map φ.toLinearMap = Q := by
    change (Submodule.span ℝ ({(1,x), (1,y)} : Set (ℝ × ℝ²))).map φ.toLinearMap = Q
    rw [Submodule.map_span, Set.image_pair]
    change Submodule.span ℝ ({φ (1,x), φ (1,y)} : Set (ℝ × ℝ²)) = Q
    apply le_antisymm
    · apply pair_span_le
      · exact (hn x hx Q).2 (Submodule.subset_span (by simp))
      · exact (hn y hy Q).2 (Submodule.subset_span (by simp))
    · change Submodule.span ℝ ({(1,f x), (1,f y)} : Set (ℝ × ℝ²)) ≤ _
      apply pair_span_le
      · exact (hn x hx _).1 (Submodule.subset_span (by simp))
      · exact (hn y hy _).1 (Submodule.subset_span (by simp))
  constructor
  · intro h
    apply (hn z hz Q).1
    rw [← hmap]
    exact Submodule.mem_map.2 ⟨_, h, rfl⟩
  · intro h
    have hm : φ (1,z) ∈ P.map φ.toLinearMap := by
      rw [hmap]
      exact (hn z hz Q).2 h
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.1 hm
    have hwz : w = ((1,z) : ℝ × ℝ²) := φ.injective he
    exact hwz ▸ hw

lemma collinear_on_line {X : Set ℝ²} {x y : ℝ²}
    (h : ∀ z ∈ X, z ∈ line[ℝ,x,y]) : Collinear ℝ X := by
  apply (collinear_iff_exists_forall_eq_smul_vadd X).2
  refine ⟨x, y -ᵥ x, ?_⟩
  intro z hz
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h z hz)
  exact ⟨r, by simpa only [AffineMap.lineMap_apply] using hr.symm⟩

lemma zero_on_line (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) {x y z : ℝ²}
    (hx : (φ (1,x)).1 = 0) (hy : (φ (1,y)).1 = 0) (hz : z ∈ line[ℝ,x,y]) :
    (φ (1,z)).1 = 0 := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (lift_mem_span.mp hz)
  have he := congrArg (fun w : ℝ × ℝ² => (φ w).1) hab
  simp only [map_add, map_smul] at he
  change a * (φ (1,x)).1 + b * (φ (1,y)).1 = (φ (1,z)).1 at he
  simpa [hx, hy] using he.symm

lemma collinear_zero (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) :
    Collinear ℝ {x : ℝ² | (φ (1,x)).1 = 0} := by
  let X : Set ℝ² := {x | (φ (1,x)).1 = 0}
  change Collinear ℝ X
  rcases Set.eq_empty_or_nonempty X with hX | ⟨p,hp⟩
  · rw [hX]
    exact collinear_empty ℝ ℝ²
  have hp0 : (φ (1,p)).1 = 0 := hp
  let ℓ : ℝ² →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ²).comp (φ.toLinearMap.comp (LinearMap.inr ℝ ℝ ℝ²))
  have hℓ : ℓ ≠ 0 := by
    intro he
    obtain ⟨⟨r,v⟩, hv⟩ := φ.surjective ((1,0) : ℝ × ℝ²)
    have hsplit : ((r,v) : ℝ × ℝ²) = r • ((1,p) : ℝ × ℝ²) + (0,v - r • p) := by
      apply Prod.ext
      · change r = r * 1 + 0
        ring
      · change v = r • p + (v - r • p)
        abel
    have hv' := congrArg Prod.fst hv
    change (φ (r,v)).1 = 1 at hv'
    rw [hsplit, map_add, map_smul] at hv'
    change r * (φ (1,p)).1 + ℓ (v - r • p) = 1 at hv'
    simp [hp0, he] at hv'
  have hrange : 1 ≤ Module.finrank ℝ ℓ.range :=
    Submodule.one_le_finrank_iff.mpr (fun he => hℓ (LinearMap.range_eq_bot.mp he))
  have hrank := ℓ.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hrank
  have hker : vectorSpan ℝ X ≤ ℓ.ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    have hx0 : (φ (1,x)).1 = 0 := hx
    have hd : ((1,x) : ℝ × ℝ²) - (1,p) = (0,x - p) :=
      Prod.ext (sub_self (1 : ℝ)) rfl
    have he := congrArg (fun w : ℝ × ℝ² => (φ w).1) hd
    rw [map_sub] at he
    change (φ (1,x)).1 - (φ (1,p)).1 = ℓ (x - p) at he
    apply LinearMap.mem_ker.mpr
    change ℓ (x - p) = 0
    rw [← he, hx0, hp0, sub_self]
  apply collinear_iff_finrank_le_one.mpr
  exact (Submodule.finrank_mono hker).trans (by omega)

lemma line_data {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ linesWithPointsFor 4 S ↔
      (∃ x ∈ S, ∃ y ∈ S, ∃ (_ : x ≠ y), line[ℝ,x,y] = L) ∧
        ((L : Set ℝ²) ∩ S).ncard = 4 := by
  first
  | rfl
  | simp only [linesWithPointsFor, Set.mem_setOf_eq, exists_prop]

lemma eq_determined_line {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
    line[ℝ,p,q] = L := by
  obtain ⟨x,hx,y,hy,hxy,hLxy⟩ := (line_data.mp hL).1
  rw [← hLxy] at hp hq ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma card_partition {α : Type*} (T : Finset α) (P : α → Prop)
    [DecidablePred P] [DecidablePred (fun x => ¬ P x)] :
    (T.filter P).card + (T.filter (fun x => ¬ P x)).card = T.card := by
  classical
  have hd : Disjoint (T.filter P) (T.filter (fun x => ¬ P x)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hu : T.filter P ∪ T.filter (fun x => ¬ P x) = T := by
    ext x
    by_cases h : P x <;> simp [h]
  rw [← Finset.card_union_of_disjoint hd, hu]

end OMA.Erdos101Chart

open OMA.Erdos101Chart

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1.H2 := by
  classical
  intro S φ hS f keep U
  let a (x : ℝ²) := (φ (1,x)).1
  let lost (T : Finset ℝ²) := T.filter (fun x => ¬ (a x ≠ 0))
  let Z := lost S
  have hkeep {T : Finset ℝ²} {x : ℝ²} : x ∈ keep T ↔ x ∈ T ∧ a x ≠ 0 := by
    exact Finset.mem_filter
  have hlost {T : Finset ℝ²} {x : ℝ²} : x ∈ lost T ↔ x ∈ T ∧ a x = 0 := by
    change x ∈ T.filter (fun y => ¬ (a y ≠ 0)) ↔ _
    simp only [Finset.mem_filter, not_not]
  have hu {x : ℝ²} : x ∈ U ↔ ∃ y ∈ keep S, f y = x := by
    exact Finset.mem_image
  have hinj {x y : ℝ²} (hx : a x ≠ 0) (hy : a y ≠ 0) (he : f x = f y) : x = y :=
    chart_injective φ hx hy he
  have hcard (T : Finset ℝ²) : ((keep T).image f).card = (keep T).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact hinj (hkeep.mp hx).2 (hkeep.mp hy).2 he
  have hZ : Z.card ≤ 4 := by
    by_contra hn
    obtain ⟨V,hV,hVc⟩ :=
      Finset.exists_subset_card_eq (s := Z) (n := 5) (by omega)
    have hVS : (V : Set ℝ²) ⊆ (S : Set ℝ²) :=
      fun _ hx => (hlost.mp (hV hx)).1
    have hV0 : (V : Set ℝ²) ⊆ {x : ℝ² | (φ (1,x)).1 = 0} :=
      fun _ hx => (hlost.mp (hV hx)).2
    exact hS (V : Set ℝ²) hVS V.finite_toSet (by simpa using hVc)
      ((collinear_zero φ).subset hV0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((keep S).image f).card ≤ S.card
    rw [hcard S]
    exact Finset.card_le_card (fun _ hx => (hkeep.mp hx).1)
  · intro X hX hXfin hXcard hXcol
    let Y : Set ℝ² := {x | x ∈ keep S ∧ f x ∈ X}
    have hYK : Y ⊆ (keep S : Set ℝ²) := fun _ hx => hx.1
    have hYfin : Y.Finite := (keep S).finite_toSet.subset hYK
    have hYS : Y ⊆ (S : Set ℝ²) := fun _ hx => (hkeep.mp (hYK hx)).1
    have hYinj : Set.InjOn f Y := by
      intro x hx y hy he
      exact hinj (hkeep.mp (hYK hx)).2 (hkeep.mp (hYK hy)).2 he
    have hYX : f '' Y = X := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx.2
      · intro hz
        obtain ⟨x,hx,hfx⟩ := hu.mp (hX hz)
        exact ⟨x, ⟨hx, hfx.symm ▸ hz⟩, hfx⟩
    have hYcard : Y.ncard = 5 := by
      rw [← hYinj.ncard_image, hYX, hXcard]
    obtain ⟨x,hx,y,hy,hxy⟩ := (Set.one_lt_ncard hYfin).mp (by omega)
    apply hS Y hYS hYfin hYcard
    apply collinear_on_line (x := x) (y := y)
    intro z hz
    have hz' : f z ∈ line[ℝ,f x,f y] :=
      hXcol.mem_affineSpan_of_mem_of_ne hx.2 hy.2 hz.2 (fun he => hxy (hYinj hx hy he))
    exact (chart_line φ (hkeep.mp (hYK hx)).2 (hkeep.mp (hYK hy)).2
      (hkeep.mp (hYK hz)).2).2 hz'
  · intro T hTS
    have hsub : lost T ⊆ Z := fun _ hx =>
      hlost.mpr ⟨hTS (hlost.mp hx).1, (hlost.mp hx).2⟩
    have hle := (Finset.card_le_card hsub).trans hZ
    have hsum : (keep T).card + (lost T).card = T.card :=
      card_partition T (fun x => a x ≠ 0)
    rw [hcard T]
    omega
  · intro p hp A hA
    have hp0 : a p ≠ 0 := (hkeep.mp hp).2
    let good (L : AffineSubspace ℝ ℝ²) := ∀ x ∈ Z, x ∉ L
    let G := A.filter good
    let E := A.filter (fun L => ¬ good L)
    have hsum : G.card + E.card = A.card := card_partition A good
    have hE : E.card ≤ Z.card := by
      have hw (L : ↥E) : ∃ x ∈ Z, x ∈ L.val := by
        have hn : ¬ good L.val := (Finset.mem_filter.mp L.property).2
        by_contra he
        exact hn (fun x hx hxL => he ⟨x,hx,hxL⟩)
      let w (L : ↥E) : ↥Z :=
        ⟨Classical.choose (hw L), (Classical.choose_spec (hw L)).1⟩
      apply Finset.card_le_card_of_injective (f := w)
      intro L M he
      apply Subtype.ext
      have hLM : (w L).val = (w M).val := congrArg Subtype.val he
      have hxL : (w L).val ∈ L.val := (Classical.choose_spec (hw L)).2
      have hxM : (w L).val ∈ M.val := by
        rw [hLM]
        exact (Classical.choose_spec (hw M)).2
      have hx0 : a (w L).val = 0 := (hlost.mp (w L).property).2
      have hne : p ≠ (w L).val := fun h => hp0 (h.symm ▸ hx0)
      have hL := hA L.val (Finset.mem_filter.mp L.property).1
      have hM := hA M.val (Finset.mem_filter.mp M.property).1
      exact (eq_determined_line hL.2 hL.1 hxL hne).symm.trans
        (eq_determined_line hM.2 hM.1 hxM hne)
    have hG (L : ↥G) : p ∈ L.val ∧ L.val ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      hA L.val (Finset.mem_filter.mp L.property).1
    have hGkeep (L : ↥G) {x : ℝ²} (hx : x ∈ S) (hxL : x ∈ L.val) : a x ≠ 0 := by
      have hg : good L.val := (Finset.mem_filter.mp L.property).2
      exact fun he => hg x (hlost.mpr ⟨hx,he⟩) hxL
    have hqex (L : ↥G) : ∃ q ∈ S, q ∈ L.val ∧ p ≠ q := by
      obtain ⟨x,hx,y,hy,hxy,he⟩ := (line_data.mp (hG L).2).1
      by_cases hpx : p = x
      · refine ⟨y,hy,?_,fun hpy => hxy (hpx.symm.trans hpy)⟩
        rw [← he]
        exact right_mem_affineSpan_pair ℝ x y
      · refine ⟨x,hx,?_,hpx⟩
        rw [← he]
        exact left_mem_affineSpan_pair ℝ x y
    let q (L : ↥G) := Classical.choose (hqex L)
    have hq (L : ↥G) : q L ∈ S ∧ q L ∈ L.val ∧ p ≠ q L :=
      Classical.choose_spec (hqex L)
    have hq0 (L : ↥G) : a (q L) ≠ 0 := hGkeep L (hq L).1 (hq L).2.1
    have hline (L : ↥G) : line[ℝ,p,q L] = L.val :=
      eq_determined_line (hG L).2 (hG L).1 (hq L).2.1 (hq L).2.2
    let g (L : ↥G) := line[ℝ,f p,f (q L)]
    have hgline (L : ↥G) {x : ℝ²} (hx0 : a x ≠ 0) :
        x ∈ L.val ↔ f x ∈ g L := by
      change x ∈ L.val ↔ f x ∈ line[ℝ,f p,f (q L)]
      rw [← hline L]
      exact chart_line φ hp0 (hq0 L) hx0
    have hginj : Function.Injective g := by
      intro L M he
      apply Subtype.ext
      have hqM : f (q L) ∈ g M := by
        rw [← he]
        exact right_mem_affineSpan_pair ℝ (f p) (f (q L))
      exact (hline L).symm.trans
        (eq_determined_line (hG M).2 (hG M).1 ((hgline M (hq0 L)).2 hqM) (hq L).2.2)
    let D := G.attach.image g
    have hDcard : D.card = G.card := by
      change (G.attach.image g).card = G.card
      rw [Finset.card_image_of_injective _ hginj, Finset.card_attach]
    refine ⟨D, by omega, ?_⟩
    intro L hL
    obtain ⟨M,_,rfl⟩ := Finset.mem_image.mp (show L ∈ G.attach.image g from hL)
    refine ⟨left_mem_affineSpan_pair ℝ (f p) (f (q M)), line_data.mpr ⟨?_,?_⟩⟩
    · exact ⟨f p, hu.mpr ⟨p,hp,rfl⟩,
        f (q M), hu.mpr ⟨q M,hkeep.mpr ⟨(hq M).1,hq0 M⟩,rfl⟩,
        fun he => (hq M).2.2 (hinj hp0 (hq0 M) he), rfl⟩
    · have hcap : (g M : Set ℝ²) ∩ (U : Set ℝ²) =
          f '' ((M.val : Set ℝ²) ∩ (S : Set ℝ²)) := by
        ext u
        constructor
        · rintro ⟨huL,huU⟩
          obtain ⟨x,hx,rfl⟩ := hu.mp huU
          exact ⟨x, ⟨(hgline M (hkeep.mp hx).2).2 huL, (hkeep.mp hx).1⟩, rfl⟩
        · rintro ⟨x,⟨hxL,hxS⟩,rfl⟩
          have hx0 := hGkeep M hxS hxL
          exact ⟨(hgline M hx0).1 hxL, hu.mpr ⟨x,hkeep.mpr ⟨hxS,hx0⟩,rfl⟩⟩
      have hcInj : Set.InjOn f ((M.val : Set ℝ²) ∩ (S : Set ℝ²)) := by
        intro x hx y hy he
        exact hinj (hGkeep M hx.2 hx.1) (hGkeep M hy.2 hy.1) he
      rw [hcap, hcInj.ncard_image]
      exact (line_data.mp (hG M).2).2
