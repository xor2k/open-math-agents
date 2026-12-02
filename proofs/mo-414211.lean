import OMAStatements.S_mo_414211

namespace OMA

open Finset S_mo_414211

private def lowerFamilies : Finset (Finset (Finset Bool)) :=
  univ.filter fun F => ∀ s ∈ F, ∀ t ∈ (univ : Finset (Finset Bool)), t ⊆ s → t ∈ F

private theorem card_lowerFamilies : lowerFamilies.card = 6 := by
  decide +kernel

/-- Two consecutive triples of the same color occur in every two-coloring
    of ordered triples of seven points. -/
private theorem two_color_path {α : Type*} [LinearOrder α]
    (A : Finset α) (hA : 7 ≤ A.card) (color : α → α → α → Bool) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      a < b ∧ b < c ∧ c < d ∧ color a b c = color b c d := by
  classical
  by_contra h
  let pairColors (b c : α) : Finset Bool :=
    univ.filter fun p => ∃ a ∈ A, a < b ∧ color a b c = p
  let family (c : α) : Finset (Finset Bool) :=
    univ.filter fun s => ∃ b ∈ A, b < c ∧ s ⊆ pairColors b c
  have mem_pair (p : Bool) (b c : α) :
      p ∈ pairColors b c ↔ ∃ a ∈ A, a < b ∧ color a b c = p := by
    simp [pairColors]
  have mem_family (s : Finset Bool) (c : α) :
      s ∈ family c ↔ ∃ b ∈ A, b < c ∧ s ⊆ pairColors b c := by
    simp [family]
  have lands : Set.MapsTo family (↑A : Set α) (↑lowerFamilies : Set (Finset (Finset Bool))) := by
    intro c _
    change family c ∈ lowerFamilies
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro s hs t _ hts
    obtain ⟨b, hb, hbc, hsub⟩ := (mem_family s c).mp hs
    exact (mem_family t c).mpr ⟨b, hb, hbc, hts.trans hsub⟩
  have distinct_of_lt (x y : α) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
      family x ≠ family y := by
    intro heq
    have hy' : pairColors x y ∈ family y :=
      (mem_family _ _).mpr ⟨x, hx, hxy, Subset.refl _⟩
    rw [← heq] at hy'
    obtain ⟨z, hz, hzx, hsub⟩ := (mem_family _ _).mp hy'
    have hc : color z x y ∈ pairColors x y :=
      (mem_pair _ _ _).mpr ⟨z, hz, hzx, rfl⟩
    obtain ⟨w, hw, hwz, hcolor⟩ := (mem_pair _ _ _).mp (hsub hc)
    exact h ⟨w, hw, z, hz, x, hx, y, hy, hwz, hzx, hxy, hcolor⟩
  have hinj : (↑A : Set α).InjOn family := by
    intro x hx y hy heq
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact (distinct_of_lt x y hx hy hxy heq).elim
    · exact hxy
    · exact (distinct_of_lt y x hy hx hyx heq.symm).elim
  have hcard := card_le_card_of_injOn family lands hinj
  rw [card_lowerFamilies] at hcard
  omega

private def noEqualGaps (A : Finset ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → b - a ≠ c - b

/-- Each pair of old points excludes at most its midpoint and its
    extrapolations as choices for a new point. -/
private theorem extend_noEqualGaps {A B : Finset ℝ} (hA : 79 ≤ A.card)
    (hBA : B ⊆ A) (hB : B.card ≤ 6) (hfree : noEqualGaps B) :
    ∃ C : Finset ℝ, C ⊆ A ∧ C.card = B.card + 1 ∧ noEqualGaps C := by
  classical
  let midpoint (x y : ℝ) := (x + y) / 2
  let extrapolate (x y : ℝ) := 2 * y - x
  let mids := (B ×ˢ B).image (fun p => midpoint p.1 p.2)
  let ends := (B ×ˢ B).image (fun p => extrapolate p.1 p.2)
  let forbidden := B ∪ mids ∪ ends
  have hp : (B ×ˢ B).card ≤ 36 := by
    rw [card_product]
    exact Nat.mul_le_mul hB hB
  have hm : mids.card ≤ 36 := card_image_le.trans hp
  have he : ends.card ≤ 36 := card_image_le.trans hp
  have hu : forbidden.card ≤ 78 := by
    have h₁ := card_union_le B mids
    have h₂ := card_union_le (B ∪ mids) ends
    change (B ∪ mids ∪ ends).card ≤ 78
    omega
  obtain ⟨x, hxA, hx⟩ := exists_mem_notMem_of_card_lt_card
    (show forbidden.card < A.card by omega)
  have hxB : x ∉ B := fun h => hx (mem_union_left _ (mem_union_left _ h))
  have hxmid (a b : ℝ) (ha : a ∈ B) (hb : b ∈ B) : x ≠ midpoint a b := by
    intro h
    apply hx
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, h.symm⟩))
  have hxend (a b : ℝ) (ha : a ∈ B) (hb : b ∈ B) : x ≠ extrapolate a b := by
    intro h
    apply hx
    exact mem_union_right _ (mem_image.mpr
      ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, h.symm⟩)
  refine ⟨insert x B, insert_subset hxA hBA, card_insert_of_notMem hxB, ?_⟩
  intro a ha b hb c hc hab hbc heq
  simp only [mem_insert] at ha hb hc
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc
  all_goals first
    | exact (lt_irrefl _ hab)
    | exact (lt_irrefl _ hbc)
    | exact (lt_irrefl _ (hab.trans hbc))
    | exact hfree _ ha _ hb _ hc hab hbc heq
    | exact hxend c b hc hb (by dsimp [extrapolate]; linarith)
    | exact hxmid a c ha hc (by dsimp [midpoint]; linarith)
    | exact hxend a b ha hb (by dsimp [extrapolate]; linarith)

private theorem extract_noEqualGaps {A : Finset ℝ} (hA : 79 ≤ A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 7 ∧ noEqualGaps B := by
  have hex (k : ℕ) (hk : k ≤ 7) :
      ∃ B : Finset ℝ, B ⊆ A ∧ B.card = k ∧ noEqualGaps B := by
    induction k with
    | zero => exact ⟨∅, empty_subset _, card_empty, by simp [noEqualGaps]⟩
    | succ k ih =>
      obtain ⟨B, hBA, hBc, hB⟩ := ih (by omega)
      obtain ⟨C, hCA, hCc, hC⟩ := extend_noEqualGaps hA hBA (by omega) hB
      exact ⟨C, hCA, by omega, hC⟩
  exact hex 7 le_rfl

private theorem exists_monotoneFour (strict : Bool) (A : Finset ℝ) (hA : 7 ≤ A.card)
    (hstrict : strict = true → noEqualGaps A) :
    ∃ S ∈ A.powersetCard 4, monotoneFour strict S := by
  classical
  let color (a b c : ℝ) : Bool := if b - a ≤ c - b then true else false
  have up (a b c : ℝ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
      (hab : a < b) (hbc : b < c) (h : color a b c = true) :
      increasing strict (b - a) (c - b) := by
    have hle : b - a ≤ c - b := by simpa [color] using h
    cases strict with
    | false => exact hle
    | true => exact lt_of_le_of_ne hle (hstrict rfl a ha b hb c hc hab hbc)
  have down (a b c : ℝ) (h : color a b c = false) :
      increasing strict (c - b) (b - a) := by
    have hlt : c - b < b - a := by
      by_contra! hle
      change (if b - a ≤ c - b then true else false) = false at h
      rw [if_pos hle] at h
      contradiction
    cases strict with
    | false => exact hlt.le
    | true => exact hlt
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, hcolor⟩ := two_color_path A hA color
  refine ⟨{a, b, c, d}, mem_powersetCard.mpr ⟨?_, ?_⟩, a, b, c, d, hab, hbc, hcd, rfl, ?_⟩
  · exact insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  · simp [card_insert_of_notMem, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne,
      (hbc.trans hcd).ne, (hab.trans (hbc.trans hcd)).ne]
  · cases h : color b c d with
    | false => exact Or.inr ⟨down b c d h, down a b c (hcolor.trans h)⟩
    | true => exact Or.inl ⟨up a b c ha hb hc hab hbc (hcolor.trans h),
        up b c d hb hc hd hbc hcd h⟩

/-- A set of size k + 4 is determined by a chosen monotone four-set and its complement. -/
private theorem count_of_exists (strict : Bool) (k : ℕ)
    (hex : ∀ T : Finset ℝ, T.card = k + 4 →
      ∃ S ∈ T.powersetCard 4, monotoneFour strict S) (A : Finset ℝ) :
    A.card.choose (k + 4) ≤ countFour strict A * A.card.choose k := by
  classical
  let large := A.powersetCard (k + 4)
  let good := (A.powersetCard 4).filter (monotoneFour strict)
  have hex' (T : large) : ∃ S ∈ T.val.powersetCard 4, monotoneFour strict S :=
    hex _ (mem_powersetCard.mp T.property).2
  choose pick hpick hmono using hex'
  let encode (T : large) := (pick T, T.val \ pick T)
  have lands : Set.MapsTo encode (↑large.attach : Set large)
      (↑(good ×ˢ A.powersetCard k) : Set (Finset ℝ × Finset ℝ)) := by
    intro T _
    have hT := mem_powersetCard.mp T.property
    have hS := mem_powersetCard.mp (hpick T)
    change encode T ∈ good ×ˢ A.powersetCard k
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS.1.trans hT.1, hS.2⟩, hmono T⟩,
      mem_powersetCard.mpr ⟨sdiff_subset.trans hT.1, ?_⟩⟩
    rw [card_sdiff_of_subset hS.1, hT.2, hS.2, Nat.add_sub_cancel]
  have hinj : (↑large.attach : Set large).InjOn encode := by
    intro T _ U _ heq
    have recover (V : large) : (encode V).2 ∪ (encode V).1 = V.val :=
      sdiff_union_of_subset (mem_powersetCard.mp (hpick V)).1
    apply Subtype.ext
    rw [← recover T, ← recover U, heq]
  have hcard := card_le_card_of_injOn encode lands hinj
  rw [card_attach, card_product, card_powersetCard] at hcard
  simpa only [large, good, card_powersetCard, countFour] using hcard

end OMA

open OMA Finset in
theorem OMA.solution : type_of% @OMA.S_mo_414211.main := by
  intro A
  constructor
  · exact count_of_exists false 3 (fun T hT =>
      exists_monotoneFour false T (by omega) (by simp)) A
  · apply count_of_exists true 75 _ A
    intro T hT
    obtain ⟨B, hBT, hBc, hfree⟩ := extract_noEqualGaps (A := T) (by omega)
    obtain ⟨S, hS, hmono⟩ := exists_monotoneFour true B (by omega) (fun _ => hfree)
    obtain ⟨hSB, hSc⟩ := mem_powersetCard.mp hS
    exact ⟨S, mem_powersetCard.mpr ⟨hSB.trans hBT, hSc⟩, hmono⟩
