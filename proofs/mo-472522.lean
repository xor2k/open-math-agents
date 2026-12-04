import OMAStatements.S_mo_472522

open OMA.S_mo_472522
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_472522.main := by
  intro X _ _ orbit Y hY hfixed A B
  dsimp only
  have fixedLimit (y : Y) :
      Tendsto (fun t => orbit t (y : X)) (𝓝[≠] (0 : ℂ)) (𝓝 (y : X)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hfixed y y.property t (by simpa using ht)).symm
  have fixedMem (S : Set Y) (y : Y) :
      (y : X) ∈ plus orbit (Subtype.val '' S) ↔ y ∈ S := by
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, hz⟩
      have he : (w : X) = (y : X) := tendsto_nhds_unique hz (fixedLimit y)
      have : w = y := Subtype.ext he
      simpa only [this] using hw
    · intro hy
      exact ⟨y, ⟨y, hy, rfl⟩, fixedLimit y⟩
  have partition :
      (plus orbit Y = plus orbit (Subtype.val '' A) ∪ plus orbit (Subtype.val '' B) ∧
        Disjoint (plus orbit (Subtype.val '' A)) (plus orbit (Subtype.val '' B))) ↔
      A ∪ B = univ ∧ Disjoint A B := by
    constructor
    · rintro ⟨hcover, hd⟩
      refine ⟨eq_univ_of_forall (fun y => ?_), Set.disjoint_left.mpr (fun y hyA hyB => ?_)⟩
      · have hy : (y : X) ∈ plus orbit Y := ⟨y, y.property, fixedLimit y⟩
        rw [hcover] at hy
        exact hy.elim (fun h => Or.inl ((fixedMem A y).mp h))
          (fun h => Or.inr ((fixedMem B y).mp h))
      · exact Set.disjoint_left.mp hd ((fixedMem A y).mpr hyA) ((fixedMem B y).mpr hyB)
    · rintro ⟨hcover, hd⟩
      refine ⟨Set.Subset.antisymm ?_ ?_, Set.disjoint_left.mpr ?_⟩
      · rintro x ⟨y, hy, hlim⟩
        have hmem : (⟨y, hy⟩ : Y) ∈ A ∪ B := by rw [hcover]; trivial
        rcases hmem with hA | hB
        · exact Or.inl ⟨y, ⟨⟨y, hy⟩, hA, rfl⟩, hlim⟩
        · exact Or.inr ⟨y, ⟨⟨y, hy⟩, hB, rfl⟩, hlim⟩
      · rintro x (hx | hx)
        · rcases hx with ⟨y, ⟨a, ha, rfl⟩, hlim⟩
          exact ⟨a, a.property, hlim⟩
        · rcases hx with ⟨y, ⟨b, hb, rfl⟩, hlim⟩
          exact ⟨b, b.property, hlim⟩
      · rintro x ⟨y, ⟨a, ha, rfl⟩, hlimA⟩ ⟨z, ⟨b, hb, rfl⟩, hlimB⟩
        have hab : a = b := Subtype.ext (tendsto_nhds_unique hlimA hlimB)
        exact Set.disjoint_left.mp hd ha (hab.symm ▸ hb)
  refine ⟨partition, ?_⟩
  intro hA hB hnA hnB hs
  obtain ⟨hcover, hd⟩ := partition.mp hs
  have hcompl : A = Bᶜ := by
    ext y
    constructor
    · exact fun hyA hyB => Set.disjoint_left.mp hd hyA hyB
    · intro hyB
      have hmem : y ∈ A ∪ B := by rw [hcover]; trivial
      exact hmem.resolve_right hyB
  have hopen : IsOpen A := hcompl ▸ hB.isOpen_compl
  have hBcompl : B = Aᶜ := by rw [hcompl, compl_compl]
  have hopenB : IsOpen B := hBcompl ▸ hA.isOpen_compl
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hY
  have hc : IsPreconnected (univ : Set Y) := isPreconnected_univ
  obtain ⟨y, hy⟩ := hc A B hopen hopenB (by rw [hcover])
    (by simpa using hnA) (by simpa using hnB)
  exact Set.disjoint_left.mp hd hy.2.1 hy.2.2
