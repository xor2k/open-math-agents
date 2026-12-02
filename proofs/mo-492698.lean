import OMAStatements.S_mo_492698

open Set

namespace OMA.S_mo_492698

private def puncturedLine : Set ℝ := {x | x ≠ 0}

private theorem product_eq_one (p : V) : p.1.1 * (p.1.2.1 * p.1.2.2) = 1 := by
  rw [← mul_assoc]
  exact sub_eq_zero.mp p.property

private theorem last_product_ne_zero (p : V) : p.1.2.1 * p.1.2.2 ≠ 0 := by
  intro h
  simpa [h] using product_eq_one p

/-- Projection onto the last two coordinates has inverse given by (x=(yz)^{-1}). -/
private noncomputable def projectSurface : V ≃ₜ puncturedLine × puncturedLine where
  toFun p :=
    (⟨p.1.2.1, (mul_ne_zero_iff.mp (last_product_ne_zero p)).1⟩,
     ⟨p.1.2.2, (mul_ne_zero_iff.mp (last_product_ne_zero p)).2⟩)
  invFun q := ⟨((q.1.1 * q.2.1)⁻¹, q.1.1, q.2.1), by
    change (q.1.1 * q.2.1)⁻¹ * q.1.1 * q.2.1 - 1 = 0
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero q.1.property q.2.property), sub_self]⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (eq_inv_of_mul_eq_one_left (product_eq_one p)).symm rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.snd.fst.subtype_mk _).prodMk
      (continuous_subtype_val.snd.snd.subtype_mk _)
  continuous_invFun := by
    have hy : Continuous fun q : puncturedLine × puncturedLine => q.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous fun q : puncturedLine × puncturedLine => q.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact (((hy.mul hz).inv₀ (fun q => mul_ne_zero q.1.property q.2.property)).prodMk
      (hy.prodMk hz)).subtype_mk _

private def halfLine (b : Bool) : Set ℝ :=
  if b then Ioi 0 else Iio 0

private def side (b : Bool) : Set puncturedLine :=
  Subtype.val ⁻¹' halfLine b

private theorem halfLine_subset (b : Bool) : halfLine b ⊆ puncturedLine := by
  cases b
  · exact fun _ hx => ne_of_lt hx
  · exact fun _ hx => ne_of_gt hx

private theorem side_isOpen (b : Bool) : IsOpen (side b) := by
  have h : IsOpen (halfLine b) := by
    cases b
    · exact isOpen_Iio
    · exact isOpen_Ioi
  exact h.preimage continuous_subtype_val

private theorem side_compl (b : Bool) : (side b)ᶜ = side (!b) := by
  ext x
  cases b
  · change ¬ x.1 < 0 ↔ 0 < x.1
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm x.property), not_lt_of_gt⟩
  · change ¬ 0 < x.1 ↔ x.1 < 0
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) x.property, not_lt_of_gt⟩

private theorem side_isClopen (b : Bool) : IsClopen (side b) :=
  ⟨isOpen_compl_iff.mp (side_compl b ▸ side_isOpen (!b)), side_isOpen b⟩

private theorem side_isConnected (b : Bool) : IsConnected (side b) := by
  have h : IsConnected (halfLine b) := by
    cases b
    · exact isConnected_Iio
    · exact isConnected_Ioi
  have : ConnectedSpace (halfLine b) := isConnected_iff_connectedSpace.mp h
  have range_eq : range (inclusion (halfLine_subset b)) = side b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  rw [← range_eq]
  exact isConnected_range (continuous_inclusion _)

private theorem side_index_eq {b c : Bool} {x : puncturedLine}
    (hb : x ∈ side b) (hc : x ∈ side c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (lt_asymm (show x.1 < 0 from hb) (show 0 < x.1 from hc)).elim
  · exact (lt_asymm (show 0 < x.1 from hb) (show x.1 < 0 from hc)).elim
  · rfl

private theorem mem_some_side (x : puncturedLine) : ∃ b, x ∈ side b := by
  rcases lt_or_gt_of_ne x.property with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

-- adapted from `openModel_componentCount_one` in proofs/Erdos1042.erdos_1042.parts.i.lean
/-- The complement of the coordinate axes is the disjoint union of four connected open quadrants. -/
private theorem quadrantComponentCount :
    Nat.card (ConnectedComponents (puncturedLine × puncturedLine)) = 4 := by
  let quadrant (i : Bool × Bool) : Set (puncturedLine × puncturedLine) :=
    side i.1 ×ˢ side i.2
  have hdisjoint : Pairwise (fun i j => Disjoint (quadrant i) (quadrant j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (Prod.ext (side_index_eq hi.1 hj.1) (side_index_eq hi.2 hj.2))
  have hcover : ⋃ i, quadrant i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨b, hb⟩ := mem_some_side x.1
    obtain ⟨c, hc⟩ := mem_some_side x.2
    exact ⟨(b, c), hb, hc⟩
  let e : ConnectedComponents (puncturedLine × puncturedLine) ≃ Bool × Bool :=
    ConnectedComponents.equivOfIsClopenOfIsConnected
      (fun i => (side_isClopen i.1).prod (side_isClopen i.2)) hdisjoint hcover
      (fun i => (side_isConnected i.1).prod (side_isConnected i.2))
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr e

end OMA.S_mo_492698

open OMA.S_mo_492698 in
/-- The four open quadrants give the four connected components of the cubic surface. -/
theorem OMA.solution : type_of% @OMA.S_mo_492698.main := by
  have fibers (q : puncturedLine × puncturedLine) :
      IsConnected (projectSurface ⁻¹' ({q} : Set (puncturedLine × puncturedLine))) := by
    have hf : projectSurface ⁻¹' ({q} : Set (puncturedLine × puncturedLine)) =
        {projectSurface.symm q} := by
      ext p
      simpa only [mem_preimage, mem_singleton_iff] using
        (projectSurface.eq_symm_apply (x := p) (y := q)).symm
    rw [hf]
    exact isConnected_singleton
  let e := projectSurface.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fibers
  exact (Nat.card_congr e.toEquiv).trans quadrantComponentCount
