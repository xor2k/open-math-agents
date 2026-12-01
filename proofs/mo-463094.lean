import OMAStatements.S_mo_463094

namespace OMA.S_mo_463094.Proof

open Cardinal Ordinal Order Set

private abbrev W := Set.Iio w1

private lemma omega_lt_w1 : (ω : Ordinal.{0}) < w1 :=
  Cardinal.omega0_lt_ord.2 Cardinal.aleph0_lt_aleph_one

private lemma one_lt_w1 : (1 : Ordinal.{0}) < w1 :=
  Ordinal.one_lt_omega0.trans omega_lt_w1

private lemma w1_add_closed : Ordinal.IsPrincipal (· + ·) w1 :=
  Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph 1)

private lemma w1_mul_closed : Ordinal.IsPrincipal (· * ·) w1 :=
  Ordinal.isPrincipal_mul_ord (Cardinal.aleph0_le_aleph 1)

private lemma w1_succ_lt_w2 : w1 + 1 < w2 := by
  rw [w2, Cardinal.lt_ord, Ordinal.card_add_one, w1, Cardinal.card_ord,
    Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_aleph 1)]
  exact Cardinal.aleph_lt_aleph.2 one_lt_two

private lemma w1_lt_w1_succ : w1 < w1 + 1 :=
  lt_add_of_pos_right _ zero_lt_one

private noncomputable def defaultEquiv (a : Ordinal.{0}) (ha : w1 ≤ a) (ha' : a < w2) :
    W ≃ Set.Iio a := by
  have hc : a.card = Cardinal.aleph 1 := by
    apply le_antisymm _ (Cardinal.ord_le.1 ha)
    have hlt : a.card < Order.succ (Cardinal.aleph 1) := by
      rw [Cardinal.succ_aleph, one_add_one_eq_two]
      exact Cardinal.lt_ord.1 ha'
    exact Order.lt_succ_iff.mp hlt
  apply Classical.choice
  apply Cardinal.eq.mp
  simp [w1, hc]

/-- The extra point of `ω₁ + 1` is enumerated first. Left addition by one identifies
the remaining domain with `ω₁`. -/
private noncomputable def topFirst : W ≃ Set.Iio (w1 + 1) where
  toFun x :=
    if (x : Ordinal.{0}) = 0 then ⟨w1, w1_lt_w1_succ⟩
    else ⟨x.1 - 1, (Ordinal.sub_le_self _ _).trans_lt (x.2.trans w1_lt_w1_succ)⟩
  invFun y :=
    if hy : (y : Ordinal.{0}) < w1 then ⟨1 + y.1, w1_add_closed one_lt_w1 hy⟩
    else ⟨0, zero_lt_one.trans one_lt_w1⟩
  left_inv x := by
    apply Subtype.ext
    by_cases hx : (x : Ordinal.{0}) = 0
    · simp [hx]
    · have hlt : x.1 - 1 < w1 := (Ordinal.sub_le_self _ _).trans_lt x.2
      have hle : (1 : Ordinal.{0}) ≤ x.1 := Order.one_le_iff_ne_zero.mpr hx
      simp [hx, hlt, Ordinal.add_sub_cancel_of_le hle]
  right_inv y := by
    apply Subtype.ext
    by_cases hy : (y : Ordinal.{0}) < w1
    · have hne : 1 + y.1 ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
      simp [hy, hne, Ordinal.add_sub_cancel]
    · have heq : y.1 = w1 :=
        le_antisymm (by simpa [← Order.succ_eq_add_one] using y.2) (le_of_not_gt hy)
      simp [heq]

private noncomputable def blockStart (i : W) : W :=
  ⟨(ω + ω) * i.1, w1_mul_closed (w1_add_closed omega_lt_w1 omega_lt_w1) i.2⟩

private noncomputable def blockMid (i : W) : W :=
  ⟨(blockStart i).1 + ω, w1_add_closed (blockStart i).2 omega_lt_w1⟩

private lemma start_lt_mid (i : W) : blockStart i < blockMid i :=
  lt_add_of_pos_right _ Ordinal.omega0_pos

private lemma mid_lt_start {i j : W} (h : i < j) : blockMid i < blockStart j := by
  change (ω + ω) * i.1 + ω < (ω + ω) * j.1
  have hsucc : i.1 + 1 ≤ j.1 := by
    rw [← Order.succ_eq_add_one, Order.succ_le_iff]
    exact h
  calc
    (ω + ω) * i.1 + ω < (ω + ω) * i.1 + (ω + ω) :=
      (add_lt_add_iff_left _).2 (lt_add_of_pos_right _ Ordinal.omega0_pos)
    _ = (ω + ω) * (i.1 + 1) := (mul_add_one _ _).symm
    _ ≤ (ω + ω) * j.1 := mul_le_mul_right hsucc _

private lemma start_strictMono : StrictMono blockStart :=
  fun i _ h => (start_lt_mid i).trans (mid_lt_start h)

private lemma mid_strictMono : StrictMono blockMid :=
  fun _ j h => (mid_lt_start h).trans (start_lt_mid j)

private lemma start_ne_mid (i j : W) : blockStart i ≠ blockMid j := by
  rcases le_or_gt i j with hij | hij
  · exact ((start_strictMono.monotone hij).trans_lt (start_lt_mid j)).ne
  · exact (mid_lt_start hij).ne'

/-- Exchange the start and midpoint of each block of length `ω + ω`. -/
private noncomputable def swapEnds (x : W) : W := by
  classical
  exact if hs : ∃ i, blockStart i = x then blockMid hs.choose
    else if hm : ∃ i, blockMid i = x then blockStart hm.choose
    else x

private lemma swapEnds_start (i : W) : swapEnds (blockStart i) = blockMid i := by
  classical
  have h : ∃ j, blockStart j = blockStart i := ⟨i, rfl⟩
  rw [swapEnds, dif_pos h, start_strictMono.injective h.choose_spec]

private lemma swapEnds_mid (i : W) : swapEnds (blockMid i) = blockStart i := by
  classical
  have hn : ¬ ∃ j, blockStart j = blockMid i := fun ⟨j, hj⟩ => start_ne_mid j i hj
  have h : ∃ j, blockMid j = blockMid i := ⟨i, rfl⟩
  rw [swapEnds, dif_neg hn, dif_pos h, mid_strictMono.injective h.choose_spec]

private lemma swapEnds_fixed {x : W} (hs : ¬ ∃ i, blockStart i = x)
    (hm : ¬ ∃ i, blockMid i = x) : swapEnds x = x := by
  classical
  rw [swapEnds, dif_neg hs, dif_neg hm]

private lemma swapEnds_involutive : Function.Involutive swapEnds := by
  intro x
  by_cases hs : ∃ i, blockStart i = x
  · obtain ⟨i, rfl⟩ := hs
    rw [swapEnds_start, swapEnds_mid]
  by_cases hm : ∃ i, blockMid i = x
  · obtain ⟨i, rfl⟩ := hm
    rw [swapEnds_mid, swapEnds_start]
  simp only [swapEnds_fixed hs hm]

private noncomputable def swapPerm : Equiv.Perm W :=
  swapEnds_involutive.toPerm swapEnds

private lemma swapEnds_lt_mid {x i : W} (hx : x < blockMid i) (hne : x ≠ blockStart i) :
    swapEnds x < blockMid i := by
  by_cases hs : ∃ j, blockStart j = x
  · obtain ⟨j, rfl⟩ := hs
    rw [swapEnds_start]
    apply mid_strictMono
    by_contra! hji
    rcases eq_or_lt_of_le hji with h | hij
    · exact hne (congrArg blockStart h.symm)
    · exact (mid_lt_start hij).not_gt hx
  by_cases hm : ∃ j, blockMid j = x
  · obtain ⟨j, rfl⟩ := hm
    rw [swapEnds_mid]
    exact (start_lt_mid j).trans hx
  rwa [swapEnds_fixed hs hm]

private def prefixImage {a : Ordinal.{0}} (e : W ≃ Set.Iio a) (γ : Ordinal.{0}) :
    Set Ordinal.{0} :=
  (fun x => (e x).1) '' {x : W | x.1 < γ}

private lemma ot_le_of_strictMono {S T : Set Ordinal.{0}} (f : S → T) (hf : StrictMono f) :
    ot S ≤ ot T :=
  (RelEmbedding.ofMonotone f (fun _ _ h => hf h) :
    ((· < ·) : S → S → Prop) ↪r ((· < ·) : T → T → Prop)).ordinal_type_le

private lemma ot_Iio (a : Ordinal.{0}) : ot (Set.Iio a) = Ordinal.lift.{1} a :=
  Ordinal.type_lt_Iio a

/-- Every point of the prefix is below `γ` or is the extra point `ω₁`. -/
private lemma topFirst_bound {γ : Ordinal.{0}} (hγ : γ < w1) :
    ot (prefixImage topFirst γ) ≤ Ordinal.lift.{1} (γ + 1) := by
  have hvalues (x : prefixImage topFirst γ) : x.1 < γ ∨ x.1 = w1 := by
    rcases x with ⟨x, y, hy, rfl⟩
    change y.1 < γ at hy
    by_cases h : y.1 = 0
    · right
      simp [topFirst, h]
    · left
      simpa [topFirst, h] using (Ordinal.sub_le_self y.1 1).trans_lt hy
  rw [← ot_Iio]
  refine ot_le_of_strictMono (fun x =>
    ⟨min x.1 γ, lt_add_one_iff.mpr (min_le_right x.1 γ)⟩) ?_
  intro x y hxy
  change x.1 < y.1 at hxy
  change min x.1 γ < min y.1 γ
  rcases hvalues y with hy | hy
  · rwa [min_eq_left (hxy.trans hy).le, min_eq_left hy.le]
  · rw [hy, min_eq_right hγ.le]
    rcases hvalues x with hx | hx
    · rwa [min_eq_left hx.le]
    · exact ((hx.trans hy.symm).not_lt hxy).elim

private lemma mem_swap_prefix (i : W) {x : Ordinal.{0}} (hx : x ≤ (blockMid i).1)
    (hne : x ≠ (blockStart i).1) : x ∈ prefixImage swapPerm (blockMid i).1 := by
  let y : W := ⟨x, hx.trans_lt (blockMid i).2⟩
  have hy : y ≤ blockMid i := hx
  have hy' : swapEnds y < blockMid i := by
    rcases lt_or_eq_of_le hy with hy | hy
    · exact swapEnds_lt_mid hy (fun heq => hne (congrArg Subtype.val heq))
    · rw [hy, swapEnds_mid]
      exact start_lt_mid i
  exact ⟨swapEnds y, hy', congrArg Subtype.val (swapEnds_involutive y)⟩

/-- The midpoint replaces the block start in the prefix. Shifting every point in the
last `ω` positions up by one embeds the whole interval through the midpoint. -/
private lemma swapPerm_bound (i : W) :
    Ordinal.lift.{1} ((blockMid i).1 + 1) ≤ ot (prefixImage swapPerm (blockMid i).1) := by
  let δ := (blockStart i).1
  let γ := (blockMid i).1
  have hδγ : δ < γ := start_lt_mid i
  have hlim : Order.IsSuccLimit γ := Ordinal.isSuccLimit_add δ Ordinal.isSuccLimit_omega0
  let F (x : Ordinal.{0}) := if x < δ then x else min (x + 1) γ
  have hle {x : Ordinal.{0}} (hx : x ≤ γ) : x ≤ F x := by
    by_cases h : x < δ
    · simp [F, h]
    · simpa [F, h] using le_min (le_self_add : x ≤ x + 1) hx
  have hF (x : Set.Iio (γ + 1)) : F x.1 ∈ prefixImage swapPerm γ := by
    by_cases h : x.1 < δ
    · rw [show F x.1 = x.1 from if_pos h]
      exact mem_swap_prefix i (lt_add_one_iff.mp x.2) h.ne
    · rw [show F x.1 = min (x.1 + 1) γ from if_neg h]
      have hlt : δ < x.1 + 1 := (le_of_not_gt h).trans_lt (lt_add_of_pos_right _ zero_lt_one)
      exact mem_swap_prefix i (min_le_right _ _) (lt_min hlt hδγ).ne'
  change Ordinal.lift.{1} (γ + 1) ≤ ot (prefixImage swapPerm γ)
  rw [← ot_Iio]
  refine ot_le_of_strictMono (fun x : Set.Iio (γ + 1) => ⟨F x.1, hF x⟩) ?_
  intro x y hxy
  change x.1 < y.1 at hxy
  change F x.1 < F y.1
  have hyγ : y.1 ≤ γ := lt_add_one_iff.mp y.2
  by_cases hx : x.1 < δ
  · rw [show F x.1 = x.1 from if_pos hx]
    exact hxy.trans_le (hle hyγ)
  · have hyδ : ¬ y.1 < δ := fun hy => hx (hxy.trans hy)
    have hxγ := hlim.add_one_lt (hxy.trans_le hyγ)
    rw [show F x.1 = min (x.1 + 1) γ from if_neg hx,
      show F y.1 = min (y.1 + 1) γ from if_neg hyδ, min_eq_left hxγ.le]
    exact lt_min ((add_one_le_iff.mpr hxy).trans_lt (lt_add_of_pos_right _ zero_lt_one)) hxγ

private noncomputable def counterFamily (a : Ordinal.{0}) (ha : w1 ≤ a) (ha' : a < w2) :
    W ≃ Set.Iio a := by
  classical
  by_cases h : a = w1 + 1
  · subst a
    exact topFirst
  by_cases h : a = w1
  · subst a
    exact swapPerm
  exact defaultEquiv a ha ha'

private lemma counterFamily_le (i : W) :
    g counterFamily (w1 + 1) (blockMid i).1 ≤ g counterFamily w1 (blockMid i).1 := by
  have ha : w1 ≤ w1 + 1 ∧ w1 + 1 < w2 := ⟨w1_lt_w1_succ.le, w1_succ_lt_w2⟩
  have hb : w1 ≤ w1 ∧ w1 < w2 := ⟨le_rfl, w1_lt_w1_succ.trans w1_succ_lt_w2⟩
  have hα : g counterFamily (w1 + 1) (blockMid i).1 =
      ot (prefixImage topFirst (blockMid i).1) := by
    rw [g, dif_pos ha]
    simp [counterFamily, prefixImage]
  have hβ : g counterFamily w1 (blockMid i).1 = ot (prefixImage swapPerm (blockMid i).1) := by
    rw [g, dif_pos hb]
    simp [counterFamily, prefixImage, w1_lt_w1_succ.ne]
  rw [hα, hβ]
  exact (topFirst_bound (blockMid i).2).trans (swapPerm_bound i)

private lemma refute : ¬ (type_of% @OMA.S_mo_463094.main) := by
  intro H
  have h := H counterFamily (w1 + 1) w1 w1_lt_w1_succ.le w1_succ_lt_w2 w1_lt_w1_succ
  let bad := {γ : Ordinal.{0} | γ < w1 ∧ g counterFamily (w1 + 1) γ ≤ g counterFamily w1 γ}
  let f (i : W) : bad := ⟨(blockMid i).1, (blockMid i).2, counterFamily_le i⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact mid_strictMono.injective (Subtype.ext (congrArg (fun x : bad => x.1) hij))
  have hW : #(Set.Iio w1) ≤ Cardinal.lift.{1} (Cardinal.aleph0 : Cardinal.{0}) := by
    rw [Cardinal.lift_aleph0]
    exact (Cardinal.mk_le_of_injective hf).trans (Cardinal.mk_le_aleph0_iff.2 h.to_subtype)
  rw [Cardinal.mk_Iio_ordinal, w1, Cardinal.card_ord, Cardinal.lift_le] at hW
  exact Cardinal.aleph0_lt_aleph_one.not_ge hW

end OMA.S_mo_463094.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463094.main) :=
  OMA.S_mo_463094.Proof.refute
