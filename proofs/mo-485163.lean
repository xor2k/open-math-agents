import OMAStatements.S_mo_485163

namespace OMA.P_mo_485163

open Set Relation OMA.S_mo_485163

private theorem joinedIn_pose {p q : ℂ} {A B : Set ℂ} {a b : Pair}
    (hp : p ∉ B) (hq : q ∉ A) (ha : a ∈ matching p q A B)
    (hb : b ∈ matching p q A B) :
    JoinedIn (legal p q A B) (pose p q a) (pose p q b) ↔
      JoinedIn (matching p q A B) a b := by
  have hden (c : Pair) (hc : c ∈ matching p q A B) : c.2 - p ≠ 0 :=
    sub_ne_zero.mpr fun h => hp (h ▸ hc.2.1)
  have hinv (c : Pair) (hc : c ∈ matching p q A B) :
      contacts p q (pose p q c) = c := by
    have hn : q - c.1 ≠ 0 := sub_ne_zero.mpr fun h => hq (h.symm ▸ hc.1)
    ext <;> simp [contacts, pose, hn]
  have hpose : MapsTo (pose p q) (matching p q A B) (legal p q A B) := by
    intro c hc
    change ‖(pose p q c).1‖ = 1 ∧ (contacts p q (pose p q c)).1 ∈ A ∧
      (contacts p q (pose p q c)).2 ∈ B
    rw [hinv c hc]
    refine ⟨?_, hc.1, hc.2.1⟩
    change ‖(q - c.1) / (c.2 - p)‖ = 1
    rw [norm_div, hc.2.2, div_self (norm_ne_zero_iff.mpr (hden c hc))]
  have hcontacts : MapsTo (contacts p q) (legal p q A B) (matching p q A B) := by
    intro s hs
    refine ⟨hs.2.1, hs.2.2, ?_⟩
    change ‖q - s.2‖ = ‖p + (q - s.2) / s.1 - p‖
    rw [add_sub_cancel_left, norm_div, hs.1, div_one]
  have hpc : ContinuousOn (pose p q) (matching p q A B) :=
    ((continuous_const.sub continuous_fst).continuousOn.div
      (continuous_snd.sub continuous_const).continuousOn hden).prodMk
      continuous_fst.continuousOn
  have hcc : ContinuousOn (contacts p q) (legal p q A B) :=
    continuous_snd.continuousOn.prodMk (continuous_const.continuousOn.add
      ((continuous_const.sub continuous_snd).continuousOn.div continuous_fst.continuousOn
        (fun s hs h => by simpa [h] using (hs.1 : ‖s.1‖ = 1))))
  constructor
  · intro h
    simpa only [hinv a ha, hinv b hb] using (h.map_continuousOn hcc).mono hcontacts.image_subset
  · intro h
    exact (h.map_continuousOn hpc).mono hpose.image_subset

private theorem pin_not_mem_groove {ι : Type*} {p : ℂ} (F : ι → Branch p) :
    p ∉ groove F := by
  intro hp
  obtain ⟨i, r, hr, he⟩ := mem_iUnion.mp hp
  have hrad := (F i).radial r hr
  rw [he, sub_self, norm_zero] at hrad
  exact ((F i).positive.trans_le hr.1).ne' hrad.symm

private theorem matching_eq_iUnion_cell {ι κ : Type*} {p q : ℂ}
    (F : ι → Branch q) (G : κ → Branch p) :
    matching p q (groove F) (groove G) = ⋃ k, cell F G k := by
  ext c
  constructor
  · intro hc
    obtain ⟨i, r, hr, hrc⟩ := mem_iUnion.mp hc.1
    obtain ⟨j, t, ht, htc⟩ := mem_iUnion.mp hc.2.1
    have he : r = t := calc
      r = ‖(F i).loc r - q‖ := ((F i).radial r hr).symm
      _ = ‖q - c.1‖ := by rw [hrc, norm_sub_rev]
      _ = ‖c.2 - p‖ := hc.2.2
      _ = t := by rw [← htc, (G j).radial t ht]
    subst t
    exact mem_iUnion.mpr ⟨(i, j), r, ⟨hr, ht⟩, Prod.ext hrc htc⟩
  · intro hc
    obtain ⟨⟨i, j⟩, r, ⟨hr, ht⟩, rfl⟩ := mem_iUnion.mp hc
    refine ⟨mem_iUnion.mpr ⟨i, r, hr, rfl⟩, mem_iUnion.mpr ⟨j, r, ht, rfl⟩, ?_⟩
    change ‖q - (F i).loc r‖ = ‖(G j).loc r - p‖
    rw [norm_sub_rev q, (F i).radial r hr, (G j).radial r ht]

private theorem continuousOn_cell_param {ι κ : Type*} {p q : ℂ}
    (F : ι → Branch q) (G : κ → Branch p) (k : ι × κ) :
    ContinuousOn (fun r ↦ ((F k.1).loc r, (G k.2).loc r))
      (Icc (F k.1).lo (F k.1).hi ∩ Icc (G k.2).lo (G k.2).hi) :=
  ((F k.1).cont.mono inter_subset_left).prodMk ((G k.2).cont.mono inter_subset_right)

private theorem isClosed_cell {ι κ : Type*} {p q : ℂ}
    (F : ι → Branch q) (G : κ → Branch p) (k : ι × κ) : IsClosed (cell F G k) :=
  ((isCompact_Icc.inter isCompact_Icc).image_of_continuousOn
    (continuousOn_cell_param F G k)).isClosed

private theorem isPathConnected_cell {ι κ : Type*} {p q : ℂ}
    (F : ι → Branch q) (G : κ → Branch p) (k : ι × κ)
    (hne : (cell F G k).Nonempty) : IsPathConnected (cell F G k) := by
  obtain ⟨_, r, hr, _⟩ := hne
  exact (((convex_Icc _ _).inter (convex_Icc _ _)).isPathConnected ⟨r, hr⟩).image'
    (continuousOn_cell_param F G k)

private theorem joinedIn_iUnion_iff {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (C : ι → Set X) (hclosed : ∀ k, IsClosed (C k))
    (hpath : ∀ k, (C k).Nonempty → IsPathConnected (C k))
    {i j : ι} {a b : X} (ha : a ∈ C i) (hb : b ∈ C j) :
    JoinedIn (⋃ k, C k) a b ↔ ReflTransGen (fun k l ↦ (C k ∩ C l).Nonempty) i j := by
  constructor
  · intro h
    -- Reachable cells and the other cells form disjoint closed unions.
    let R (k l : ι) := ReflTransGen (fun k l ↦ (C k ∩ C l).Nonempty) k l
    let U : Set X := ⋃ k : {k // R i k}, C k
    let V : Set X := ⋃ k : {k // ¬ R i k}, C k
    have hU : IsClosed U := isClosed_iUnion_of_finite fun k => hclosed k
    have hV : IsClosed V := isClosed_iUnion_of_finite fun k => hclosed k
    have hcover : (⋃ k, C k) ⊆ U ∪ V := by
      intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      by_cases hreach : R i k
      · exact Or.inl (mem_iUnion.mpr ⟨⟨k, hreach⟩, hk⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hreach⟩, hk⟩)
    by_contra hnot
    have haU : a ∈ U := mem_iUnion.mpr ⟨⟨i, ReflTransGen.refl⟩, ha⟩
    have hbV : b ∈ V := mem_iUnion.mpr ⟨⟨j, hnot⟩, hb⟩
    let γ := h.somePath
    have hpre : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have hsub : range γ ⊆ U ∪ V := fun _ ⟨t, ht⟩ => ht ▸ hcover (h.somePath_mem t)
    obtain ⟨x, _, hxU, hxV⟩ := isPreconnected_closed_iff.mp hpre U V hU hV hsub
      ⟨a, ⟨0, γ.source⟩, haU⟩ ⟨b, ⟨1, γ.target⟩, hbV⟩
    obtain ⟨⟨k, hk⟩, hxk⟩ := mem_iUnion.mp hxU
    obtain ⟨⟨l, hl⟩, hxl⟩ := mem_iUnion.mp hxV
    exact hl (hk.tail ⟨x, hxk, hxl⟩)
  · intro h
    have joinCell (k : ι) {x y : X} (hx : x ∈ C k) (hy : y ∈ C k) :
        JoinedIn (⋃ l, C l) x y :=
      ((hpath k ⟨x, hx⟩).joinedIn x hx y hy).mono (subset_iUnion C k)
    induction h generalizing b with
    | refl => exact joinCell i ha hb
    | tail _ hedge ih =>
      obtain ⟨x, hx, hy⟩ := hedge
      exact (ih hx).trans (joinCell _ hy hb)

end OMA.P_mo_485163

open Set OMA.S_mo_485163 OMA.P_mo_485163 in
theorem OMA.solution : type_of% @OMA.S_mo_485163.main := by
  constructor
  · intro p q A B a b hp hq ha hb
    exact joinedIn_pose hp hq ha hb
  · intro n m p q F G a b i j ha hb
    have hcells := matching_eq_iUnion_cell F G
    have ha' : a ∈ matching p q (groove F) (groove G) :=
      hcells.symm ▸ mem_iUnion.mpr ⟨i, ha⟩
    have hb' : b ∈ matching p q (groove F) (groove G) :=
      hcells.symm ▸ mem_iUnion.mpr ⟨j, hb⟩
    rw [joinedIn_pose (pin_not_mem_groove G) (pin_not_mem_groove F) ha' hb', hcells]
    exact joinedIn_iUnion_iff (cell F G) (isClosed_cell F G) (isPathConnected_cell F G) ha hb
