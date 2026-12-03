import OMAStatements.S_arxiv_2001_00904
open OMA.S_arxiv_2001_00904
open Set

lemma oma_positive_right_interval (γ : ℝ → ℝ)
    (hγ : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt γ (Ici x) x)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hpos : 0 < γ x) :
    ∃ y, x < y ∧ Icc x y ⊆ {z ∈ Ico (0 : ℝ) 1 | 0 < γ z} := by
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp (hγ x hx) (γ x) hpos
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x < 1 := hx.2
  have hmin : 0 < min (1 - x) δ := lt_min (sub_pos.mpr hx1) hδ
  refine ⟨x + min (1 - x) δ / 2, by linarith, ?_⟩
  intro z hz
  have hxz : x ≤ z := hz.1
  have hzy : z ≤ x + min (1 - x) δ / 2 := hz.2
  have hzx : dist z x < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxz)]
    linarith [min_le_right (1 - x) δ]
  have hγz := hdist (show z ∈ Ici x from hxz) hzx
  rw [Real.dist_eq, abs_lt] at hγz
  exact ⟨⟨hx0.trans hxz, by linarith [min_le_left (1 - x) δ]⟩,
    by linarith [hγz.1]⟩

lemma oma_interval_from_bounds {C : Set ℝ}
    (hne : C.Nonempty) (hlo : BddBelow C) (hhi : BddAbove C)
    (hord : C.OrdConnected) (hnext : ∀ x ∈ C, ∃ y ∈ C, x < y) :
    ∃ a b : ℝ, a < b ∧ (C = Ioo a b ∨ C = Ico a b) := by
  have hlt : sInf C < sSup C := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hxy⟩ := hnext x hx
    exact (csInf_le hlo hx).trans_lt (hxy.trans_le (le_csSup hhi hy))
  have hinterior : Ioo (sInf C) (sSup C) ⊆ C := by
    intro z hz
    obtain ⟨u, hu, huz⟩ := exists_lt_of_csInf_lt hne hz.1
    obtain ⟨v, hv, hzv⟩ := exists_lt_of_lt_csSup hne hz.2
    exact hord.out hu hv ⟨huz.le, hzv.le⟩
  have hbound : C ⊆ Ico (sInf C) (sSup C) := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := hnext z hz
    exact ⟨csInf_le hlo hz, hzw.trans_le (le_csSup hhi hw)⟩
  refine ⟨sInf C, sSup C, hlt, ?_⟩
  by_cases ha : sInf C ∈ C
  · right
    refine Subset.antisymm hbound ?_
    intro z hz
    rcases eq_or_lt_of_le hz.1 with h | h
    · exact h ▸ ha
    · exact hinterior ⟨h, hz.2⟩
  · left
    refine Subset.antisymm ?_ hinterior
    intro z hz
    exact ⟨lt_of_le_of_ne (hbound hz).1 (fun h => ha (h.symm ▸ hz)), (hbound hz).2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  classical
  intro γ hγ
  let S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | 0 < γ x}
  let C : Set (Set ℝ) := range (fun x : S => connectedComponentIn S x.val)
  have hsubset (i : C) : i.val ⊆ S := by
    obtain ⟨x, hx⟩ := i.property
    rw [← hx]
    exact connectedComponentIn_subset S x.val
  have hsame (i j : C) (z : ℝ) (hi : z ∈ i.val) (hj : z ∈ j.val) : i = j := by
    obtain ⟨x, hx⟩ := i.property
    obtain ⟨y, hy⟩ := j.property
    rw [← hx] at hi
    rw [← hy] at hj
    apply Subtype.ext
    calc
      i.val = connectedComponentIn S x.val := hx.symm
      _ = connectedComponentIn S z := connectedComponentIn_eq hi
      _ = connectedComponentIn S y.val := (connectedComponentIn_eq hj).symm
      _ = j.val := hy
  have hinterval (i : C) :
      ∃ a b : ℝ, a < b ∧ (i.val = Ioo a b ∨ i.val = Ico a b) := by
    obtain ⟨x, hx⟩ := i.property
    rw [← hx]
    apply oma_interval_from_bounds
    · exact ⟨x.val, mem_connectedComponentIn x.property⟩
    · exact ⟨0, fun z hz => (connectedComponentIn_subset S x.val hz).1.1⟩
    · exact ⟨1, fun z hz => (connectedComponentIn_subset S x.val hz).1.2.le⟩
    · exact isPreconnected_connectedComponentIn.ordConnected
    · intro z hz
      have hzS := connectedComponentIn_subset S x.val hz
      obtain ⟨y, hzy, hyS⟩ := oma_positive_right_interval γ hγ hzS.1 hzS.2
      refine ⟨y, ?_, hzy⟩
      change y ∈ connectedComponentIn S x.val
      rw [connectedComponentIn_eq hz]
      exact isPreconnected_Icc.subset_connectedComponentIn
        (show z ∈ Icc z y from ⟨le_rfl, hzy.le⟩) hyS ⟨hzy.le, le_rfl⟩
  have hrat (i : C) : ∃ q : ℚ, (q : ℝ) ∈ i.val := by
    obtain ⟨a, b, hab, hij⟩ := hinterval i
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    refine ⟨q, ?_⟩
    rcases hij with h | h
    · rw [h]
      exact ⟨haq, hqb⟩
    · rw [h]
      exact ⟨haq.le, hqb⟩
  choose q hq using hrat
  let f : C → ℝ := fun i => (q i : ℝ)
  have hf : Function.Injective f := by
    intro i j h
    apply hsame i j (f i) (hq i)
    rw [h]
    exact hq j
  let A := range f
  have hA : Countable A := by
    apply countable_coe_iff.mpr
    apply (countable_range (fun r : ℚ => (r : ℝ))).mono
    rintro _ ⟨i, rfl⟩
    exact ⟨q i, rfl⟩
  let e : C ≃ A := Equiv.ofInjective f hf
  let J : A → Set ℝ := fun i => (e.symm i).val
  refine ⟨A, hA, J, ?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    exact hij (e.symm.injective (hsame (e.symm i) (e.symm j) z hi hj))
  · intro i
    exact hinterval (e.symm i)
  · change S = ⋃ i, J i
    ext x
    constructor
    · intro hx
      let i : C := ⟨connectedComponentIn S x, ⟨⟨x, hx⟩, rfl⟩⟩
      apply mem_iUnion.mpr
      refine ⟨e i, ?_⟩
      change x ∈ (e.symm (e i)).val
      rw [e.symm_apply_apply]
      exact mem_connectedComponentIn hx
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hsubset (e.symm i) hi
