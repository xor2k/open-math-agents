import OMAStatements.S_mo_409414

open MeasureTheory Set OMA.S_mo_409414

theorem OMA.solution : type_of% @OMA.S_mo_409414.main := by
  classical
  intro Ω _ P _ m b σ T _ _ _ _ _ _ X q hd hc hm hl
  have : Nonempty (Icc (0 : ℝ) T) := ⟨q 0⟩
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let C (k n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {v | ∀ i, r k ≤ v i}
  let A (k n : ℕ) : Set Ω := {ω | ∀ i : Fin (n + 1), r k ≤ X (q i) ω}
  have hC (k n : ℕ) : MeasurableSet (C k n) := by
    have he : C k n = ⋂ i : Fin (n + 1), {v : EuclideanSpace ℝ (Fin (n + 1)) |
        r k ≤ v i} := by
      ext v
      simp [C]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)).measurableSet
  have hpre (k n : ℕ) : obs X q n ⁻¹' C k n = A k n := rfl
  have hA (k n : ℕ) : MeasurableSet (A k n) :=
    hpre k n ▸ (hC k n).preimage (hm n)
  have hmeasure (k n : ℕ) : P (A k n) = gridLaw m σ b q n (C k n) := by
    rw [← hl n, Measure.map_apply (hm n) (hC k n), hpre k n]
  have hanti (k : ℕ) : Antitone (A k) := by
    intro n N hn ω hω i
    exact hω (Fin.castLE (Nat.succ_le_succ hn) i)
  have hmono : Monotone (fun k => ⋂ n, A k n) := by
    intro k K hk ω hω
    have hr : r K ≤ r k := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact add_le_add_left (Nat.cast_le.mpr hk) 1
    exact mem_iInter.mpr fun n i => hr.trans (mem_iInter.mp hω n i)
  have hevent : {ω | 0 < iInf (fun s => X s ω)} = ⋃ k, ⋂ n, A k n := by
    ext ω
    constructor
    · intro hω
      change 0 < iInf (fun s => X s ω) at hω
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hω
      have hb : BddBelow (range (fun s => X s ω)) := by
        rw [← image_univ]
        exact (isCompact_univ.image (hc ω)).bddBelow
      exact mem_iUnion.mpr ⟨k, mem_iInter.mpr fun n i =>
        hk.le.trans (ciInf_le hb (q i))⟩
    · intro hω
      obtain ⟨k, hk⟩ := mem_iUnion.mp hω
      have hclosed : IsClosed {s | r k ≤ X s ω} := isClosed_Ici.preimage (hc ω)
      have hrange : range q ⊆ {s | r k ≤ X s ω} := by
        rintro s ⟨j, rfl⟩
        exact mem_iInter.mp hk j ⟨j, Nat.lt_succ_self j⟩
      have hsub := closure_minimal hrange hclosed
      rw [hd.closure_range] at hsub
      change 0 < iInf (fun s => X s ω)
      exact lt_of_lt_of_le (by dsimp [r]; positivity)
        (le_ciInf fun s => hsub (mem_univ s))
  rw [hevent, hmono.measure_iUnion]
  congr 1
  funext k
  rw [(hanti k).measure_iInter (fun n => (hA k n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  congr 1
  funext n
  exact hmeasure k n
