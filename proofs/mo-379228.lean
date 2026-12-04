import OMAStatements.S_mo_379228

open OMA.S_mo_379228

def omaPoint (z : ℤ) : BoundedContinuousFunction ℤ ℝ :=
  ⟨⟨fun x => if x = z then 1 else 0, continuous_of_discreteTopology⟩,
    ⟨1, by
      intro x y
      change dist (if x = z then (1 : ℝ) else 0) (if y = z then 1 else 0) ≤ 1
      split <;> split <;> norm_num [Real.dist_eq]⟩⟩

@[simp] lemma omaPoint_apply (z x : ℤ) :
    omaPoint z x = if x = z then 1 else 0 := rfl

lemma omaPoint_sum (S : Finset ℤ) (x : ℤ) :
    (∑ z ∈ S, omaPoint z) x = if x ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, BoundedContinuousFunction.add_apply, ih, omaPoint_apply]
    by_cases h : x = a
    · subst x
      simp [ha]
    · simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_379228.main := by
  classical
  intro L hpos htrans hone
  constructor
  · intro e he
    have hpar (x : ℤ) : Even (x + 1) ↔ ¬ Even x := by
      change (∃ k : ℤ, x + 1 = k + k) ↔ ¬ (∃ k : ℤ, x = k + k)
      constructor
      · rintro ⟨m, hm⟩ ⟨n, hn⟩
        omega
      · intro h
        refine ⟨(x + 1) / 2, ?_⟩
        by_contra he
        exact h ⟨x / 2, by omega⟩
    have heq : L (1 - e) = L e := by
      apply htrans e (1 - e) 1
      intro x
      change 1 - e x = e (x + 1)
      by_cases hx : Even x <;> simp [he, hpar, hx]
    rw [map_sub, hone] at heq
    linarith
  · have htranslate (z : ℤ) : L (omaPoint z) = L (omaPoint 0) := by
      apply htrans (omaPoint 0) (omaPoint z) (-z)
      intro x
      have h : x + -z = 0 ↔ x = z := by omega
      simp only [omaPoint_apply, h]
    have hzero : L (omaPoint 0) = 0 := by
      have hnon : 0 ≤ L (omaPoint 0) := by
        apply hpos
        intro x
        rw [omaPoint_apply]
        split <;> norm_num
      by_contra hn
      have hc : 0 < L (omaPoint 0) := lt_of_le_of_ne hnon (Ne.symm hn)
      obtain ⟨n, hn'⟩ := exists_nat_gt (1 / L (omaPoint 0))
      let S : Finset ℤ := (Finset.range n).map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
      have hcard : S.card = n := by simp [S]
      have hval : L (∑ z ∈ S, omaPoint z) = (n : ℝ) * L (omaPoint 0) := by
        rw [map_sum]
        simp only [htranslate, Finset.sum_const, nsmul_eq_mul, hcard]
      have hupper : 0 ≤ L (1 - ∑ z ∈ S, omaPoint z) := by
        apply hpos
        intro x
        change 0 ≤ 1 - (∑ z ∈ S, omaPoint z) x
        rw [omaPoint_sum]
        split <;> norm_num
      rw [map_sub, hone, hval] at hupper
      have hlt := (div_lt_iff₀ hc).mp hn'
      linarith
    intro S e he
    have heq : e = ∑ z ∈ S, omaPoint z := by
      ext x
      rw [he, omaPoint_sum]
    rw [heq, map_sum]
    simp [htranslate, hzero]
