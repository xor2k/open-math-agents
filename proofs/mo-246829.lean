import OMAStatements.S_mo_246829

open OMA.S_mo_246829
open scoped BigOperators

lemma mo246829_cone_iff {n : ℕ} [NeZero n] (p : ZMod n → ZMod n)
    (r : ZMod n → Bool) (θ : ZMod n → ℝ) (hpos : ∀ i, 0 < θ i)
    (hsum : (∑ i, θ i) = 2 * Real.pi) :
    (∀ i, ConeAngle p r θ i = 2 * Real.pi) ↔ ∀ i j, Vertex p r i j := by
  classical
  constructor
  · intro h i j
    by_contra hj
    let s := Finset.univ.filter (Vertex p r i)
    have hlt : (∑ k ∈ s, θ k) < ∑ k, θ k := by
      dsimp [s]
      rw [Finset.sum_filter]
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · split_ifs
        · exact le_rfl
        · exact (hpos k).le
      · simpa only [if_neg hj] using hpos j
    have hi : (∑ k ∈ s, θ k) = 2 * Real.pi := h i
    rw [hi, hsum] at hlt
    exact (lt_irrefl _) hlt
  · intro h i
    unfold ConeAngle
    simpa [h i] using hsum

theorem OMA.solution : type_of% @OMA.S_mo_246829.main := by
  intro g hg θ hpos hsum
  constructor
  · intro p r _ _ _
    exact mo246829_cone_iff p r θ hpos hsum
  · let h : ZMod (4 * g) := ((2 * g : ℕ) : ZMod (4 * g))
    let p : ZMod (4 * g) → ZMod (4 * g) := fun i => i + h
    have hh : h + h = 0 := by
      dsimp [h]
      rw [← Nat.cast_add, show 2 * g + 2 * g = 4 * g by omega, ZMod.natCast_self]
    have hgpos : 0 < g := Nat.pos_of_ne_zero hg.out
    have hv : h.val = 2 * g := by
      exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
    have hne : h ≠ 0 := by
      intro heq
      rw [heq, ZMod.val_zero] at hv
      omega
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · intro i
      change i + h + h = i
      rw [add_assoc, hh, add_zero]
    · intro i heq
      apply hne
      change i + h = i at heq
      exact add_left_cancel (heq.trans (add_zero i).symm)
    · intro i
      change (i + h - i).val = _
      rwa [add_sub_cancel_left]
    · apply (mo246829_cone_iff p (fun _ => true) θ hpos hsum).mpr
      have ha (i : ZMod (4 * g)) : Vertex p (fun _ => true) i (i + h + 1) := by
        apply Relation.EqvGen.rel
        exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      have hb (i : ZMod (4 * g)) : Vertex p (fun _ => true) (i + 1) (i + h) := by
        apply Relation.EqvGen.rel
        exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      have htwo (i : ZMod (4 * g)) : Vertex p (fun _ => true) i (i + 2) := by
        apply Relation.EqvGen.trans _ _ _ (ha i)
        apply Relation.EqvGen.symm
        rw [show i + 2 = (i + 1) + 1 by ring,
          show i + h + 1 = i + 1 + h by ring]
        exact hb (i + 1)
      have heven (i : ZMod (4 * g)) (m : ℕ) :
          Vertex p (fun _ => true) i (i + ((2 * m : ℕ) : ZMod (4 * g))) := by
        induction m with
        | zero =>
            rw [Nat.mul_zero, Nat.cast_zero, add_zero]
            exact Relation.EqvGen.refl _
        | succ m ih =>
            rw [show i + ((2 * (m + 1) : ℕ) : ZMod (4 * g)) =
              (i + ((2 * m : ℕ) : ZMod (4 * g))) + 2 by push_cast <;> ring]
            exact Relation.EqvGen.trans _ _ _ ih (htwo _)
      have hone (i : ZMod (4 * g)) : Vertex p (fun _ => true) i (i + 1) := by
        have hs := Relation.EqvGen.trans _ _ _ (heven i g) (ha (i + h))
        change Vertex p (fun _ => true) i (i + h + h + 1) at hs
        simpa [add_assoc, hh] using hs
      have hall (m : ℕ) : Vertex p (fun _ => true) 0 (m : ZMod (4 * g)) := by
        induction m with
        | zero =>
            rw [Nat.cast_zero]
            exact Relation.EqvGen.refl _
        | succ m ih =>
            rw [Nat.cast_succ]
            exact Relation.EqvGen.trans _ _ _ ih (hone m)
      have hz (i : ZMod (4 * g)) : Vertex p (fun _ => true) 0 i := by
        simpa only [ZMod.natCast_zmod_val] using hall i.val
      intro i j
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hz i)) (hz j)
