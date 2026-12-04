import OMAStatements.S_mo_153929

open OMA.S_mo_153929

theorem OMA.solution : type_of% @OMA.S_mo_153929.main := by
  intro e B C _ _ j k hj hk
  rintro ⟨f, hfbot, hfinf, hfj⟩
  let n := (e.sup id).succ
  have hn : n ∉ e := by
    intro h
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  let p (b : Bool) : P :=
    ⟨{((n, 0), b)}, by
      intro i a c ha hc
      exact (congrArg Prod.snd (Finset.mem_singleton.mp ha)).trans
        (congrArg Prod.snd (Finset.mem_singleton.mp hc)).symm⟩
  have hdis : Disjoint (j (p false)) (j (p true)) := by
    apply hj
    rintro ⟨r, hrfalse, hrtrue⟩
    have hfalse : ((n, 0), false) ∈ (p false).val := Finset.mem_singleton_self _
    have htrue : ((n, 0), true) ∈ (p true).val := Finset.mem_singleton_self _
    exact Bool.false_ne_true (r.property (n, 0) false true (hrfalse hfalse) (hrtrue htrue))
  have hempty (b : Bool) : (restrict e (p b)).val.val = ∅ := by
    change ({((n, 0), b)} : Graph).filter (fun t => t.1.1 ∈ e) = ∅
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, ht⟩
    exact hn ht
  have heq : restrict e (p false) = restrict e (p true) := by
    apply Subtype.ext
    apply Subtype.ext
    exact (hempty false).trans (hempty true).symm
  apply hk (restrict e (p false))
  calc
    k (restrict e (p false)) = f (j (p false) ⊓ j (p true)) := by
      rw [hfinf, hfj, hfj, ← heq, inf_idem]
    _ = ⊥ := by rw [hdis.eq_bot, hfbot]
