import OMAStatements.S_mo_25759

-- adapted from `cut_sound` in proofs/mo-15242.lean
/-- A function that agrees across every edge is constant on each connected component. -/
private lemma eq_of_reachable {V A : Type} {G : SimpleGraph V} {f : V → A}
    (hEdge : ∀ ⦃u v⦄, G.Adj u v → f u = f v) {x y : V}
    (hReach : G.Reachable x y) : f x = f y := by
  have hPath := (G.reachable_iff_reflTransGen x y).mp hReach
  clear hReach
  induction hPath with
  | refl => rfl
  | tail _ hAdj ih => exact ih.trans (hEdge hAdj)

theorem OMA.solution : type_of% @OMA.S_mo_25759.main := by
  intro V G x y
  constructor
  · intro hReach s t hProb
    have hEdge ⦃u v : V⦄ (hAdj : G.Adj u v) : s u - t u = s v - t v := by
      have hInv := hProb hAdj
      rw [one_div, one_div, inv_inj] at hInv
      have hDiff := Real.exp_injective (add_left_cancel hInv)
      exact (sub_eq_sub_iff_sub_eq_sub.mp hDiff).symm
    exact sub_eq_sub_iff_sub_eq_sub.mpr
      (eq_of_reachable (f := fun v => s v - t v) hEdge hReach)
  · classical
    intro hDetermined
    by_contra hUnreachable
    -- Shifting the component of x preserves every observed edge difference.
    let t : V → ℝ := fun v => if G.Reachable x v then 1 else 0
    have hProb : ∀ ⦃u v⦄, G.Adj u v →
        1 / (1 + Real.exp (0 - 0)) = 1 / (1 + Real.exp (t v - t u)) := by
      intro u v hAdj
      have hSame : G.Reachable x u ↔ G.Reachable x v :=
        ⟨fun hu => hu.trans hAdj.reachable, fun hv => hv.trans hAdj.symm.reachable⟩
      have hEqual : t u = t v := by simp only [t, hSame]
      simp only [hEqual, sub_self]
    have hDiff := hDetermined (fun _ => 0) t hProb
    norm_num [t, hUnreachable] at hDiff
