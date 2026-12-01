import OMAStatements.S_mo_466406

theorem OMA.solution : type_of% @OMA.S_mo_466406.main := by
  classical
  intro X A _ _ G rigid u hu hnoncomm hAdj
  let d (x y : X) : ℝ := if x = y then 0 else if G.Adj x y then 1 else 2
  have adj_iff_dist_one (x y : X) : G.Adj x y ↔ d x y = 1 := by
    by_cases h : G.Adj x y
    · simp [d, h, h.ne]
    · by_cases hxy : x = y <;> simp [d, h, hxy]
  let m : MetricSpace X :=
    { dist := d
      dist_self := fun x => by simp [d]
      dist_comm := fun x y => by simp only [d, eq_comm, G.adj_comm]
      dist_triangle := fun x y z => by
        by_cases hxy : x = y
        · subst y
          simp [d]
        by_cases hyz : y = z
        · subst z
          simp [d]
        have lower (a b : X) (hab : a ≠ b) : 1 ≤ d a b := by
          simp only [d, if_neg hab]
          split_ifs <;> norm_num
        have upper : d x z ≤ 2 := by
          unfold d
          split_ifs <;> norm_num
        linarith [lower x y hxy, lower y z hyz]
      eq_of_dist_eq_zero := by
        intro x y h
        by_contra hxy
        simp only [d, if_neg hxy] at h
        split_ifs at h <;> norm_num at h }
  refine ⟨m, ?_, u, hu, hnoncomm, ?_⟩
  · intro f x
    let g : G ≃g G :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro a b
          change G.Adj (f a) (f b) ↔ G.Adj a b
          have hd : d (f a) (f b) = d a b := f.dist_eq a b
          rw [adj_iff_dist_one, adj_iff_dist_one, hd] }
    exact rigid g x
  · intro i j k l hdist
    change d i k ≠ d j l at hdist
    by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · subst l
        exact (hdist (by simp [d])).elim
      · exact hu.rowOrth i j l hjl
    · by_cases hjl : j = l
      · subst l
        exact hu.colOrth i k j hik
      · apply hAdj i j k l
        intro h
        exact hdist (by simp [d, hik, hjl, h])
