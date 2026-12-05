import OMAStatements.S_mo_373895

open OMA.S_mo_373895

private lemma mo373895_vertex_pos (n : ℕ) : 0 < (vertex n : ℝ) := by
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

private lemma mo373895_vertex_anti : Antitone vertex := by
  intro m n h
  change 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1)
  apply one_div_le_one_div_of_le (by positivity)
  have hc : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

private lemma mo373895_small (x : X) (hx : p < x) : ∃ n, vertex n < x := by
  change 0 < (x : ℝ) at hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x : ℝ))
  refine ⟨n, ?_⟩
  change 1 / ((n : ℝ) + 1) < (x : ℝ)
  have h : 1 / (x : ℝ) < (n : ℝ) + 1 := by linarith
  simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (by positivity : 0 < 1 / (x : ℝ)) h

private lemma mo373895_p_min (x : X) : p ≤ x := x.property.1

private lemma mo373895_stage_ge {n : ℕ} (a : Stage n) : vertex n ≤ a.val := by
  obtain ⟨x, hx⟩ := a.property
  rw [← hx]
  exact le_max_left _ _

private lemma mo373895_comp {m n : ℕ} (h : m ≤ n) (x : X) :
    q m (q n x) = q m x := by
  unfold q
  rw [← max_assoc, max_eq_left (mo373895_vertex_anti h)]

private noncomputable def mo373895_map (x : X) : Limit :=
  ⟨fun n => ⟨q n x, ⟨x, rfl⟩⟩, fun n => mo373895_comp (Nat.le_succ n) x⟩

private lemma mo373895_coords (z : Limit) (m k : ℕ) :
    q m (z.val (m + k)).val = (z.val m).val := by
  induction k with
  | zero =>
      exact max_eq_right (mo373895_stage_ge (z.val m))
  | succ k ih =>
      change q m (z.val ((m + k) + 1)).val = _
      rw [← mo373895_comp (Nat.le_add_right m k) (z.val ((m + k) + 1)).val,
        z.property (m + k), ih]

private lemma mo373895_inj : Function.Injective mo373895_map := by
  intro x y heq
  have aux (a b : X) (hab : a < b) (h : mo373895_map a = mo373895_map b) : False := by
    obtain ⟨n, hn⟩ := mo373895_small b ((mo373895_p_min a).trans_lt hab)
    have hc : q n a = q n b := congrArg (fun z : Limit => (z.val n).val) h
    change max (vertex n) a = max (vertex n) b at hc
    rw [max_eq_right hn.le] at hc
    exact (max_lt hn hab).ne hc
  rcases lt_trichotomy x y with h | h | h
  · exact (aux x y h heq).elim
  · exact h
  · exact (aux y x h heq.symm).elim

private lemma mo373895_surj : Function.Surjective mo373895_map := by
  classical
  intro z
  by_cases h : ∃ n, vertex n < (z.val n).val
  · obtain ⟨n, hn⟩ := h
    refine ⟨(z.val n).val, Subtype.ext (funext fun m => Subtype.ext ?_)⟩
    change q m (z.val n).val = (z.val m).val
    by_cases hmn : m ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact mo373895_coords z m k
    · have hnm : n ≤ m := (lt_of_not_ge hmn).le
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have hc := mo373895_coords z n k
      change max (vertex n) (z.val (n + k)).val = (z.val n).val at hc
      have hg : vertex n ≤ (z.val (n + k)).val := by
        by_contra! hlt
        rw [max_eq_left hlt.le] at hc
        exact hn.ne hc
      rw [max_eq_right hg] at hc
      rw [← hc]
      exact max_eq_right (mo373895_stage_ge _)
  · refine ⟨p, Subtype.ext (funext fun m => Subtype.ext ?_)⟩
    change max (vertex m) p = (z.val m).val
    rw [max_eq_left (mo373895_p_min _)]
    exact le_antisymm (mo373895_stage_ge _) (le_of_not_gt (fun hm => h ⟨m, hm⟩))

private lemma mo373895_cont : Continuous mo373895_map := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply Continuous.subtype_mk
  exact continuous_const.max continuous_id

private lemma mo373895_compact_connected (n : ℕ) : IsCompact (K n) ∧ IsConnected (K n) := by
  constructor
  · exact (isClosed_Iic : IsClosed (Set.Iic (vertex n))).isCompact
  · let f : Set.Icc (0 : ℝ) (vertex n : ℝ) → X :=
      fun x => ⟨x.val, x.property.1, x.property.2.trans (vertex n).property.2⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hr : Set.range f = K n := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property.2
      · intro hx
        exact ⟨⟨x.val, x.property.1, hx⟩, Subtype.ext rfl⟩
    rw [← hr]
    have hi : IsConnected (Set.Icc (0 : ℝ) (vertex n : ℝ)) :=
      isConnected_Icc (mo373895_vertex_pos n).le
    letI : ConnectedSpace (Set.Icc (0 : ℝ) (vertex n : ℝ)) := by
      first | exact hi.connectedSpace | exact isConnected_iff_connectedSpace.mp hi | exact?
    exact isConnected_range hf

private lemma mo373895_p_ne_vertex (n : ℕ) :
    (⟨p, Or.inl rfl⟩ : V) ≠ ⟨vertex n, Or.inr ⟨n, rfl⟩⟩ := by
  intro h
  have he := congrArg (fun x : V => (x.val : ℝ)) h
  change (0 : ℝ) = (vertex n : ℝ) at he
  exact (mo373895_vertex_pos n).ne he

theorem OMA.solution : type_of% @OMA.S_mo_373895.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hc, hd⟩ := mo373895_compact_connected n
    exact ⟨hc, hd, fun x hx => le_trans hx (mo373895_vertex_anti (Nat.le_succ n))⟩
  · ext x
    rw [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := mo373895_small x (lt_of_le_of_ne (mo373895_p_min x) (Ne.symm hne))
      exact (not_le_of_gt hn) (h n)
    · rintro rfl n
      exact mo373895_p_min _
  · intro n x y
    change max (vertex n) x = max (vertex n) y ↔ x = y ∨ (x ≤ vertex n ∧ y ≤ vertex n)
    by_cases hx : x ≤ vertex n <;> by_cases hy : y ≤ vertex n
    · simp [hx, hy]
    · have hne : x ≠ y := fun h => hy (h ▸ hx)
      have hnv : vertex n ≠ y := fun h => hy h.ge
      simp [max_eq_left hx, max_eq_right (le_of_not_ge hy), hy, hne, hnv]
    · have hne : x ≠ y := fun h => hx (h.symm ▸ hy)
      have hnv : x ≠ vertex n := fun h => hx h.le
      simp [max_eq_right (le_of_not_ge hx), max_eq_left hy, hx, hne, hnv]
    · simp [max_eq_right (le_of_not_ge hx), max_eq_right (le_of_not_ge hy), hx]
  · let e := Equiv.ofBijective mo373895_map ⟨mo373895_inj, mo373895_surj⟩
    have he : Continuous e := mo373895_cont
    have hc : IsClosedMap e := by
      first | exact he.isClosedMap | exact?
    have hs : Continuous e.symm := by
      rw [continuous_iff_isClosed]
      intro s hs
      have hh : e.symm ⁻¹' s = e '' s := by
        ext y
        constructor
        · intro hy
          exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩
          change e.symm (e x) ∈ s
          simpa only [Equiv.symm_apply_apply] using hx
      rw [hh]
      exact hc s hs
    exact ⟨⟨e, he, hs⟩, fun x n => rfl⟩
  · refine ⟨⟨⟨id, continuous_id⟩, rfl, ?_⟩⟩
    apply Subtype.ext
    norm_num [vertex]
  · rw [cycle, Finsupp.sum_sub_index]
    · simp
    · intros
      rfl
  · let f : (V →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply ⟨p, Or.inl rfl⟩
    have hb : Submodule.span ℤ (Set.range boundary) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      simp [f, boundary, Finsupp.single_eq_of_ne, mo373895_p_ne_vertex]
    intro hc
    have hz : f cycle = 0 := LinearMap.mem_ker.mp (hb hc)
    simp [f, cycle, Finsupp.single_eq_of_ne, mo373895_p_ne_vertex] at hz
