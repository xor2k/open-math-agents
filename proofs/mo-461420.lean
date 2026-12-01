import OMAStatements.S_mo_461420

open OMA.S_mo_461420

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma table_zero (x y : Copies V) : metricTable G x y = 0 ↔ x = y := by
  unfold metricTable
  split_ifs <;> simp_all

private lemma table_symm (x y : Copies V) : metricTable G x y = metricTable G y x := by
  by_cases h : x = y
  · subst y
    rfl
  have hadj : (y.1 = x.1 ∧ G.Adj y.2 x.2) ↔ (x.1 = y.1 ∧ G.Adj x.2 y.2) :=
    and_congr eq_comm (G.adj_comm y.2 x.2)
  simp only [metricTable, if_neg h, if_neg (Ne.symm h), hadj]

private lemma table_le_two (x y : Copies V) : metricTable G x y ≤ 2 := by
  unfold metricTable
  split_ifs <;> omega

private lemma table_triangle (x y z : Copies V) :
    metricTable G x z ≤ metricTable G x y + metricTable G y z := by
  by_cases hxy : x = y
  · subst y
    simp [metricTable]
  by_cases hyz : y = z
  · subst z
    simp [metricTable]
  have hp : metricTable G x y ≠ 0 := fun h => hxy ((table_zero G x y).mp h)
  have hq : metricTable G y z ≠ 0 := fun h => hyz ((table_zero G y z).mp h)
  have hbound := table_le_two G x z
  omega

private lemma table_le_one (x y : Copies V) :
    metricTable G x y ≤ 1 ↔ x.1 = y.1 ∧ (x.2 = y.2 ∨ G.Adj x.2 y.2) := by
  by_cases h : x = y
  · subst y
    simp [metricTable]
  simp only [metricTable, if_neg h]
  by_cases hadj : x.1 = y.1 ∧ G.Adj x.2 y.2
  · simp [hadj]
  · rw [if_neg hadj]
    constructor
    · omega
    · rintro ⟨hi, hv | hv⟩
      · exact (h (Prod.ext hi hv)).elim
      · exact (hadj ⟨hi, hv⟩).elim

private lemma exists_dominating_of_doubles [Nonempty V] {k : ℕ}
    (h : doublesAtMost (metricTable G) ((Fintype.card V + 1) * k)) :
    ∃ D : Finset V, D.card ≤ k ∧ dominates G D := by
  obtain ⟨v⟩ := ‹Nonempty V›
  -- The radius-two ball is the whole space, and radius-one balls stay in one copy.
  obtain ⟨centers, hcard, hcover⟩ := h (0, v) 2 (by norm_num)
  obtain ⟨i, -, hi⟩ := Finset.exists_card_fiber_le_of_card_le_mul
    (s := centers) (t := (Finset.univ : Finset (Fin (Fintype.card V + 1))))
    (f := Prod.fst) (n := k) Finset.univ_nonempty (by simpa using hcard)
  refine ⟨(centers.filter fun y => y.1 = i).image Prod.snd,
    Finset.card_image_le.trans hi, ?_⟩
  intro x
  have hx : (metricTable G (0, v) (i, x) : ℝ) ≤ 2 := by
    exact_mod_cast table_le_two G (0, v) (i, x)
  obtain ⟨y, hy, hyx⟩ := hcover (i, x) hx
  have hyx' : (metricTable G y (i, x) : ℝ) ≤ 1 :=
    hyx.trans_eq (by norm_num)
  have hd : metricTable G y (i, x) ≤ 1 := by exact_mod_cast hyx'
  obtain ⟨hyi, hyv⟩ := (table_le_one G y (i, x)).mp hd
  exact ⟨y.2, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyi⟩, rfl⟩, hyv⟩

private lemma doubles_of_exists_dominating {k : ℕ}
    (h : ∃ D : Finset V, D.card ≤ k ∧ dominates G D) :
    doublesAtMost (metricTable G) ((Fintype.card V + 1) * k) := by
  obtain ⟨D, hDcard, hdom⟩ := h
  intro c r hr
  by_cases hsmall : r < 2
  · -- Below radius two, one center per vertex of the current copy suffices.
    obtain ⟨v, hv, _⟩ := hdom c.2
    have hk : 1 ≤ k := (Finset.card_pos.mpr ⟨v, hv⟩).trans_le hDcard
    have hbound : Fintype.card V ≤ (Fintype.card V + 1) * k := calc
      Fintype.card V ≤ Fintype.card V + 1 := Nat.le_succ _
      _ ≤ (Fintype.card V + 1) * k := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Fintype.card V + 1) hk
    refine ⟨({c.1} : Finset _).product Finset.univ, by simpa using hbound, ?_⟩
    intro x hx
    have hlt : metricTable G c x < 2 := by exact_mod_cast (hx.trans_lt hsmall)
    have hle : metricTable G c x ≤ 1 := by omega
    have hcopy := ((table_le_one G c x).mp hle).1
    refine ⟨x, Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hcopy.symm, Finset.mem_univ x.2⟩, ?_⟩
    simpa [metricTable] using div_nonneg hr (by norm_num : (0 : ℝ) ≤ 2)
  · -- At radius two and above, a dominating set in each copy covers the whole space.
    refine ⟨Finset.univ.product D, ?_, ?_⟩
    · simpa using Nat.mul_le_mul_left (Fintype.card V + 1) hDcard
    · intro x _
      obtain ⟨y, hy, hyx⟩ := hdom x.2
      refine ⟨(x.1, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩, ?_⟩
      have hle : metricTable G (x.1, y) x ≤ 1 :=
        (table_le_one G (x.1, y) x).mpr ⟨rfl, hyx⟩
      have hreal : (metricTable G (x.1, y) x : ℝ) ≤ 1 := by exact_mod_cast hle
      exact hreal.trans (by linarith [le_of_not_gt hsmall])

end

theorem OMA.solution : type_of% @OMA.S_mo_461420.main := by
  intro V _ _ _ G _
  refine ⟨table_zero G, table_symm G, table_triangle G, fun k => Iff.intro ?_ ?_⟩
  · exact exists_dominating_of_doubles G
  · exact doubles_of_exists_dominating G
