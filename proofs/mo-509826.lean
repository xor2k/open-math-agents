import OMAStatements.S_mo_509826

open OMA.S_mo_509826
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_509826.main := by
  classical
  intro U hU
  choose d hd_pos hd_sub using hU
  let play (n : ℕ) (s p : ℚ) : ℚ :=
    if hs : 0 < s then min (p / 2) (d n s hs / 4) else p / 2
  have hplay (n : ℕ) (s p : ℚ) (hs : 0 < s) :
      play n s p = min (p / 2) (d n s hs / 4) := by
    exact dif_pos hs
  refine ⟨play, ?_, ?_⟩
  · intro n s p hs hp
    rw [hplay n s p hs]
    constructor
    · exact lt_min (by positivity) (div_pos (hd_pos n s hs) (by norm_num))
    · exact (min_le_left _ _).trans_lt (by linarith)
  intro s a b p hs0 hp0 ha hb hs hp
  have hstep (n : ℕ) : s n < s (n + 1) := by
    rw [hs n]
    linarith [(hb n).1, (hb n).2]
  have hs_pos (n : ℕ) : 0 < s n := by
    induction n with
    | zero => exact hs0
    | succ n ih => exact ih.trans (hstep n)
  have ha_p (n : ℕ) : a n ≤ p n / 2 := by
    rw [ha n, hplay n (s n) (p n) (hs_pos n)]
    exact min_le_left _ _
  have ha_d (n : ℕ) : a n ≤ d n (s n) (hs_pos n) / 4 := by
    rw [ha n, hplay n (s n) (p n) (hs_pos n)]
    exact min_le_right _ _
  let t (n : ℕ) : ℚ := s n + 2 * p n
  have hst (n : ℕ) : s n ≤ t n := by
    have hp_pos : 0 < p n := by
      cases n with
      | zero => exact hp0
      | succ k =>
        rw [hp k]
        exact (hb k).1
    dsimp [t]
    linarith
  have ht_anti : Antitone t := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [t]
    rw [hs n, hp n]
    linarith [(hb n).2, ha_p n]
  have hs_mono : Monotone s :=
    monotone_nat_of_le_succ fun n => (hstep n).le
  have hbound (n k : ℕ) : s k ≤ t n := by
    rcases le_total k n with hkn | hnk
    · exact (hs_mono hkn).trans (hst n)
    · exact (hst k).trans (ht_anti hnk)
  let f (n : ℕ) : ℝ := (s n : ℝ)
  have hf_mono : Monotone f := by
    intro k n hkn
    dsimp [f]
    exact_mod_cast hs_mono hkn
  have hf_bound (n k : ℕ) : f k ≤ (t n : ℝ) := by
    dsimp [f]
    exact_mod_cast hbound n k
  have hf_bdd : BddAbove (Set.range f) := by
    refine ⟨(t 0 : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hf_bound 0 k
  refine ⟨(⨆ k, f k), ?_, tendsto_atTop_ciSup hf_mono hf_bdd⟩
  apply Set.mem_iInter.mpr
  intro n
  apply hd_sub n (s n) (hs_pos n)
  constructor
  · have hlt : (s n : ℝ) < f (n + 1) := by
      dsimp [f]
      exact_mod_cast hstep n
    exact hlt.trans_le (le_ciSup hf_bdd (n + 1))
  · have hlt : t (n + 1) < s n + d n (s n) (hs_pos n) := by
      dsimp [t]
      rw [hs n, hp n]
      linarith [(hb n).2, ha_d n]
    have hlt_real : (t (n + 1) : ℝ) < ((s n + d n (s n) (hs_pos n) : ℚ) : ℝ) := by
      exact_mod_cast hlt
    exact lt_of_le_of_lt (ciSup_le (hf_bound (n + 1))) hlt_real
