import OMAStatements.S_mo_437994

namespace OMA.P_mo_437994

open OMA.S_mo_437994

private theorem mulOneSub_inert {s : ℕ} {f : List ℤ} (hs : N ≤ s)
    (hf : f.length = N) : mulOneSub s f = f := by
  apply List.ext_getElem
  · simp [mulOneSub, hf]
  · intro j hj h
    simp only [mulOneSub, List.getElem_map, List.getElem_range]
    rw [if_neg (by omega), sub_zero, List.getD_eq_getElem _ _ h]

private theorem divOneSub_inert {s : ℕ} {f : List ℤ} (hs : N ≤ s)
    (hf : f.length = N) : divOneSub s f = f := by
  apply List.ext_getElem
  · simp [divOneSub, hf]
  · intro j hj h
    simp only [divOneSub, List.getElem_map, List.getElem_range]
    rw [Nat.div_eq_of_lt (by omega)]
    simp [h]

private theorem length_fold {step : List ℤ → ℕ → List ℤ} {indices : List ℕ}
    {f : List ℤ} (hf : f.length = N) (hlen : ∀ g n, (step g n).length = N) :
    (indices.foldl step f).length = N :=
  List.foldlRecOn (motive := fun g => g.length = N) indices step hf
    fun g _ n _ => hlen g n

/-- A factor congruent to one modulo the truncation contributes nothing to the list. -/
private theorem fold_cutoff {step : List ℤ → ℕ → List ℤ} {f : List ℤ} {m : ℕ}
    (hm : m ≤ N) (hf : f.length = N) (hlen : ∀ g n, (step g n).length = N)
    (hstep : ∀ n ≥ m, ∀ g, g.length = N → step g n = g) :
    (List.range N).foldl step f = (List.range m).foldl step f := by
  have hsplit : List.range N = List.range m ++ List.range' m (N - m) := by
    simpa only [List.range_eq_range', Nat.zero_add, Nat.add_sub_of_le hm] using
      (List.range'_append_1 (s := 0) (m := m) (n := N - m)).symm
  rw [hsplit, List.foldl_append]
  apply List.foldlRecOn (motive := fun g => g = (List.range m).foldl step f)
  · rfl
  · intro g hg n hn
    have hn' : m ≤ n := (List.mem_range'_1.mp hn).1
    rw [hg, hstep n hn' _ (length_fold hf hlen)]

private theorem U_cutoff {i : ℕ} (hi : i ≤ 3) :
    U i = (List.range 29).foldl (fun f n => divOneSub (2 * (n + 1)) f)
      ((List.range 8).foldl (fun f n => mulOneSub (7 * (n + 1)) f)
        ((List.range 9).foldl
          (fun f n => mulOneSub (7 * n + 7 - i) (mulOneSub (7 * n + i) f)) one)) := by
  unfold U W
  have hone : one.length = N := by simp [one]
  rw [fold_cutoff (m := 9) (by decide) hone (by simp [mulOneSub])
      (fun n hn f hf => by
        have ha : 60 ≤ 7 * n + i := by omega
        have hb : 60 ≤ 7 * n + 7 - i := by omega
        rw [mulOneSub_inert ha hf, mulOneSub_inert hb hf])]
  have hprod := length_fold (indices := List.range 9) hone
    (by simp [mulOneSub] :
      ∀ f n, (mulOneSub (7 * n + 7 - i) (mulOneSub (7 * n + i) f)).length = N)
  rw [fold_cutoff (m := 8) (by decide) hprod (by simp [mulOneSub])
      (fun n hn f hf => mulOneSub_inert (show 60 ≤ 7 * (n + 1) by omega) hf)]
  rw [fold_cutoff (m := 29) (by decide)
      (length_fold hprod (by simp [mulOneSub])) (by simp [divOneSub])
      (fun n hn f hf => divOneSub_inert (show 60 ≤ 2 * (n + 1) by omega) hf)]

private theorem range_nine :
    List.range 9 = List.range' 0 4 ++ List.range' 4 4 ++ [8] := rfl

private theorem range_eight :
    List.range 8 = List.range' 0 4 ++ List.range' 4 4 := rfl

private theorem range_twenty_nine :
    List.range 29 =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 ++
        List.range' 16 4 ++ List.range' 20 4 ++ List.range' 24 4 ++ [28] := rfl

private def coefficients1 : List ℤ :=
  [1, -1, 1, -1, 2, -2, 2, -3, 4, -4, 5, -6, 8, -9, 10,
   -12, 15, -17, 19, -22, 27, -30, 34, -39, 46, -52, 58, -66, 77, -86,
   96, -109, 125, -139, 155, -174, 198, -220, 244, -273, 308, -341, 377, -420, 470,
   -519, 573, -635, 707, -779, 857, -946, 1049, -1152, 1264, -1392, 1536, -1683, 1843, -2022]

private def coefficients2 : List ℤ :=
  [1, 0, 0, 0, 1, -1, 1, -1, 2, -2, 2, -2, 4, -4, 4,
   -5, 7, -7, 8, -9, 12, -13, 14, -16, 21, -22, 24, -28, 34, -37,
   41, -46, 55, -60, 66, -74, 87, -95, 104, -117, 135, -147, 162, -180, 205,
   -225, 246, -273, 309, -337, 369, -408, 457, -499, 546, -601, 669, -730, 796, -874]

private def coefficients3 : List ℤ :=
  [1, 0, 1, -1, 1, -1, 2, -2, 3, -3, 4, -5, 6, -6, 8,
   -9, 11, -12, 15, -17, 20, -22, 26, -30, 35, -38, 45, -51, 58, -64,
   74, -83, 95, -105, 119, -134, 151, -166, 188, -210, 235, -259, 291, -323, 360,
   -396, 441, -489, 543, -595, 661, -730, 805, -883, 976, -1073, 1182, -1293, 1423, -1562]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- The three truncated products, expanded in increasing degree. -/
private theorem coefficient_values :
    U 1 = coefficients1 ∧ U 2 = coefficients2 ∧ U 3 = coefficients3 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [U_cutoff (i := 1) (by decide), U_cutoff (i := 2) (by decide),
      U_cutoff (i := 3) (by decide), range_nine, range_eight, range_twenty_nine,
      List.foldl_append]
    conv_lhs =>
      pattern List.foldl _ one _
      cbv
    repeat
      conv_lhs =>
        pattern List.foldl _ (_ :: _) _
        cbv
    rfl

end OMA.P_mo_437994

open OMA.P_mo_437994

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Truncated convolution gives the same coefficients on the two sides of the quartic. -/
theorem OMA.solution : type_of% @OMA.S_mo_437994.main := by
  obtain ⟨h₁, h₂, h₃⟩ := coefficient_values
  simp only [h₁, h₂, h₃, coefficients1, coefficients2, coefficients3]
  repeat
    conv in (OMA.S_mo_437994.mul (_ :: _) (_ :: _)) => cbv
  cbv
