import OMAStatements.S_oeis_a236269

namespace OMA.A236269

open OMA.S_oeis_a236269

/-- The next term exceeds the head and avoids completing a progression with two earlier terms. -/
private lemma nxt_spec (L : List ℕ) (hL : ∀ x ∈ L, x ≤ L.headD 0) :
    L.headD 0 < nxt L ∧ ∀ x ∈ L, ∀ y ∈ L, x + nxt L ≠ 2 * y := by
  unfold nxt
  cases h : (List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
      (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) with
  | none =>
    simp only [Option.getD_none]
    refine ⟨by omega, fun x _ y hy => ?_⟩
    have := hL y hy
    omega
  | some m =>
    simp only [Option.getD_some]
    have hstart := List.left_le_of_mem_range' (List.mem_of_find?_eq_some h)
    refine ⟨by omega, fun x hx y hy => ?_⟩
    have hpass : L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y))) = true :=
      List.find?_some (p := fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) h
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpass x hx) y hy)

private lemma terms_le_head (n : ℕ) : ∀ x ∈ terms n, x ≤ (terms n).headD 0 := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    intro x hx
    rw [terms, List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (ih x hx).trans (nxt_spec (terms n) ih).1.le

private lemma terms_no_ap (n : ℕ) :
    ∀ {x y z : ℕ}, x ∈ terms n → y ∈ terms n → z ∈ terms n →
      x < y → y < z → x + z ≠ 2 * y := by
  induction n with
  | zero => simp [terms]; omega
  | succ n ih =>
    intro x y z hx hy hz hxy hyz
    have h := nxt_spec (terms n) (terms_le_head n)
    change x ∈ nxt (terms n) :: terms n at hx
    change y ∈ nxt (terms n) :: terms n at hy
    change z ∈ nxt (terms n) :: terms n at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.2 x ((List.mem_cons.mp hx).resolve_left (by omega))
        y ((List.mem_cons.mp hy).resolve_left (by omega))
    · have hzlt := lt_of_le_of_lt (terms_le_head n z hz) h.1
      exact ih ((List.mem_cons.mp hx).resolve_left (by omega))
        ((List.mem_cons.mp hy).resolve_left (by omega)) hz hxy hyz

private lemma s_lt_s_succ (n : ℕ) : s n < s (n + 1) := by
  cases n with
  | zero => decide
  | succ n => exact (nxt_spec (terms n) (terms_le_head n)).1

private lemma s_mem_terms (n i : ℕ) (hi : i ≤ n + 1) : s i ∈ terms n := by
  induction n with
  | zero =>
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  | succ n ih =>
    rw [terms]
    by_cases h : i = n + 2
    · subst i
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private lemma s_no_ap {x y z : ℕ} (hx : x ∈ Set.range s) (hy : y ∈ Set.range s)
    (hz : z ∈ Set.range s) (hxy : x < y) (hyz : y < z) : x + z ≠ 2 * y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  exact terms_no_ap (i + j + k) (s_mem_terms _ i (by omega)) (s_mem_terms _ j (by omega))
    (s_mem_terms _ k (by omega)) hxy hyz

end OMA.A236269

open OMA.S_oeis_a236269 OMA.A236269 in
/-- Bounded gaps give a finite coloring of blocks by the offset of a term in each block. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a236269.main := by
  classical
  rintro ⟨B, hB⟩
  have hgap (n : ℕ) : s (n + 1) - s n ≤ B := by
    have h := hB (show a (n + 1) ∈ a '' Set.Ici 1 from ⟨n + 1, by simp, rfl⟩)
    simpa [a] using h
  have hindex (n : ℕ) : n ≤ s n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := s_lt_s_succ n
      omega
  have hcover (t : ℕ) : ∃ j : Fin (B + 1), t + (j : ℕ) ∈ Set.range s := by
    have hex : ∃ n, t ≤ s n := ⟨t, hindex t⟩
    have hupper := Nat.find_spec hex
    have hoffset : s (Nat.find hex) - t ≤ B := by
      cases hmin : Nat.find hex with
      | zero => simp [s]
      | succ n =>
        have hprev := Nat.find_min hex (m := n) (by omega)
        have := hgap n
        omega
    exact ⟨⟨s (Nat.find hex) - t, Nat.lt_succ_of_le hoffset⟩, Nat.find hex, by
      change s (Nat.find hex) = t + (s (Nat.find hex) - t)
      omega⟩
  choose color hcolor using fun n : ℕ => hcover (n * (B + 1))
  -- The monochromatic progression step is adapted from `exists_interval` in proofs/Erdos138.erdos_138.variants.quotient.R1.H1.lean.
  obtain ⟨d, hd, b, c, hc⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range 3) color
  let start := b * (B + 1) + (c : ℕ)
  let step := (d : ℕ) * (B + 1)
  have hmem (i : ℕ) (hi : i < 3) : start + i * step ∈ Set.range s := by
    have hmono : color ((d : ℕ) * i + b) = c := by
      exact hc i (Finset.mem_range.mpr hi)
    have h := hcolor ((d : ℕ) * i + b)
    rw [hmono] at h
    convert h using 1
    dsimp [start, step]
    ring
  have hpos : 0 < step := Nat.mul_pos hd (Nat.succ_pos _)
  exact s_no_ap (hmem 0 (by decide)) (hmem 1 (by decide)) (hmem 2 (by decide))
    (by omega) (by omega) (by omega)
