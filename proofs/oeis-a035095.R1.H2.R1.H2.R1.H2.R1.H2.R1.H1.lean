import OMAReductions.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  6 ≤ p ∧ p ≤ n ∧ P (p*n+1)

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (455+3*(25*j+i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0006001200200006000e000f0008000600060006000e00090008000c00080009000800060014000800060009000600060006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00060008000f00060006000e000800080006001a0006000c000c000e0006000600090006000900060006000c0006000c0006, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 2) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1

theorem OMA.solution : OMA.R_oeis_a035095_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ hr _
  let a := (n-455)/3
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 455+3*(25*(a/25)+(a%25)) = n by omega] at h
  exact ⟨_,h.1,h.2.1,ok _ h.2.2⟩
