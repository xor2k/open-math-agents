import OMAReductions.R_oeis_a027697_R2
import Mathlib

open OMA.S_oeis_a027697

private abbrev odiousPrime (p : ℕ) : Prop := p.Prime ∧ Odd (s2 p)

private abbrev evilPrime (p : ℕ) : Prop := p.Prime ∧ Even (s2 p)

private def odiousTable : Fin 30 → ℕ :=
  ![2, 7, 11, 13, 19, 31, 37, 41, 47, 59, 61, 67, 73, 79, 97,
    103, 107, 109, 127, 131, 137, 151, 157, 167, 173, 179, 181, 191, 193, 199]

private def evilTable : Fin 30 → ℕ :=
  ![3, 5, 17, 23, 29, 43, 53, 71, 83, 89, 101, 113, 139, 149, 163,
    197, 257, 263, 269, 277, 281, 293, 311, 317, 337, 347, 349, 353, 359, 373]

/-- Each entry qualifies and has exactly its index many qualifying predecessors.
The paired entries are ordered at every zero-based index except `1`. -/
private theorem table_correct : ∀ i : Fin 30,
    odiousPrime (odiousTable i) ∧ Nat.count odiousPrime (odiousTable i) = i.val ∧
    evilPrime (evilTable i) ∧ Nat.count evilPrime (evilTable i) = i.val ∧
    (i.val ≠ 1 → odiousTable i < evilTable i) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a027697_R2.H1 := by
  intro n hn hpos hne
  let i : Fin 30 := ⟨n - 1, by omega⟩
  obtain ⟨ho, hco, he, hce, hlt⟩ := table_correct i
  have ho' := Nat.nth_count ho
  have he' := Nat.nth_count he
  rw [hco] at ho'
  rw [hce] at he'
  change Nat.nth odiousPrime i.val < Nat.nth evilPrime i.val
  rw [ho', he']
  apply hlt
  change n - 1 ≠ 1
  omega
