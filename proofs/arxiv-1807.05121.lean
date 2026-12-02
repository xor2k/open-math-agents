import OMAStatements.S_arxiv_1807_05121
import Mathlib

namespace OMA.S_arxiv_1807_05121

lemma h1 (n m : ℕ) : (n+4).choose (m+2) * ((m+2)*(m+1)) = (n+4)*(n+3) * (n+2).choose m := by
  have a := Nat.add_one_mul_choose_eq (n+3) (m+1)
  have b := Nat.add_one_mul_choose_eq (n+2) m
  have a' : (n+4) * (n+3).choose (m+1) = (n+4).choose (m+2) * (m+2) := a
  have b' : (n+3) * (n+2).choose m = (n+3).choose (m+1) * (m+1) := b
  calc _ = ((n+4).choose (m+2) * (m+2)) * (m+1) := by ring
    _ = (n+4) * ((n+3).choose (m+1) * (m+1)) := by rw [← a']; ring
    _ = _ := by rw [← b']; ring

lemma h2 (d m : ℕ) : (m+d+2).choose m * ((d+2)*(d+1)) = (m+d+2)*(m+d+1) * (m+d).choose m := by
  have a := Nat.choose_mul_succ_eq (m+d+1) m
  have b := Nat.choose_mul_succ_eq (m+d) m
  have e1 : m + d + 1 + 1 - m = d + 2 := by omega
  have e2 : m + d + 1 - m = d + 1 := by omega
  rw [e1] at a
  rw [e2] at b
  have a' : (m+d+1).choose m * (m+d+2) = (m+d+2).choose m * (d+2) := a
  have b' : (m+d).choose m * (m+d+1) = (m+d+1).choose m * (d+1) := b
  calc _ = ((m+d+2).choose m * (d+2)) * (d+1) := by ring
    _ = (m+d+2) * ((m+d+1).choose m * (d+1)) := by rw [← a']; ring
    _ = _ := by rw [← b']; ring

end OMA.S_arxiv_1807_05121

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  intro k i hi hk
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i-1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d + 4 := ⟨k - (m+4), by omega⟩
  have hA := OMA.S_arxiv_1807_05121.h1 (m+d) m
  have hB := OMA.S_arxiv_1807_05121.h2 d m
  have hA' : (((m+d)+4).choose (m+2) : ℚ) * ((m+2)*(m+1)) = ((m+d)+4)*((m+d)+3) * ((m+d)+2).choose m := by exact_mod_cast hA
  have hB' : ((m+d+2).choose m : ℚ) * ((d+2)*(d+1)) = (m+d+2)*(m+d+1) * (m+d).choose m := by exact_mod_cast hB
  have c1 : m + d + 4 - 2 = m + d + 2 := by omega
  have c2 : m + d + 4 - 4 = m + d := by omega
  have c4 : m + 1 - 1 = m := by omega
  unfold OMA.S_arxiv_1807_05121.betaSchreyer OMA.S_arxiv_1807_05121.rankN OMA.S_arxiv_1807_05121.coeffA
  rw [c1, c2, c4]
  have c5 : m + 1 + 1 = m + 2 := rfl
  rw [c5]
  generalize ((m+d+4).choose (m+2) : ℚ) = x at *
  generalize ((m+d+2).choose m : ℚ) = y at *
  generalize ((m+d).choose m : ℚ) = z at *
  push_cast
  have p1 : (m:ℚ) + 1 + 1 ≠ 0 := by positivity
  have p2 : (m:ℚ) + d + 4 - 1 ≠ 0 := by ring_nf; positivity
  have p3 : (m:ℚ) + d + 4 - (m + 1) - 1 ≠ 0 := by ring_nf; positivity
  have p4 : (m:ℚ) + d + 4 ≠ 0 := by positivity
  constructor
  · field_simp
    ring_nf
    ring_nf at hA'
    nlinarith [hA']
  · field_simp
    ring_nf
    ring_nf at hB'
    linear_combination (-z) * hB'


