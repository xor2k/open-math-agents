import OMAStatements.S_oeis_a389940
open OMA.S_oeis_a389940

namespace OMA.A389940

def radii (A B R : ℕ) : Fin 4 → ℕ := ![A, B, R, R]

lemma admissible_of_coords (A B R : ℕ) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R)
    (hg : Finset.univ.gcd (radii A B R) = 1) (p q : ℝ)
    (hp : (R : ℝ)^2 + p^2 = 4 * (A : ℝ) * (R : ℝ))
    (hq : (R : ℝ)^2 + q^2 = 4 * (B : ℝ) * (R : ℝ))
    (hpq : (p - q)^2 = 4 * (A : ℝ) * (B : ℝ)) :
    B ∈ admissibleRadii := by
  refine ⟨radii A B R, ?_, hg, ⟨1, rfl⟩, ![0, 0, (R : ℝ), -(R : ℝ)],
    ![p, q, 0, 0], ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [radii, Fin.isValue] <;> linarith

lemma gcd_of_coprime (A B R : ℕ) (h : Nat.Coprime B R) :
    Finset.univ.gcd (radii A B R) = 1 := by
  apply Nat.dvd_one.mp
  rw [← h.gcd_eq_one]
  apply Nat.dvd_gcd
  · exact Finset.gcd_dvd (f := radii A B R) (Finset.mem_univ (1 : Fin 4))
  · exact Finset.gcd_dvd (f := radii A B R) (Finset.mem_univ (2 : Fin 4))

lemma coprime_add_multiple (a b c : ℕ) (h : Nat.Coprime c b) :
    Nat.Coprime (a*b+c) b := by
  apply Nat.dvd_one.mp
  rw [← h.gcd_eq_one]
  have h₁ := Nat.gcd_dvd_left (a*b+c) b
  have h₂ := Nat.gcd_dvd_right (a*b+c) b
  have h₃ : Nat.gcd (a*b+c) b ∣ a*b := dvd_trans h₂ (dvd_mul_left b a)
  have h₄ := Nat.dvd_sub h₁ h₃
  rw [Nat.add_sub_cancel_left] at h₄
  exact Nat.dvd_gcd h₄ h₂

lemma radius_one (n : ℕ) (hn : 0 < n) :
    3 * n^2 + 3*n + 1 ∈ admissibleRadii := by
  let X := 3 * n^2 + 3*n + 1
  let R := 3*n^2
  have hX : 0 < X := by dsimp [X]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hg : Nat.Coprime X R := by
    have h : Nat.Coprime X (3*n) := by
      have he : X = (n+1)*(3*n)+1 := by dsimp [X]; ring
      rw [he]
      exact coprime_add_multiple _ _ _ (Nat.coprime_one_left _)
    dsimp [R]
    rw [show 3*n^2 = (3*n)*n by ring]
    exact h.mul_right (h.coprime_dvd_right (by exact dvd_mul_left n 3))
  change X ∈ admissibleRadii
  refine admissible_of_coords (R*X) X R (Nat.mul_pos hR hX) hX hR
    (gcd_of_coprime _ _ _ hg)
    (Real.sqrt 3 * (3*(n:ℝ)^2*(2*n+1))) (-(Real.sqrt 3 * n * (3*n+2))) ?_ ?_ ?_
  all_goals
    have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [R, X]
    push_cast
    ring_nf
    rw [hs]
    ring

lemma radius_two (k : ℕ) :
    3 * ((3*k+1)^2 + 3*(3*k+1) + 3) ∈ admissibleRadii := by
  let m := 3*k+1
  let X := m^2+3*m+3
  let A := m^2*X
  let B := 3*X
  let R := 3*m^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hg : Finset.univ.gcd (radii A B R) = 1 := by
    have hm3 : Nat.Coprime m 3 := by
      dsimp [m]
      rw [Nat.mul_comm 3 k]
      exact coprime_add_multiple _ _ _ (Nat.coprime_one_left _)
    have hmX : Nat.Coprime m X := by
      have he : X = (m+3)*m+3 := by dsimp [X]; ring
      rw [he]
      exact (coprime_add_multiple _ _ _ hm3.symm).symm
    have hX3 : Nat.Coprime X 3 := by
      have he : X = (m+1)*3+m^2 := by dsimp [X]; ring
      rw [he]
      exact coprime_add_multiple _ _ _ (hm3.pow_left 2)
    let d := Finset.univ.gcd (radii A B R)
    have hdA : d ∣ A :=
      Finset.gcd_dvd (f := radii A B R) (Finset.mem_univ (0 : Fin 4))
    have hdB : d ∣ B :=
      Finset.gcd_dvd (f := radii A B R) (Finset.mem_univ (1 : Fin 4))
    have hdR : d ∣ R :=
      Finset.gcd_dvd (f := radii A B R) (Finset.mem_univ (2 : Fin 4))
    have hd3 : d ∣ 3 := by
      have h := Nat.dvd_gcd hdB hdR
      change d ∣ Nat.gcd (3*X) (3*m^2) at h
      rw [Nat.gcd_mul_left, (hmX.pow_left 2).symm.gcd_eq_one, Nat.mul_one] at h
      exact h
    apply Nat.dvd_one.mp
    rw [← ((hm3.pow_left 2).mul_left hX3).gcd_eq_one]
    exact Nat.dvd_gcd hdA hd3
  change B ∈ admissibleRadii
  refine admissible_of_coords A B R hA hB hR hg
    (Real.sqrt 3 * ((m:ℝ)^2*(2*m+3))) (-(3*Real.sqrt 3 * m * (m+2))) ?_ ?_ ?_
  all_goals
    have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [A, B, R, X]
    push_cast
    ring_nf
    rw [hs]
    ring

end OMA.A389940

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389940.main) := by
  classical
  rintro ⟨_, h⟩
  obtain ⟨N, hN⟩ := h 2
  let n := 3*N+2
  let a := 3*n^2+3*n+1
  have ha : a ∈ admissibleRadii := OMA.A389940.radius_one n (by dsimp [n]; positivity)
  have he : a+2 = 3 * ((3*N+1)^2 + 3*(3*N+1) + 3) := by dsimp [a, n]; ring
  have hb : a+2 ∈ admissibleRadii := he ▸ OMA.A389940.radius_two N
  have hNa : N ≤ a := by
    dsimp [a, n]
    nlinarith
  have hex : ∃ b, a < b ∧ b ∈ admissibleRadii := ⟨a+2, by omega, hb⟩
  let b := Nat.find hex
  obtain ⟨hab, hbs⟩ := Nat.find_spec hex
  have hle : b ≤ a+2 := Nat.find_min' hex ⟨by omega, hb⟩
  have hd : Disjoint (Set.Ioo a b) admissibleRadii := by
    apply Set.disjoint_left.mpr
    intro c hc hcs
    exact (not_lt_of_ge (Nat.find_min' hex ⟨hc.1, hcs⟩)) hc.2
  have hh := hN a b hNa hab ha hbs hd
  omega
