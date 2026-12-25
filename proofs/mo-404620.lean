import OMAStatements.S_mo_404620

open OMA.S_mo_404620

theorem basis_of_det (a b : ℤ × ℤ) (hd : a.1 * b.2 - a.2 * b.1 = 1 ∨ a.1 * b.2 - a.2 * b.1 = -1) :
    ∀ v : ℤ × ℤ, ∃! c : ℤ × ℤ, v = c.1 • a + c.2 • b := by
  set D := a.1 * b.2 - a.2 * b.1 with hD
  have hD2 : D * D = 1 := by rcases hd with h | h <;> rw [h] <;> norm_num
  intro v
  refine ⟨(D * (v.1 * b.2 - v.2 * b.1), D * (a.1 * v.2 - a.2 * v.1)), ?_, ?_⟩
  · ext
    · simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]
      linear_combination (-v.1) * hD2
    · simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]
      linear_combination (-v.2) * hD2
  · rintro ⟨c1, c2⟩ hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2
    ext
    · show c1 = D * (v.1 * b.2 - v.2 * b.1)
      linear_combination (-D * b.2) * h1 + (D * b.1) * h2 - c1 * hD2
    · show c2 = D * (a.1 * v.2 - a.2 * v.1)
      linear_combination (D * a.2) * h1 + (-D * a.1) * h2 - c2 * hD2

theorem det_neg (p q r : ℤ) (hp : Even p) (hr : Even r)
    (hdet : p * r - q ^ 2 = 1 ∨ p * r - q ^ 2 = -1) : p * r - q ^ 2 = -1 := by
  rcases hdet with h | h
  · exfalso
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨R, rfl⟩ := hr
    rcases Int.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (1 : ℤ) = 2 * (2 * (P * R) - 2 * (m * m)) := by linear_combination -h
      omega
    · have : (2 : ℤ) = 4 * (P * R - m * m - m) := by linear_combination -h
      omega
  · exact h

theorem sq_eq_one_cases (q : ℤ) (h : q ^ 2 = 1) : q = 1 ∨ q = -1 := by
  have : (q - 1) * (q + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

theorem split_even : ∀ (N : ℕ) (p q r : ℤ), p.natAbs = N → Even p → Even r →
    p * r - q ^ 2 = -1 →
    ∃ a b : ℤ × ℤ, Q p q r a a = 0 ∧ Q p q r b b = 0 ∧
      (Q p q r a b = 1 ∨ Q p q r a b = -1) ∧
      (a.1 * b.2 - a.2 * b.1 = 1 ∨ a.1 * b.2 - a.2 * b.1 = -1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p q r hN hp hr hdet
  by_cases hp0 : p = 0
  · subst hp0
    have hq : q ^ 2 = 1 := by linarith
    obtain ⟨R, rfl⟩ := hr
    refine ⟨(1, 0), (-R * q, 1), by simp [Q], ?_, ?_, ?_⟩
    · simp only [Q]; linear_combination (-2 * R) * hq
    · simp only [Q]; rcases sq_eq_one_cases q hq with h | h <;> [left; right] <;> rw [h] <;> ring
    · left; ring
  · set k := q / p with hk
    set q' := q - k * p with hq'
    set r' := r - 2 * k * q + k ^ 2 * p with hr'
    have hmod : q % p = q' := by rw [hq', Int.emod_def]; ring
    have hq0 : 0 ≤ q' := hmod ▸ Int.emod_nonneg q hp0
    have hq1 : q' < |p| := by
      have h0 := Int.emod_lt q hp0
      rw [Int.natCast_natAbs] at h0
      exact hmod ▸ h0
    have hpr : p * r' = q' ^ 2 - 1 := by rw [hr', hq']; linear_combination hdet
    have hp2 : 2 ≤ |p| := by
      obtain ⟨P, hP⟩ := hp
      have hP0 : P ≠ 0 := by rintro rfl; simp at hP; exact hp0 hP
      rw [hP, show P + P = 2 * P by ring, abs_mul]
      have : 1 ≤ |P| := Int.one_le_abs hP0
      norm_num; linarith
    have habs : |p| * |r'| = |q' ^ 2 - 1| := by rw [← abs_mul, hpr]
    have hbound : |q' ^ 2 - 1| < |p| * |p| := by
      rw [abs_lt]; constructor <;> nlinarith
    have hlt : |r'| < |p| := by
      by_contra hcon
      push Not at hcon
      have : |p| * |p| ≤ |p| * |r'| := mul_le_mul_of_nonneg_left hcon (abs_nonneg p)
      linarith
    have hNlt : r'.natAbs < N := by
      rw [← hN]; zify; exact hlt
    have hr'even : Even r' := by
      obtain ⟨P, hP⟩ := hp
      obtain ⟨R, hR⟩ := hr
      exact ⟨R - k * q + k ^ 2 * P, by rw [hr', hP, hR]; ring⟩
    have hdet' : r' * p - q' ^ 2 = -1 := by linear_combination hpr
    obtain ⟨a, b, haa, hbb, hab, hd⟩ := ih _ hNlt r' q' p rfl hr'even hp hdet'
    have hT : ∀ y y' : ℤ × ℤ, Q p q r (y.2 - k * y.1, y.1) (y'.2 - k * y'.1, y'.1) = Q r' q' p y y' := by
      intro y y'
      simp only [Q, hr', hq']
      ring
    refine ⟨(a.2 - k * a.1, a.1), (b.2 - k * b.1, b.1), by rw [hT]; exact haa, by rw [hT]; exact hbb,
      by rw [hT]; exact hab, ?_⟩
    have e : (a.2 - k * a.1) * b.1 - a.1 * (b.2 - k * b.1) = -(a.1 * b.2 - a.2 * b.1) := by ring
    simp only
    rw [e]
    rcases hd with h | h <;> rw [h] <;> [right; left] <;> norm_num

theorem expand (p q r c1 c2 : ℤ) (a b : ℤ × ℤ) :
    Q p q r (c1 • a + c2 • b) (c1 • a + c2 • b) =
      c1 ^ 2 * Q p q r a a + 2 * (c1 * c2 * Q p q r a b) + c2 ^ 2 * Q p q r b b := by
  simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_404620.main := by
  intro p q r hdet
  refine ⟨⟨?_, ?_⟩, fun hp hr => det_neg p q r hp hr hdet⟩
  · rintro ⟨a, b, haa, hbb, -, hbasis⟩
    obtain ⟨c, hc, -⟩ := hbasis (1, 0)
    obtain ⟨d, hd, -⟩ := hbasis (0, 1)
    have e1 : Q p q r (1, 0) (1, 0) = p := by simp [Q]
    have e2 : Q p q r (0, 1) (0, 1) = r := by simp [Q]
    rw [hc, expand, haa, hbb] at e1
    rw [hd, expand, haa, hbb] at e2
    exact ⟨⟨c.1 * c.2 * Q p q r a b, by linarith⟩, ⟨d.1 * d.2 * Q p q r a b, by linarith⟩⟩
  · rintro ⟨hp, hr⟩
    obtain ⟨a, b, haa, hbb, hab, hd⟩ := split_even _ p q r rfl hp hr (det_neg p q r hp hr hdet)
    refine ⟨a, b, haa, hbb, ?_, basis_of_det a b hd⟩
    rcases hab with h | h <;> rw [h]
    · exact isUnit_one
    · exact isUnit_one.neg
