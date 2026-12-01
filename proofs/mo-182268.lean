import OMAStatements.S_mo_182268

open OMA.S_mo_182268 (usual weak)

theorem OMA.solution : type_of% @OMA.S_mo_182268.main := by
  intro d a Q N K hQ hN hK htol
  let M := (N + 1) * Q
  let T := 2 * K - 1
  change usual a Q N K ↔
    weak (Fin.cons (2 * Q - T) (fun i => 2 * M * a i)) (2 * Q * M) (M + N) T
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hQT : 0 < Q - T := by dsimp [T]; omega
  have hQN : Q * N < M := by dsimp [M]; nlinarith only [hQ]
  have hM : 0 < M := (mul_nonneg hQ.le hN).trans_lt hQN
  have h2M : 0 < 2 * M := by positivity

  -- The prepended coordinate restricts the witness to the interval (M, M + N].
  have head (w : ℤ) (hw : 1 ≤ w) (hwN : w ≤ M + N) :
      (∃ n : ℤ, |w * (2 * Q - T) - 2 * Q * M * n| < w * T) ↔ M < w := by
    constructor
    · rintro ⟨n, hn⟩
      rcases abs_lt.mp hn with ⟨hl, hr⟩
      have hn₁ : 1 ≤ n := by
        by_contra! h
        have hprod := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Q * M)
          (show n ≤ 0 by omega)
        have hwQT := mul_pos (show 0 < w by omega) hQT
        nlinarith only [hr, hprod, hwQT]
      apply (mul_lt_mul_iff_right₀ (show 0 < 2 * Q by positivity)).mp
      have hprod := mul_le_mul_of_nonneg_left hn₁ (by positivity : 0 ≤ 2 * Q * M)
      nlinarith only [hl, hprod]
    · intro hwM
      refine ⟨1, abs_lt.mpr ⟨?_, ?_⟩⟩
      · nlinarith only [mul_lt_mul_of_pos_left hwM (show 0 < 2 * Q by positivity)]
      · have hb := mul_le_mul_of_nonneg_left hwN hQT.le
        have hNT := mul_le_mul_of_nonneg_right (show Q - T ≤ Q by omega) hN
        have hMT := mul_le_mul_of_nonneg_left hT hM.le
        nlinarith only [hb, hNT, hMT, hQN]

  -- On this interval, the new tolerance lies strictly between
  -- the scaled errors for K - 1 and K.
  have error_lt (w x : ℤ) (hwM : M < w) (hwN : w ≤ M + N) :
      2 * M * |x| < w * T ↔ |x| < K := by
    have hNT : N * T < M := by
      calc
        N * T ≤ N * Q := mul_le_mul_of_nonneg_left (by omega) hN
        _ < M := by simpa [mul_comm] using hQN
    have hl : 2 * M * (K - 1) < w * T := by
      have hwT := mul_lt_mul_of_pos_right hwM (show 0 < T by omega)
      dsimp [T] at hwT
      nlinarith only [hwT, hM]
    have hr : w * T < 2 * M * K := by
      have hwT := mul_le_mul_of_nonneg_right hwN (show 0 ≤ T by omega)
      dsimp [T] at hwT hNT
      nlinarith only [hwT, hNT]
    constructor
    · intro hx
      exact (mul_lt_mul_iff_right₀ h2M).mp (hx.trans hr)
    · intro hx
      exact (mul_le_mul_of_nonneg_left (show |x| ≤ K - 1 by omega) h2M.le).trans_lt hl

  have coord (w b n : ℤ) :
      |w * (2 * M * b) - 2 * Q * M * n| =
        2 * M * |(w - M) * b - Q * (n - (N + 1) * b)| := by
    have h :
        w * (2 * M * b) - 2 * Q * M * n =
          2 * M * ((w - M) * b - Q * (n - (N + 1) * b)) := by
      dsimp [M]
      ring
    rw [h, abs_mul, abs_of_pos h2M]

  constructor
  · rintro ⟨u, hu, huN, ha⟩
    have hw : 1 ≤ M + u := by omega
    have hwN : M + u ≤ M + N := by omega
    have hwM : M < M + u := by omega
    refine ⟨M + u, hw, hwN, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (head (M + u) hw hwN).mpr hwM
    · obtain ⟨n, hn⟩ := ha j
      refine ⟨n + (N + 1) * a j, ?_⟩
      rw [Fin.cons_succ, coord, add_sub_cancel_left, add_sub_cancel_right]
      exact (error_lt (M + u) _ hwM hwN).mpr hn
  · rintro ⟨w, hw, hwN, ha⟩
    have hwM : M < w := (head w hw hwN).mp (by simpa only [Fin.cons_zero] using ha 0)
    refine ⟨w - M, by omega, by omega, ?_⟩
    intro j
    obtain ⟨n, hn⟩ := ha j.succ
    rw [Fin.cons_succ, coord] at hn
    exact ⟨n - (N + 1) * a j, (error_lt w _ hwM hwN).mp hn⟩
