import OMAStatements.S_mo_89054

open OMA.S_mo_89054

private theorem repQ_mul (A B m n : ℤ) (hm : RepQ A B m) (hn : RepQ A B n) :
    RepQ A B (m * n) := by
  obtain ⟨x, y, z, w, hm⟩ := hm
  obtain ⟨u, v, s, t, hn⟩ := hn
  let r := x * u - A * y * v - B * z * s - A * B * w * t
  let i := x * v + y * u + B * (z * t - w * s)
  let j := x * s + z * u + A * (w * v - y * t)
  let k := x * t + w * u + y * s - z * v
  refine ⟨r, i, j, k, ?_⟩
  calc
    r ^ 2 + A * i ^ 2 + B * j ^ 2 + A * B * k ^ 2 =
        (x ^ 2 + A * y ^ 2 + B * z ^ 2 + A * B * w ^ 2) *
          (u ^ 2 + A * v ^ 2 + B * s ^ 2 + A * B * t ^ 2) := by
      dsimp [r, i, j, k]
      ring
    _ = m * n := by rw [hm, hn]

private theorem seven_dvd (u v k : ℤ) (h : 3 * (u ^ 2 + v ^ 2) + 7 * k = 21) :
    7 ∣ u ∧ 7 ∣ v := by
  have hmod := congrArg (fun a : ℤ => (a : ZMod 7)) h
  push_cast at hmod
  have hmul : (3 : ZMod 7) * ((u : ZMod 7) ^ 2 + (v : ZMod 7) ^ 2) = 0 := by
    simpa only [show (7 : ZMod 7) = 0 by decide, show (21 : ZMod 7) = 0 by decide,
      zero_mul, add_zero] using hmod
  have hsum : (u : ZMod 7) ^ 2 + (v : ZMod 7) ^ 2 = 0 := by
    calc
      _ = 5 * (3 * ((u : ZMod 7) ^ 2 + (v : ZMod 7) ^ 2)) := by
        rw [← mul_assoc, show (5 : ZMod 7) * 3 = 1 by decide, one_mul]
      _ = 0 := by rw [hmul, mul_zero]
  have residues : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hu, hv⟩ := residues u v hsum
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp hv⟩

private theorem zero_of_seven_dvd_of_sq_lt (u : ℤ) (hdiv : 7 ∣ u) (hsq : u ^ 2 < 49) :
    u = 0 := by
  have hl : -7 < u := by
    by_contra! h
    nlinarith [sq_nonneg (u + 7)]
  have hr : u < 7 := by
    by_contra! h
    nlinarith [sq_nonneg (u - 7)]
  obtain ⟨k, hk⟩ := hdiv
  omega

private theorem sum_sq_ne_three (u v : ℤ) : u ^ 2 + v ^ 2 ≠ 3 := by
  intro h
  have residues : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
  apply residues (u : ZMod 4) (v : ZMod 4)
  simpa using congrArg (fun a : ℤ => (a : ZMod 4)) h

private theorem rep37_not_twenty_one : ¬ Rep37 21 := by
  rintro ⟨x, y, z, w, h⟩
  obtain ⟨hx, hz⟩ := seven_dvd x z (y ^ 2 + w ^ 2) (by linear_combination h)
  have hx0 := zero_of_seven_dvd_of_sq_lt x hx (by
    nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w])
  have hz0 := zero_of_seven_dvd_of_sq_lt z hz (by
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w])
  apply sum_sq_ne_three y w
  rw [hx0, hz0] at h
  nlinarith

private theorem rep313_not_twenty_one : ¬ Rep313 21 := by
  rintro ⟨x, y, z, w, h⟩
  obtain ⟨hxy, hzw⟩ :=
    seven_dvd (x - y) (z - w) (x * y + z * w) (by linear_combination h)
  have bound : 5 * ((x - y) ^ 2 + (z - w) ^ 2) ≤ 84 := by
    have hid : 5 * ((x - y) ^ 2 + (z - w) ^ 2) +
        7 * ((x + y) ^ 2 + (z + w) ^ 2) = 84 := by
      linear_combination 4 * h
    linarith [sq_nonneg (x + y), sq_nonneg (z + w)]
  have hxy0 := zero_of_seven_dvd_of_sq_lt (x - y) hxy (by
    linarith [sq_nonneg (z - w)])
  have hzw0 := zero_of_seven_dvd_of_sq_lt (z - w) hzw (by
    linarith [sq_nonneg (x - y)])
  rw [sub_eq_zero.mp hxy0, sub_eq_zero.mp hzw0] at h
  exact sum_sq_ne_three y w (by nlinarith)

theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  refine ⟨repQ_mul, ⟨?_, ?_, rep37_not_twenty_one⟩, ⟨?_, ?_, rep313_not_twenty_one⟩⟩
  · exact ⟨1, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 1, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 0, 0, by norm_num⟩
  · exact ⟨1, 1, 0, 0, by norm_num⟩
