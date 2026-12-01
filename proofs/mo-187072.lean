import OMAStatements.S_mo_187072

open Finset Complex OMA.S_mo_187072

private noncomputable def normOneModFour (x : ℕ) : Finset (ℤ × ℤ) :=
  (disk x).filter fun p => (p.1 ^ 2 + p.2 ^ 2).toNat % 4 = 1

private lemma square_mod_four (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  have h : z ^ 2 % 4 = ((z % 4) * (z % 4)) % 4 := by
    rw [pow_two, Int.mul_emod]
  have hlo : 0 ≤ z % 4 := Int.emod_nonneg _ (by decide)
  have hhi : z % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  simp only [h]
  interval_cases (z % 4) <;> decide

private lemma sum_squares_mod_four (u v : ℤ) :
    let r := (u ^ 2 + v ^ 2).toNat % 4
    r = 0 ∨ r = 1 ∨ r = 2 := by
  dsimp only
  have hn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hmod := Int.add_emod (u ^ 2) (v ^ 2) (4 : ℤ)
  rcases square_mod_four u with hu | hu <;>
    rcases square_mod_four v with hv | hv <;> omega

private lemma exp_quarter :
    exp (2 * (Real.pi : ℂ) * I * (1 : ℕ) / (4 : ℕ)) = I := by
  have h : 2 * (Real.pi : ℂ) * I * (1 : ℕ) / (4 : ℕ) = (Real.pi : ℂ) / 2 * I := by
    push_cast
    ring
  rw [h, exp_pi_div_two_mul_I]

private lemma exp_three_quarters :
    exp (2 * (Real.pi : ℂ) * I * (3 : ℕ) / (4 : ℕ)) = -I := by
  have h : 2 * (Real.pi : ℂ) * I * (3 : ℕ) / (4 : ℕ) =
      (Real.pi : ℂ) / 2 * I + (Real.pi : ℂ) * I := by
    push_cast
    ring
  rw [h, exp_add_pi_mul_I, exp_pi_div_two_mul_I]

private lemma im_pow_difference (u v : ℤ) :
    let n := (u ^ 2 + v ^ 2).toNat
    (I ^ n - (-I) ^ n).im = if n % 4 = 1 then 2 else 0 := by
  dsimp only
  have hfour : (-I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, neg_sq, I_sq, neg_one_sq]
  rw [I_pow_eq_pow_mod, pow_eq_pow_mod _ hfour]
  rcases sum_squares_mod_four u v with h | h | h <;>
    norm_num [h]

private lemma im_twist_difference (x : ℕ) :
    (twist 1 4 x - twist 3 4 x).im = 2 * (normOneModFour x).card := by
  simp only [twist, exp_quarter, exp_three_quarters, ← sum_sub_distrib, im_sum]
  simp_rw [im_pow_difference]
  rw [← sum_filter]
  simp [normOneModFour, mul_comm]

/-- The points `(2u + 1, 2v)` with `u, v < m` all have squared norm at most `8m²`. -/
private lemma card_norm_one_mod_four (m : ℕ) :
    m ^ 2 ≤ (normOneModFour (8 * m ^ 2)).card := by
  calc
    m ^ 2 = (range m ×ˢ range m).card := by simp [sq]
    _ ≤ _ := ?_
  let embed : ℕ × ℕ → ℤ × ℤ := fun (u, v) => (2 * (u : ℤ) + 1, 2 * (v : ℤ))
  apply card_le_card_of_injOn embed
  · intro ⟨u, v⟩ hp
    change (u, v) ∈ (range m ×ˢ range m) at hp
    simp only [mem_product, mem_range] at hp
    change embed (u, v) ∈ normOneModFour (8 * m ^ 2)
    simp only [embed, normOneModFour, disk, mem_filter, product_eq_sprod, mem_product, mem_Icc]
    have hu : 2 * (u : ℤ) + 1 ≤ 2 * (m : ℤ) := by omega
    have hv : 2 * (v : ℤ) ≤ 2 * (m : ℤ) := by omega
    have hbox : 2 * (m : ℤ) ≤ ((8 * m ^ 2 : ℕ) : ℤ) := by
      have hm : (m : ℤ) ≤ (m : ℤ) ^ 2 := by
        exact_mod_cast (show m ≤ m ^ 2 by simpa [sq] using Nat.le_mul_self m)
      push_cast
      linarith
    have hu_sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (u : ℤ) + 1) hu 2
    have hv_sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (v : ℤ)) hv 2
    have hpos : 0 < (2 * (u : ℤ) + 1) ^ 2 + (2 * (v : ℤ)) ^ 2 := by positivity
    refine ⟨⟨⟨⟨by omega, hu.trans hbox⟩, ⟨by omega, hv.trans hbox⟩⟩, hpos, ?_⟩, ?_⟩
    · push_cast
      nlinarith only [hu_sq, hv_sq]
    · have h : (2 * (u : ℤ) + 1) ^ 2 + (2 * (v : ℤ)) ^ 2 =
          4 * ((u : ℤ) ^ 2 + (u : ℤ) + (v : ℤ) ^ 2) + 1 := by ring
      omega
  · intro ⟨u, v⟩ _ ⟨u', v'⟩ _ h
    simp only [embed, Prod.mk.injEq] at h ⊢
    exact ⟨by omega, by omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187072.main) := by
  rintro ⟨c, hc⟩
  obtain ⟨N₁, h₁⟩ := hc 1 4 (by decide) (by decide) (by decide) (1 / 16) (by norm_num)
  obtain ⟨N₃, h₃⟩ := hc 3 4 (by decide) (by decide) (by decide) (1 / 16) (by norm_num)
  let m := max N₁ N₃ + 1
  let x := 8 * m ^ 2
  have hm : 0 < m := Nat.succ_pos _
  have hmx : m ≤ x := by
    have hsq : m ≤ m ^ 2 := by simpa [sq] using Nat.le_mul_self m
    dsimp only [x]
    omega
  have hN₁ : N₁ ≤ x := (le_max_left N₁ N₃).trans ((Nat.le_succ _).trans hmx)
  have hN₃ : N₃ ≤ x := (le_max_right N₁ N₃).trans ((Nat.le_succ _).trans hmx)
  have hUpper : (twist 1 4 x - twist 3 4 x).im ≤ 2 * (1 / 16 : ℝ) * x := calc
    _ ≤ ‖twist 1 4 x - twist 3 4 x‖ := Complex.im_le_norm _
    _ ≤ ‖twist 1 4 x - c 4 * x / 4‖ + ‖twist 3 4 x - c 4 * x / 4‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (twist 1 4 x - c 4 * x / 4) (twist 3 4 x - c 4 * x / 4)
    _ ≤ _ := by linarith only [h₁ x hN₁, h₃ x hN₃]
  have hcount : (m : ℝ) ^ 2 ≤ ((normOneModFour x).card : ℝ) := by
    exact_mod_cast card_norm_one_mod_four m
  have hx : (x : ℝ) = 8 * (m : ℝ) ^ 2 := by simp [x]
  rw [im_twist_difference, hx] at hUpper
  have hpos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos (by exact_mod_cast hm) _
  linarith only [hUpper, hcount, hpos]
