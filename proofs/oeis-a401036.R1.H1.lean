import OMAReductions.R_oeis_a401036_R1
import Mathlib

open scoped BigOperators
open OMA.S_oeis_a401036 (sgn)

private noncomputable def traceSign (N : ℕ) : AddChar (GaloisField 2 N) ℤ where
  toFun := sgn N
  map_zero_eq_one' := by simp [sgn]
  map_add_eq_mul' x y := by
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    unfold sgn
    rw [map_add]
    rcases h (Algebra.trace (ZMod 2) (GaloisField 2 N) x) with hx | hx <;>
      rcases h (Algebra.trace (ZMod 2) (GaloisField 2 N) y) with hy | hy <;>
      simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma traceSign_ne_zero (n : ℕ) : traceSign (2 * n + 1) ≠ 0 := by
  have htrace : Algebra.trace (ZMod 2) (GaloisField 2 (2 * n + 1)) 1 = 1 := by
    rw [← map_one (algebraMap (ZMod 2) (GaloisField 2 (2 * n + 1))),
      Algebra.trace_algebraMap, GaloisField.finrank 2 (by omega : 2 * n + 1 ≠ 0)]
    simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
  intro h
  have h₁ := DFunLike.congr_fun h (1 : GaloisField 2 (2 * n + 1))
  change sgn (2 * n + 1) 1 = 1 at h₁
  simp [sgn, htrace] at h₁

private lemma sum_trace_mul {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℤ) (hχ : χ ≠ 0) (z : F) [Decidable (z = 0)] :
    (∑ b : F, χ (b * z)) = if z = 0 then (Fintype.card F : ℤ) else 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz, ← AddChar.sum_eq_zero_iff_ne_zero.mpr hχ]
    exact Equiv.sum_comp (Equiv.mulRight₀ z hz) χ

/-- The second moment is the field cardinality times the number of equal-image pairs. -/
private lemma sum_walsh_squares {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] (χ : AddChar F ℤ) (hχ : χ ≠ 0) (f : F → F) :
    (∑ b : F, (∑ x : F, χ (b * f x)) ^ 2) =
      (Fintype.card F : ℤ) * ∑ x : F, ∑ y : F, if f y = f x then (1 : ℤ) else 0 := by
  calc
    _ = ∑ x : F, ∑ y : F, ∑ b : F, χ (b * (f y + f x)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← χ.map_add_eq_mul, ← mul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [sum_trace_mul χ hχ, Finset.mul_sum, CharTwo.add_eq_zero, mul_ite, mul_one,
        mul_zero]

/-- The power-map fiber through a nonzero element is a multiplicative translate of the `d`-th roots
of unity. -/
private lemma count_power_collisions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : d ≠ 0) :
    (∑ x : F, ∑ y : F, if y ^ d = x ^ d then (1 : ℤ) else 0) =
      1 + ((Fintype.card F : ℤ) - 1) * ((Nat.card Fˣ).gcd d : ℤ) := by
  let R : Finset F := Finset.univ.filter fun z => z ^ d = 1
  have hroot (z : F) : z ∈ R ↔ z ^ d = 1 := by simp [R]
  have hcard : R.card = (Nat.card Fˣ).gcd d := by
    let e : (powMonoidHom d : Fˣ →* Fˣ).ker ≃ ↥R :=
      { toFun := fun u => ⟨((u : Fˣ) : F), (hroot _).mpr (by
          have hu : (u : Fˣ) ^ d = 1 := u.property
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
            congrArg (fun v : Fˣ => (v : F)) hu)⟩
        invFun := fun z => by
          have hz := (hroot z).mp z.property
          have hz₀ : (z : F) ≠ 0 := by
            intro he
            rw [he, zero_pow hd] at hz
            exact zero_ne_one hz
          exact ⟨Units.mk0 z hz₀, Units.ext (by simpa using hz)⟩
        left_inv := fun _ => Subtype.ext (Units.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [← IsCyclic.card_powMonoidHom_ker Fˣ d, Nat.card_congr e,
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have hzero : (∑ y : F, if y ^ d = (0 : F) ^ d then (1 : ℤ) else 0) = 1 := by
    simp only [zero_pow hd, pow_eq_zero_iff hd, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hfiber (x : F) (hx : x ≠ 0) :
      (∑ y : F, if y ^ d = x ^ d then (1 : ℤ) else 0) = R.card := by
    calc
      _ = ∑ z : F, if (x * z) ^ d = x ^ d then (1 : ℤ) else 0 :=
        (Equiv.sum_comp (Equiv.mulLeft₀ x hx) (fun y => if y ^ d = x ^ d then (1 : ℤ) else 0)).symm
      _ = _ := by simp only [mul_pow, mul_eq_left₀ (pow_ne_zero d hx), Finset.sum_boole, R]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), hzero, add_comm _ (1 : ℤ)]
  rw [Finset.sum_congr rfl fun x hx => hfiber x (Finset.mem_erase.mp hx).1]
  simp [hcard, Finset.card_erase_of_mem, Nat.cast_sub Fintype.card_pos]

private lemma coprime_of_small_gcd (n d : ℕ)
    (hg : (2 ^ (2 * n + 1) - 1).gcd d ≤ 3) : d.Coprime (2 ^ (2 * n + 1) - 1) := by
  let M := (2 : ℕ) ^ (2 * n + 1) - 1
  change M.gcd d ≤ 3 at hg
  apply Nat.Coprime.symm
  change M.gcd d = 1
  have h4 : (4 : ℕ) ^ n % 3 = 1 := by
    simpa [Nat.ModEq] using (show 4 ≡ 1 [MOD 3] by decide).pow n
  have hpow : (2 : ℕ) ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ', pow_mul]
    norm_num
  have hform : M = 6 * (4 ^ n / 3) + 1 := by
    dsimp [M]
    rw [hpow]
    have hdiv := Nat.mod_add_div (4 ^ n) 3
    omega
  have hpos := Nat.gcd_pos_of_pos_left d (show 0 < M by omega)
  have hdvd := Nat.gcd_dvd_left M d
  rcases (show M.gcd d = 1 ∨ M.gcd d = 2 ∨ M.gcd d = 3 by omega) with he | he | he
  · exact he
  · rw [he] at hdvd
    omega
  · rw [he] at hdvd
    omega

theorem OMA.solution : OMA.R_oeis_a401036_R1.H1 := by
  intro n _ d hd _ hab
  classical
  let F := GaloisField 2 (2 * n + 1)
  let _ : Fintype F := Fintype.ofFinite F
  let q : ℤ := Fintype.card F
  let g : ℕ := (Nat.card Fˣ).gcd d
  let χ : AddChar F ℤ := traceSign (2 * n + 1)
  let W (b : F) : ℤ := ∑ x : F, χ (b * x ^ d)
  have hcard : Fintype.card F = 2 ^ (2 * n + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  have hq : q = (2 : ℤ) ^ (2 * n + 1) := by
    change (Fintype.card F : ℤ) = _
    exact_mod_cast hcard
  have hq₁ : 1 < q := by
    change 1 < (Fintype.card F : ℤ)
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hsquare (b : F) (hb : b ≠ 0) : W b ^ 2 ≤ 2 * q := by
    have hw := hab (0 : F) b hb
    rw [finsum_eq_sum_of_fintype] at hw
    simp only [zero_mul, add_zero] at hw
    change |W b| ≤ _ at hw
    have h := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs, ← pow_mul, show ((2 * n + 1 + 1) / 2) * 2 = 2 * n + 1 + 1 by omega,
      pow_succ' (2 : ℤ) (2 * n + 1), ← hq] at h
    exact h
  have hmoment : (∑ b : F, W b ^ 2) = q * (1 + (q - 1) * (g : ℤ)) := by
    dsimp only [W]
    rw [sum_walsh_squares χ (traceSign_ne_zero n), count_power_collisions (by omega : d ≠ 0)]
  have hW₀ : W 0 = q := by simp [W, q]
  have hupper : (∑ b : F, W b ^ 2) ≤ q ^ 2 + (q - 1) * (2 * q) := by
    have hnonzero : (∑ b ∈ Finset.univ.erase (0 : F), W b ^ 2) ≤ (q - 1) * (2 * q) := by
      calc
        _ ≤ ∑ _b ∈ Finset.univ.erase (0 : F), 2 * q :=
          Finset.sum_le_sum fun b hb => hsquare b (Finset.mem_erase.mp hb).1
        _ = _ := by simp [Finset.card_erase_of_mem, Nat.cast_sub Fintype.card_pos, q]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), hW₀]
    calc
      _ ≤ (q - 1) * (2 * q) + q ^ 2 := add_le_add hnonzero le_rfl
      _ = _ := add_comm _ _
  rw [hmoment, show q ^ 2 + (q - 1) * (2 * q) = q * (1 + (q - 1) * 3) by ring] at hupper
  have hq₀ : 0 < q := lt_trans (by decide) hq₁
  have hg : (g : ℤ) ≤ 3 := (mul_le_mul_iff_right₀ (sub_pos.mpr hq₁)).mp
    (le_of_add_le_add_left ((mul_le_mul_iff_right₀ hq₀).mp hupper))
  have hg' : g ≤ 3 := by exact_mod_cast hg
  have hgdef : g = (2 ^ (2 * n + 1) - 1).gcd d := by
    dsimp only [g]
    rw [Nat.card_units, Nat.card_eq_fintype_card, hcard]
  rw [hgdef] at hg'
  exact coprime_of_small_gcd n d hg'
