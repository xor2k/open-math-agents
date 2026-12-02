import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1
import Mathlib

/-!
For the four index families in H3, a rational point with nonzero ordinate would
give a right triangle of the prescribed area. The primitive parameters of the
triangle allow a descent on the larger parameter.
-/

namespace TunnellH3

private structure Parameters where
  r : ℤ
  s : ℤ
  s_pos : 0 < s
  s_lt : s < r
  coprime : IsCoprime r s
  odd_sub : Odd (r - s)

private def Parameters.area (t : Parameters) : ℤ :=
  t.r * t.s * (t.r - t.s) * (t.r + t.s)

private theorem parameters_of_primitive {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : IsCoprime a b) :
    ∃ t : Parameters, 2 * t.area = a * b ∧ c = t.r ^ 2 + t.s ^ 2 := by
  have classify {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
      (huv : u ^ 2 + v ^ 2 = c ^ 2) (hcop : IsCoprime u v) (huodd : u % 2 = 1) :
      ∃ t : Parameters, 2 * t.area = u * v ∧ c = t.r ^ 2 + t.s ^ 2 := by
    have htriple : PythagoreanTriple u v c := by
      simpa only [PythagoreanTriple, pow_two] using huv
    obtain ⟨r, s, rfl, rfl, rfl, hrs, hparity, hr⟩ :=
      htriple.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop) huodd hc
    have hrpos : 0 < r := by
      rcases hr.lt_or_eq with hr | hr
      · exact hr
      · simp [← hr] at hv
    have hspos : 0 < s := by
      have hp : 0 < r * s := by linarith
      exact pos_of_mul_pos_right hp hrpos.le
    have hlt : s < r := by
      have hp : 0 < (r - s) * (r + s) := by
        linear_combination hu
      exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))
    have hodd : Odd (r - s) := by
      rw [Int.odd_iff]
      rcases hparity with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> omega
    refine ⟨⟨r, s, hspos, hlt, Int.isCoprime_iff_gcd_eq_one.mpr hrs, hodd⟩, ?_, rfl⟩
    simp only [Parameters.area]
    ring
  rcases Int.emod_two_eq_zero_or_one a with hae | hao
  · have hbo : b % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one b with hbe | hbo
      · have hu := hab.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hae)
          (Int.dvd_of_emod_eq_zero hbe)
        simp [Int.isUnit_iff] at hu
      · exact hbo
    simpa only [mul_comm b a] using classify hb ha (by rw [add_comm]; exact h) hab.symm hbo
  · exact classify ha hb h hab hao

/-- An integral rational square multiple of a squarefree integer has an integral multiplier. -/
private theorem integral_multiplier {m a : ℤ} (hm : Squarefree m) (q : ℚ)
    (h : (a : ℚ) = (m : ℚ) * q ^ 2) : ∃ w : ℤ, a = m * w ^ 2 := by
  have heq : a * (q.den : ℤ) ^ 2 = m * q.num ^ 2 := by
    exact_mod_cast (show (a : ℚ) * (q.den : ℚ) ^ 2 = (m : ℚ) * (q.num : ℚ) ^ 2 by
      rw [h, mul_assoc, ← mul_pow, Rat.mul_den_eq_num])
  have hc : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact q.reduced.symm
  have hdvd : (q.den : ℤ) ^ 2 ∣ m := by
    exact hc.pow.dvd_of_dvd_mul_right ⟨a, by rw [← heq, mul_comm]⟩
  have hu := hm (q.den : ℤ) (by rwa [← sq])
  refine ⟨q.num, ?_⟩
  rcases Int.isUnit_iff.mp hu with hden | hden <;> simpa [hden] using heq

private theorem parameters_of_triangle {m : ℕ} (hm : Squarefree m)
    {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hpyth : a ^ 2 + b ^ 2 = c ^ 2)
    (harea : a * b = 2 * (m : ℚ)) :
    ∃ t : Parameters, ∃ w : ℤ, t.area = (m : ℤ) * w ^ 2 := by
  let q := a / b
  let k := b / (q.den : ℚ)
  have hk : 0 < k := by dsimp [k]; positivity
  have hU : (q.num : ℚ) * k = a := by
    rw [← Rat.mul_den_eq_num]
    dsimp [k]
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity : (q.den : ℚ) ≠ 0)]
    exact div_mul_cancel₀ a hb.ne'
  have hV : (q.den : ℚ) * k = b := by
    dsimp [k]
    exact mul_div_cancel₀ _ (by positivity)
  have hUpos : 0 < q.num := by
    have hUk : 0 < (q.num : ℚ) * k := hU ▸ ha
    exact_mod_cast (pos_of_mul_pos_left hUk hk.le : (0 : ℚ) < q.num)
  have hVpos : 0 < (q.den : ℤ) := by positivity
  have hcop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact q.reduced
  have hlegs : (q.num : ℚ) ^ 2 + (q.den : ℚ) ^ 2 = (c / k) ^ 2 := by
    calc
      _ = (a / k) ^ 2 + (b / k) ^ 2 :=
        congrArg₂ (· + ·) (congrArg (· ^ 2) ((eq_div_iff hk.ne').mpr hU))
          (congrArg (· ^ 2) ((eq_div_iff hk.ne').mpr hV))
      _ = _ := by simp only [div_pow, ← add_div, hpyth]
  have hsq : IsSquare (q.num ^ 2 + (q.den : ℤ) ^ 2) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨c / k, ?_⟩
    push_cast
    simpa [pow_two] using hlegs
  obtain ⟨z, hz⟩ := hsq
  have hzpos : 0 < |z| := by
    apply abs_pos.mpr
    rintro rfl
    nlinarith
  obtain ⟨t, ht, _⟩ := parameters_of_primitive hUpos hVpos hzpos
    (by simpa [sq_abs, pow_two] using hz) hcop
  have htq : 2 * (t.area : ℚ) = (q.num : ℚ) * (q.den : ℚ) := by exact_mod_cast ht
  have hscale : (t.area : ℚ) = (m : ℚ) * (1 / k) ^ 2 := by
    have hprod : 2 * (t.area : ℚ) * k ^ 2 = 2 * (m : ℚ) := by
      calc
        _ = ((q.num : ℚ) * k) * ((q.den : ℚ) * k) := by rw [htq]; ring
        _ = _ := by rw [hU, hV, harea]
    field_simp
    linarith
  exact ⟨t, integral_multiplier (Int.squarefree_natCast.mpr hm) (1 / k) (by exact_mod_cast hscale)⟩

private theorem Parameters.r_pos (t : Parameters) : 0 < t.r :=
  t.s_pos.trans t.s_lt

private theorem Parameters.sub_pos (t : Parameters) : 0 < t.r - t.s :=
  _root_.sub_pos.mpr t.s_lt

private theorem Parameters.add_pos (t : Parameters) : 0 < t.r + t.s :=
  _root_.add_pos t.r_pos t.s_pos

private theorem Parameters.odd_add (t : Parameters) : Odd (t.r + t.s) := by
  obtain ⟨k, hk⟩ := t.odd_sub
  exact ⟨k + t.s, by omega⟩

private theorem Parameters.coprime_sub_add (t : Parameters) :
    IsCoprime (t.r - t.s) (t.r + t.s) := by
  obtain ⟨u, v, huv⟩ := t.coprime
  obtain ⟨k, hk⟩ := t.odd_sub
  refine ⟨1 - k * (u - v), -k * (u + v), ?_⟩
  linear_combination hk - 2 * k * huv

private def CoprimeFactor (a n : ℤ) : Prop :=
  ∃ b : ℤ, IsCoprime a b ∧ a * b = n

private def PositiveSquare (a : ℤ) : Prop :=
  ∃ A : ℤ, 0 < A ∧ a = A ^ 2

private theorem CoprimeFactor.square {a w : ℤ} (h : CoprimeFactor a (w ^ 2))
    (ha : 0 < a) : PositiveSquare a := by
  obtain ⟨b, hc, heq⟩ := h
  obtain ⟨A, hA | hA⟩ := Int.sq_of_isCoprime hc heq
  · have hAnz : A ≠ 0 := by
      rintro rfl
      simp at hA
      omega
    exact ⟨|A|, abs_pos.mpr hAnz, by simpa only [sq_abs] using hA⟩
  · nlinarith

private theorem CoprimeFactor.remove_prime {a n : ℤ} {p : ℕ} (hp : p.Prime)
    (h : CoprimeFactor a ((p : ℤ) * n)) (ha : ¬ (p : ℤ) ∣ a) :
    CoprimeFactor a n := by
  obtain ⟨b, hc, heq⟩ := h
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ a * b := ⟨n, heq⟩
  obtain ⟨b', rfl⟩ := (hp'.dvd_or_dvd hdvd).resolve_left ha
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact ⟨b', hc.of_mul_right_right, mul_left_cancel₀ hp0 (by linear_combination heq)⟩

private theorem CoprimeFactor.twice_square {a w : ℤ} (h : CoprimeFactor a (2 * w ^ 2))
    (ha : 0 < a) (he : (2 : ℤ) ∣ a) : ∃ A : ℤ, a = 2 * A ^ 2 := by
  obtain ⟨b, hc, heq⟩ := h
  obtain ⟨a', rfl⟩ := he
  have hpos : 0 < a' := by omega
  have hf : CoprimeFactor a' (w ^ 2) :=
    ⟨b, hc.of_mul_left_right, mul_left_cancel₀ two_ne_zero (by linear_combination heq)⟩
  obtain ⟨A, _, hA⟩ := hf.square hpos
  exact ⟨A, by rw [hA]⟩

private theorem Parameters.coprime_factors (t : Parameters) :
    CoprimeFactor t.r t.area ∧ CoprimeFactor t.s t.area ∧
    CoprimeFactor (t.r - t.s) t.area ∧ CoprimeFactor (t.r + t.s) t.area ∧
    CoprimeFactor (t.r * t.s) t.area := by
  have hrs := t.coprime
  have hrsub : IsCoprime t.r (t.r - t.s) := by
    simpa [sub_eq_add_neg, add_comm] using hrs.neg_right.add_mul_left_right 1
  have hradd : IsCoprime t.r (t.r + t.s) := by
    simpa [add_comm] using hrs.add_mul_left_right 1
  have hssub : IsCoprime t.s (t.r - t.s) := by
    simpa [sub_eq_add_neg] using hrs.symm.add_mul_left_right (-1)
  have hsadd : IsCoprime t.s (t.r + t.s) := by
    simpa using hrs.symm.add_mul_left_right 1
  have hcross := t.coprime_sub_add
  refine ⟨⟨t.s * (t.r - t.s) * (t.r + t.s), (hrs.mul_right hrsub).mul_right hradd, ?_⟩,
    ⟨t.r * (t.r - t.s) * (t.r + t.s), (hrs.symm.mul_right hssub).mul_right hsadd, ?_⟩,
    ⟨t.r * t.s * (t.r + t.s), (hrsub.symm.mul_right hssub.symm).mul_right hcross, ?_⟩,
    ⟨t.r * t.s * (t.r - t.s), (hradd.symm.mul_right hsadd.symm).mul_right hcross.symm, ?_⟩,
    ⟨(t.r - t.s) * (t.r + t.s), (hrsub.mul_left hssub).mul_right (hradd.mul_left hsadd), ?_⟩⟩
    <;> unfold Parameters.area <;> ring

private def Parameters.SquareShape (t : Parameters) : Prop :=
  PositiveSquare t.r ∧ PositiveSquare (t.r - t.s) ∧ PositiveSquare (t.r + t.s)

/-- Halving the sum and difference of the outer square roots gives a smaller triangle. -/
private theorem Parameters.descend {m : ℕ} (hm : Squarefree m) (t : Parameters) {w : ℤ}
    (harea : t.area = (m : ℤ) * w ^ 2) (hshape : t.SquareShape) :
    ∃ t' : Parameters, ∃ w' : ℤ, t'.r < t.r ∧ t'.area = (m : ℤ) * w' ^ 2 := by
  obtain ⟨⟨A, hApos, hA⟩, ⟨C, hCpos, hC⟩, ⟨D, hDpos, hD⟩⟩ := hshape
  have hsum : Even (C + D) := by
    have h : Even (C ^ 2 + D ^ 2) := ⟨t.r, by linarith⟩
    simpa only [Int.even_add, Int.even_pow' two_ne_zero] using h
  obtain ⟨u, hu⟩ := hsum
  let v := D - u
  have hCv : C = u - v := by dsimp [v]; omega
  have hDv : D = u + v := by dsimp [v]; ring
  have hCD : C < D := by
    apply (sq_lt_sq₀ hCpos.le hDpos.le).mp
    linarith [t.s_pos]
  have hupos : 0 < u := by omega
  have hvpos : 0 < v := by omega
  have hpyth : u ^ 2 + v ^ 2 = A ^ 2 := by
    rw [hCv] at hC
    rw [hDv] at hD
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 from two_ne_zero)
    linear_combination 2 * hA - hC - hD
  have hprod : 2 * (u * v) = t.s := by
    rw [hCv] at hC
    rw [hDv] at hD
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 from two_ne_zero)
    linear_combination hC - hD
  have hcop : IsCoprime u v := by
    have hc := t.coprime_sub_add
    rw [hC, hD, IsCoprime.pow_iff (by decide : 0 < 2) (by decide : 0 < 2), hCv, hDv] at hc
    obtain ⟨a, b, hab⟩ := hc
    exact ⟨a + b, b - a, by linear_combination hab⟩
  obtain ⟨t', harea', hA'⟩ := parameters_of_primitive hupos hvpos hApos hpyth hcop
  have heq : t'.area * (2 * A * C * D) ^ 2 = (m : ℤ) * w ^ 2 := by
    calc
      _ = (2 * (2 * t'.area)) * (A * C * D) ^ 2 := by ring
      _ = (m : ℤ) * w ^ 2 := by
        rw [harea', hprod, ← harea, Parameters.area, hC, hD, hA]
        ring
  have hden : (0 : ℚ) < 2 * (A : ℚ) * C * D := by positivity
  have hq : (t'.area : ℚ) = (m : ℚ) * ((w : ℚ) / (2 * (A : ℚ) * C * D)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hden.ne')]
    exact_mod_cast heq
  obtain ⟨w', hw'⟩ := integral_multiplier (Int.squarefree_natCast.mpr hm) _ (by exact_mod_cast hq)
  refine ⟨t', w', ?_, hw'⟩
  have hr' : 1 ≤ t'.r := by have := t'.r_pos; omega
  have hA1 : 1 ≤ A := by omega
  have hs' : 0 < t'.s ^ 2 := by have := t'.s_pos; positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (le_of_lt t'.r_pos), mul_nonneg (sub_nonneg.mpr hA1) hApos.le]

private theorem no_parameters {m : ℕ} (hm : Squarefree m)
    (shape : ∀ (t : Parameters) (w : ℤ), t.area = (m : ℤ) * w ^ 2 → t.SquareShape)
    (t : Parameters) (w : ℤ) (h : t.area = (m : ℤ) * w ^ 2) : False := by
  suffices ∀ n : ℕ, ∀ (t : Parameters), t.r.toNat = n →
      ∀ w : ℤ, t.area = (m : ℤ) * w ^ 2 → False by
    exact this t.r.toNat t rfl w h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht w hw
    obtain ⟨t', w', hlt, hw'⟩ := t.descend hm hw (shape t w hw)
    have hpos := t'.r_pos
    exact ih t'.r.toNat (by omega) t' rfl w' hw'

private theorem odd_not_two_dvd {a : ℤ} (ha : Odd a) : ¬ (2 : ℤ) ∣ a := by
  rintro ⟨k, hk⟩
  have := Int.odd_iff.mp ha
  omega

private theorem Parameters.two_dvd_mul (t : Parameters) : (2 : ℤ) ∣ t.r * t.s := by
  have ho := Int.odd_iff.mp t.odd_sub
  rcases Int.emod_two_eq_zero_or_one t.r with h | h
  · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _
  · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega : t.s % 2 = 0)) _

private theorem Parameters.parity_of_adjacent_squares (t : Parameters)
    (hsub : PositiveSquare (t.r - t.s)) (hadd : PositiveSquare (t.r + t.s)) :
    Odd t.r ∧ Even t.s := by
  obtain ⟨C, _, hC⟩ := hsub
  obtain ⟨D, _, hD⟩ := hadd
  have hc : Odd (C ^ 2) := hC ▸ t.odd_sub
  have hd : Odd (D ^ 2) := hD ▸ t.odd_add
  have hcm := Int.sq_mod_four_eq_one_of_odd ((Int.odd_pow' two_ne_zero).mp hc)
  have hdm := Int.sq_mod_four_eq_one_of_odd ((Int.odd_pow' two_ne_zero).mp hd)
  rw [← hC] at hcm
  rw [← hD] at hdm
  exact ⟨Int.odd_iff.mpr (by omega), Int.even_iff.mpr (by omega)⟩

private theorem CoprimeFactor.remove_two {a n : ℤ} (h : CoprimeFactor a (2 * n))
    (ha : Odd a) : CoprimeFactor a n :=
  h.remove_prime Nat.prime_two (odd_not_two_dvd ha)

private theorem shape_one (t : Parameters) (w : ℤ) (h : t.area = (1 : ℤ) * w ^ 2) :
    t.SquareShape := by
  obtain ⟨hr, _, hC, hD, _⟩ := t.coprime_factors
  simp only [h, one_mul] at hr hC hD
  exact ⟨hr.square t.r_pos, hC.square t.sub_pos, hD.square t.add_pos⟩

private theorem shape_two (t : Parameters) (w : ℤ) (h : t.area = 2 * w ^ 2) :
    t.SquareShape := by
  obtain ⟨hr, _, hC, hD, _⟩ := t.coprime_factors
  rw [h] at hr hC hD
  have hC' := (hC.remove_two t.odd_sub).square t.sub_pos
  have hD' := (hD.remove_two t.odd_add).square t.add_pos
  have hOdd := (t.parity_of_adjacent_squares hC' hD').1
  exact ⟨(hr.remove_two hOdd).square t.r_pos, hC', hD'⟩

private theorem CoprimeFactor.remove_prime_of_cast_ne_zero {a n : ℤ} {p : ℕ} (hp : p.Prime)
    (h : CoprimeFactor a ((p : ℤ) * n)) (ha : (a : ZMod p) ≠ 0) : CoprimeFactor a n :=
  h.remove_prime hp (fun hdvd => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hdvd))

private theorem PositiveSquare.cast_zmod {a : ℤ} {p : ℕ} (h : PositiveSquare a) :
    IsSquare (a : ZMod p) := by
  obtain ⟨A, _, rfl⟩ := h
  simpa only [Int.cast_pow] using IsSquare.sq (A : ZMod p)

private theorem coprime_casts_not_both_zero {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (h : IsCoprime a b) : ¬ ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0) := by
  rintro ⟨ha, hb⟩
  obtain ⟨u, v, huv⟩ := h
  have heq : (u : ZMod p) * a + (v : ZMod p) * b = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : ZMod p)) huv
  simp [ha, hb] at heq

private theorem nonsquare_twice {K : Type*} [Field K] (h2 : ¬ IsSquare (2 : K))
    {a : K} (ha : a ≠ 0) (hs : IsSquare a) : ¬ IsSquare (2 * a) := by
  intro h
  exact h2 (by simpa [ha] using h.div hs)

/-- For a prime that is 3 modulo 8, both −1 and 2 are quadratic nonresidues. -/
private theorem shape_prime {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3)
    (t : Parameters) (w : ℤ) (h : t.area = (p : ℤ) * w ^ 2) : t.SquareShape := by
  let : Fact p.Prime := ⟨hp⟩
  let r : ZMod p := t.r
  let s : ZMod p := t.s
  have hcop : ¬ (r = 0 ∧ s = 0) := coprime_casts_not_both_zero t.coprime
  have hneg : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have htwo : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have h2 : (2 : ZMod p) ≠ 0 := fun hzero => htwo (hzero ▸ IsSquare.zero)
  obtain ⟨fr, _, fc, fd, _⟩ := t.coprime_factors
  rw [h] at fr fc fd
  have square_r (hr : r ≠ 0) : PositiveSquare t.r :=
    (fr.remove_prime_of_cast_ne_zero hp hr).square t.r_pos
  have square_sub (hc : r - s ≠ 0) : PositiveSquare (t.r - t.s) :=
    (fc.remove_prime_of_cast_ne_zero hp (by simpa [r, s] using hc)).square t.sub_pos
  have square_add (hd : r + s ≠ 0) : PositiveSquare (t.r + t.s) :=
    (fd.remove_prime_of_cast_ne_zero hp (by simpa [r, s] using hd)).square t.add_pos
  have sq_sub (hc : r - s ≠ 0) : IsSquare (r - s) := by
    simpa [r, s] using (square_sub hc).cast_zmod (p := p)
  have sq_add (hd : r + s ≠ 0) : IsSquare (r + s) := by
    simpa [r, s] using (square_add hd).cast_zmod (p := p)
  have hr : r ≠ 0 := by
    intro he
    have hs : s ≠ 0 := fun hz => hcop ⟨he, hz⟩
    have hn : IsSquare (-s) := by
      simpa only [he, zero_sub] using sq_sub (by simp [he, hs])
    have hs' : IsSquare s := by simpa only [he, zero_add] using sq_add (by simp [he, hs])
    exact hneg (by simpa [hs] using hn.div hs')
  have htwice := nonsquare_twice htwo hr (square_r hr).cast_zmod
  have hsub : r - s ≠ 0 := by
    intro he
    have hs : s = r := (sub_eq_zero.mp he).symm
    have hd : r + s = 2 * r := by rw [hs, two_mul]
    exact htwice (hd ▸ sq_add (hd ▸ mul_ne_zero h2 hr))
  have hadd : r + s ≠ 0 := by
    intro he
    have hs : s = -r := by linear_combination he
    have hc : r - s = 2 * r := by rw [hs, sub_neg_eq_add, two_mul]
    exact htwice (hc ▸ sq_sub (hc ▸ mul_ne_zero h2 hr))
  exact ⟨square_r hr, square_sub hsub, square_add hadd⟩

/-- For a prime that is 5 modulo 8, −1 is a square and 2 is a nonsquare. -/
private theorem shape_twice_prime {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5)
    (t : Parameters) (w : ℤ) (h : t.area = (2 * (p : ℤ)) * w ^ 2) : t.SquareShape := by
  let : Fact p.Prime := ⟨hp⟩
  let r : ZMod p := t.r
  let s : ZMod p := t.s
  have hcop : ¬ (r = 0 ∧ s = 0) := coprime_casts_not_both_zero t.coprime
  have hneg : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have htwo : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have heq : t.area = (p : ℤ) * (2 * w ^ 2) := h.trans (by ring)
  obtain ⟨fr, fs, fc, fd, frs⟩ := t.coprime_factors
  rw [heq] at fr fs fc fd frs
  have nonsquare {a : ℤ} (hf : CoprimeFactor a ((p : ℤ) * (2 * w ^ 2)))
      (ha : 0 < a) (he : (2 : ℤ) ∣ a) (hn : (a : ZMod p) ≠ 0) :
      ¬ IsSquare (a : ZMod p) := by
    obtain ⟨A, hA⟩ := (hf.remove_prime_of_cast_ne_zero hp hn).twice_square ha he
    have hc : (a : ZMod p) = 2 * (A : ZMod p) ^ 2 := by
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_pow] using
        congrArg (fun z : ℤ => (z : ZMod p)) hA
    rw [hc] at hn ⊢
    exact nonsquare_twice htwo (right_ne_zero_of_mul hn) (IsSquare.sq _)
  have nonsquare_product (hn : r * s ≠ 0) : ¬ IsSquare (r * s) := by
    simpa [r, s] using nonsquare frs (mul_pos t.r_pos t.s_pos) t.two_dvd_mul
      (by simpa [r, s] using hn)
  have hsub : r - s ≠ 0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    have hr : r ≠ 0 := fun hzero => hcop ⟨hzero, he ▸ hzero⟩
    have hs : s ≠ 0 := he ▸ hr
    apply nonsquare_product (mul_ne_zero hr hs)
    rw [← he]
    exact ⟨r, rfl⟩
  have hadd : r + s ≠ 0 := by
    intro hz
    have he : s = -r := by linear_combination hz
    have hr : r ≠ 0 := fun hzero => hcop ⟨hzero, by simp [he, hzero]⟩
    have hs : s ≠ 0 := by rw [he]; exact neg_ne_zero.mpr hr
    apply nonsquare_product (mul_ne_zero hr hs)
    have hmul : r * s = -1 * r ^ 2 := by rw [he]; ring
    rw [hmul]
    exact hneg.mul (IsSquare.sq r)
  have fC := fc.remove_prime_of_cast_ne_zero hp (by simpa [r, s] using hsub)
  have fD := fd.remove_prime_of_cast_ne_zero hp (by simpa [r, s] using hadd)
  have hC := (fC.remove_two t.odd_sub).square t.sub_pos
  have hD := (fD.remove_two t.odd_add).square t.add_pos
  obtain ⟨hrodd, hseven⟩ := t.parity_of_adjacent_squares hC hD
  have hr : r ≠ 0 := by
    intro hz
    have hs : s ≠ 0 := fun hzero => hcop ⟨hz, hzero⟩
    have hsquare : IsSquare (r + s) := by
      simpa [r, s] using hD.cast_zmod (p := p)
    exact nonsquare fs t.s_pos hseven.two_dvd hs (by simpa only [hz, zero_add] using hsquare)
  exact ⟨((fr.remove_prime_of_cast_ne_zero hp hr).remove_two hrodd).square t.r_pos, hC, hD⟩

private theorem triangle_of_point {n x y : ℚ} (hn : 0 < n)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) (hy : y ≠ 0) :
    ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * n := by
  have heq : x * (x ^ 2 - n ^ 2) = y ^ 2 := by linear_combination -h
  have hx : x * (x ^ 2 - n ^ 2) ≠ 0 := by rw [heq]; exact pow_ne_zero _ hy
  refine ⟨|(x ^ 2 - n ^ 2) / y|, |(2 * n * x) / y|, (x ^ 2 + n ^ 2) / y,
    abs_pos.mpr (div_ne_zero (right_ne_zero_of_mul hx) hy),
    abs_pos.mpr (div_ne_zero (mul_ne_zero (by positivity) (left_ne_zero_of_mul hx)) hy), ?_, ?_⟩
  · rw [sq_abs, sq_abs]
    field_simp
    ring
  · have hprod : (x ^ 2 - n ^ 2) / y * ((2 * n * x) / y) = 2 * n := by
      calc
        _ = (2 * n) * (x * (x ^ 2 - n ^ 2)) / y ^ 2 := by field_simp
        _ = _ := by rw [heq, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]
    rw [← abs_mul, hprod, abs_of_pos (by positivity)]

open WeierstrassCurve WeierstrassCurve.Affine in
private theorem killed_by_two (d : ℕ) (hd : 0 < d) (hsf : Squarefree d)
    (shape : ∀ (t : Parameters) (w : ℤ), t.area = (d : ℤ) * w ^ 2 → t.SquareShape) :
    ∀ P : (⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point,
      (2 : ℕ) • P = 0 := by
  intro P
  cases P with
  | zero => exact nsmul_zero _
  | some x y hp =>
    have hy : y = 0 := by
      by_contra hn
      have hyEq : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x := by
        simpa [equation_iff, sub_eq_add_neg] using hp.1
      obtain ⟨a, b, c, ha, hb, hp, hab⟩ := triangle_of_point (by exact_mod_cast hd) hyEq hn
      obtain ⟨t, w, heq⟩ := parameters_of_triangle hsf ha hb hp hab
      exact no_parameters hsf shape t w heq
    subst y
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [negY]

end TunnellH3

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1.H3 := by
  intro d hd
  rcases hd with rfl | rfl | ⟨hp, h8⟩ | ⟨p, hp, h8, rfl⟩
  · exact TunnellH3.killed_by_two 1 (by decide) squarefree_one TunnellH3.shape_one
  · exact TunnellH3.killed_by_two 2 (by decide) Nat.squarefree_two TunnellH3.shape_two
  · exact TunnellH3.killed_by_two d hp.pos hp.squarefree (TunnellH3.shape_prime hp h8)
  · have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega : 2 ≠ p)
    have hsf := (Nat.squarefree_mul hcop).mpr ⟨Nat.squarefree_two, hp.squarefree⟩
    apply TunnellH3.killed_by_two (2 * p) (by have := hp.pos; positivity) hsf
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using TunnellH3.shape_twice_prime hp h8
