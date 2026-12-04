import OMAStatements.S_mo_377333
open OMA.S_mo_377333
open scoped BigOperators
namespace QuadraticExponentialSum

noncomputable def e (q : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (q : ℂ))

lemma char_eq {q : ℕ} [NeZero q] (x : ZMod q) :
    stdChar q x = ZMod.stdAddChar x := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma char_int {q : ℕ} [NeZero q] (z : ℤ) :
    stdChar q (z : ZMod q) = e q z := by
  rw [char_eq, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  rfl

lemma e_add (q : ℕ) (x y : ℤ) : e q (x + y) = e q x * e q y := by
  unfold e
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma e_scale (q d : ℕ) (hd : d ≠ 0) (x : ℤ) :
    e (d * q) ((d : ℤ) * x) = e q x := by
  unfold e
  push_cast
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (x : ℂ)) =
    (d : ℂ) * (2 * Real.pi * Complex.I * (x : ℂ)) by ring]
  exact mul_div_mul_left _ _ hd'

lemma e_one {q : ℕ} [NeZero q] (x : ℤ) :
    e q x = 1 ↔ (q : ℤ) ∣ x := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hx
    have hn : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hh := (div_eq_iff hn).mp hk
    have he : (x : ℂ) = (q : ℂ) * (k : ℂ) := by
      apply mul_left_cancel₀ hp
      rw [hh]
      ring
    exact ⟨k, by exact_mod_cast he⟩
  · rintro ⟨k, rfl⟩
    unfold e
    push_cast
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k, ?_⟩
    have hn : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    apply (div_eq_iff hn).mpr
    ring

lemma e_linear (q : ℕ) [NeZero q] (b : ℤ) :
    (∑ s : Fin q, e q (b * (s.val : ℤ))) =
      if (q : ℤ) ∣ b then (q : ℂ) else 0 := by
  classical
  have hpow (s : ℕ) : e q (b * (s : ℤ)) = (e q b) ^ s := by
    induction s with
    | zero => simp [e]
    | succ s ih =>
      rw [Nat.cast_succ, mul_add, mul_one, e_add, ih, pow_succ]
  simp only [hpow]
  rw [Fin.sum_univ_eq_sum_range]
  split_ifs with h
  · simp [(e_one b).mpr h]
  · have hh : (e q b) ^ q = 1 := by
      rw [← hpow]
      exact (e_one _).mpr (dvd_mul_left _ _)
    have hz := geom_sum_mul (e q b) q
    rw [hh, sub_self] at hz
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (mt (e_one b).mp h))

lemma sum_split (a b : ℕ) (f : ℕ → ℂ) :
    (∑ x : Fin (b * a), f x.val) =
      ∑ r : Fin a, ∑ s : Fin b, f (r.val + a * s.val) := by
  rw [← (finProdFinEquiv (m := b) (n := a)).sum_comp (fun x => f x.val)]
  simp only [finProdFinEquiv_apply_val, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma sum_fin {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ x : ZMod q, f x) = ∑ x : Fin q, f (x.val : ZMod q) := by
  let equiv : Fin q ≃ ZMod q :=
    { toFun := fun x => x.val
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun x => Fin.ext ((ZMod.val_natCast q x.val).trans (Nat.mod_eq_of_lt x.isLt))
      right_inv := ZMod.natCast_zmod_val }
  exact equiv.sum_comp f |>.symm

noncomputable def gs (q : ℕ) (a : ℤ) : ℂ :=
  ∑ r : Fin q, e q (a * (r.val : ℤ) ^ 2)

lemma gauss_eq (q : ℕ) [NeZero q] (a : ℤ) : quadGaussSum q a = gs q a := by
  unfold quadGaussSum gs
  rw [sum_fin]
  apply Finset.sum_congr rfl
  intro r _
  rw [← char_int]
  push_cast
  rfl

lemma exp_eq (q : ℕ) [NeZero q] (a b c : ℤ) :
    quadExpSum q a b c =
      ∑ r : Fin q, e q (a * (r.val : ℤ) ^ 2 + b * (r.val : ℤ) + c) := by
  unfold quadExpSum
  rw [sum_fin]
  apply Finset.sum_congr rfl
  intro r _
  rw [← char_int]
  push_cast
  rfl

lemma e_period (q : ℕ) [NeZero q] (x y : ℤ) :
    e q (x + (q : ℤ) * y) = e q x := by
  rw [e_add, (e_one _).mpr (dvd_mul_right _ _), mul_one]

lemma quadratic_split (d q : ℕ) [NeZero d] [NeZero q] (a b c : ℤ)
    (h : (d : ℤ) ∣ a * (q : ℤ)) :
    (∑ x : Fin (d * q), e (d * q) (a * (x.val : ℤ) ^ 2 + b * (x.val : ℤ) + c)) =
    ∑ r : Fin q, e (d * q) (a * (r.val : ℤ) ^ 2 + b * (r.val : ℤ) + c) *
      (if (d : ℤ) ∣ 2 * a * (r.val : ℤ) + b then (d : ℂ) else 0) := by
  let : NeZero (d * q) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne q)⟩
  obtain ⟨k, hk⟩ := h
  rw [sum_split q d (fun x => e (d * q) (a * (x : ℤ) ^ 2 + b * (x : ℤ) + c))]
  apply Finset.sum_congr rfl
  intro r _
  rw [← e_linear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  push_cast
  rw [show a * ((r.val : ℤ) + (q : ℤ) * (s.val : ℤ)) ^ 2 +
      b * ((r.val : ℤ) + (q : ℤ) * (s.val : ℤ)) + c =
      (a * (r.val : ℤ) ^ 2 + b * (r.val : ℤ) + c +
        (q : ℤ) * ((2 * a * (r.val : ℤ) + b) * (s.val : ℤ))) +
        ((d * q : ℕ) : ℤ) * (k * (s.val : ℤ) ^ 2) by
    push_cast
    linear_combination (q : ℤ) * (s.val : ℤ) ^ 2 * hk]
  rw [e_period, e_add]
  congr 1
  rw [Nat.mul_comm]
  exact e_scale d q (NeZero.ne q) _

lemma p_not_dvd_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ¬ (p : ℤ) ∣ 2 := by
  intro h
  have hh : p ∣ 2 := Int.natCast_dvd_natCast.mp h
  rcases (Nat.dvd_prime Nat.prime_two).mp hh with hh | hh
  · have := (Fact.out : p.Prime).two_le
    omega
  · exact hp hh

lemma unit_int (p m : ℕ) [Fact p.Prime] (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    IsUnit (a : ZMod (p ^ m)) := by
  have hc : a.natAbs.Coprime (p ^ m) :=
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr ha)).symm).pow_right m
  have hu := (ZMod.isUnit_iff_coprime a.natAbs (p ^ m)).mpr hc
  rcases Int.natAbs_eq a with hh | hh
  · rw [hh, Int.cast_natCast]
    exact hu
  · rw [hh, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

lemma gauss_step (p m : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : gs (p ^ (m + 2)) a = (p : ℂ) * gs (p ^ m) a := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have : NeZero (p ^ m * p) := ⟨mul_ne_zero (pow_ne_zero _ hp0) hp0⟩
  have hd : (p : ℤ) ∣ a * ((p ^ m * p : ℕ) : ℤ) := by
    push_cast
    rw [← mul_assoc]
    exact Int.dvd_mul_left (a * (p : ℤ) ^ m) (p : ℤ)
  have hdiv (r : ℕ) : (p : ℤ) ∣ 2 * a * (r : ℤ) ↔ (p : ℤ) ∣ (r : ℤ) := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd _ p, Int.cast_mul]
    have htwo : ((2 : ℤ) : ZMod p) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (p_not_dvd_two p hp)
    have hza : (a : ZMod p) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    rw [mul_eq_zero, or_iff_right (mul_ne_zero htwo hza)]
  have he (r : Fin p) (s : Fin (p ^ m)) :
      ((p : ℤ) ∣ ((r.val + p * s.val : ℕ) : ℤ)) ↔ r = 0 := by
    push_cast
    rw [Int.dvd_add_left (Int.dvd_mul_right _ _), Int.natCast_dvd_natCast]
    constructor
    · intro h
      apply Fin.ext
      change r.val = 0
      by_contra hn
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
      exact (not_le_of_gt r.isLt) this
    · rintro rfl
      exact dvd_zero _
  have hmod : p ^ (m + 2) = p * (p ^ m * p) := by rw [pow_succ, pow_succ]; ac_rfl
  unfold gs
  rw [hmod]
  have hs := quadratic_split p (p ^ m * p) a 0 0 hd
  simp only [hdiv, zero_mul, add_zero] at hs
  rw [hs]
  rw [sum_split p (p ^ m) (fun r => e (p * (p ^ m * p)) (a * (r : ℤ) ^ 2) *
    (if (p : ℤ) ∣ (r : ℤ) then (p : ℂ) else 0)), Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [he, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show (0 : Fin p).val = 0 by rfl, zero_add]
  push_cast
  rw [show p * (p ^ m * p) = (p * p) * (p ^ m) by ac_rfl]
  rw [show a * ((p : ℤ) * (s.val : ℤ)) ^ 2 = ((p * p : ℕ) : ℤ) * (a * (s.val : ℤ) ^ 2) by
    push_cast
    ring]
  rw [e_scale _ _ (mul_ne_zero hp0 hp0), mul_comm]

lemma gauss_formula (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (m : ℕ) :
    gs (p ^ m) a = (p : ℂ) ^ (m/2) * (if Even m then 1 else gs p a) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    unfold gs
    rw [Fin.sum_univ_one]
    simp [e]
  | one => simp
  | more m ih _ =>
    rw [gauss_step p m hp a ha, ih]
    have hd : (m + 2)/2 = m/2 + 1 := by omega
    have he : Even (m + 2) ↔ Even m := by simp [Nat.even_iff]
    simp only [hd, pow_succ, he]
    ring

lemma reduction (N d q : ℕ) [NeZero N] [NeZero d] [NeZero q]
    (hN : N = d * q) (a b c : ℤ) :
    quadExpSum N ((d : ℤ) * a) b c =
      if (d : ℤ) ∣ b then (d : ℂ) * stdChar N (c : ZMod N) *
        quadExpSum q a (b/(d : ℤ)) 0 else 0 := by
  subst N
  rw [exp_eq, quadratic_split d q _ _ _ (by exact ⟨a * (q : ℤ), by ring⟩)]
  have hdiv (r : Fin q) : (d : ℤ) ∣ 2 * ((d : ℤ) * a) * (r.val : ℤ) + b ↔ (d : ℤ) ∣ b := by
    apply Int.dvd_add_right
    exact ⟨2 * a * (r.val : ℤ), by ring⟩
  simp only [hdiv]
  by_cases hb : (d : ℤ) ∣ b
  · simp only [hb, if_true]
    rw [exp_eq, char_int, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hb' : (d : ℤ) * (b/(d : ℤ)) = b := by
      rw [mul_comm, Int.ediv_mul_cancel hb]
    rw [show (d : ℤ) * a * (r.val : ℤ) ^ 2 + b * (r.val : ℤ) + c =
        (d : ℤ) * (a * (r.val : ℤ) ^ 2 + (b/(d : ℤ)) * (r.val : ℤ) + 0) + c by
      linear_combination -(r.val : ℤ) * hb']
    rw [e_add, e_scale q d (NeZero.ne d)]
    ring
  · simp [hb]

lemma complete_square (q : ℕ) [NeZero q] (a b : ℤ)
    (hu : IsUnit ((2 : ZMod q) * (a : ZMod q)))
    (hv : IsUnit ((4 : ZMod q) * (a : ZMod q))) :
    quadExpSum q a b 0 =
      stdChar q (-((b : ZMod q) ^ 2) * (4 * (a : ZMod q))⁻¹) * quadGaussSum q a := by
  let A : ZMod q := a
  let B : ZMod q := b
  let t : ZMod q := B * (2 * A)⁻¹
  have ht : 2 * A * t = B := by
    calc
      2 * A * t = B * ((2 * A) * (2 * A)⁻¹) := by dsimp [t]; ring
      _ = B := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]
  have ht' : 4 * A * (A * t ^ 2) = B ^ 2 := by
    linear_combination (2 * A * t + B) * ht
  have hc : A * t ^ 2 = B ^ 2 * (4 * A)⁻¹ := by
    calc
      A * t ^ 2 = (4 * A)⁻¹ * (4 * A * (A * t ^ 2)) := by
        rw [← mul_assoc, ZMod.inv_mul_of_unit _ hv, one_mul]
      _ = B ^ 2 * (4 * A)⁻¹ := by rw [ht', mul_comm]
  unfold quadExpSum quadGaussSum
  change (∑ x : ZMod q, stdChar q (A * x ^ 2 + B * x + (0 : ℤ))) =
    stdChar q (-(B ^ 2) * (4 * A)⁻¹) * ∑ x : ZMod q, stdChar q (A * x ^ 2)
  simp only [Int.cast_zero, add_zero]
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => stdChar q (A * x ^ 2)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change stdChar q (A * x ^ 2 + B * x) = stdChar q (-(B ^ 2) * (4 * A)⁻¹) *
    stdChar q (A * (x + t) ^ 2)
  simp only [char_eq, ← AddChar.map_add_eq_mul]
  congr 1
  linear_combination -x * ht-hc

end QuadraticExponentialSum

open QuadraticExponentialSum

theorem OMA.solution : type_of% @OMA.S_mo_377333.main := by
  intro p n inst hp hn a2 a1 a0 h
  dsimp only
  let v := padicValInt p a2
  let a := a2 / (p ^ v : ℤ)
  change (if ¬ ((p ^ v : ℤ) ∣ a1) then quadExpSum (p ^ n) a2 a1 a0 = 0 else
    quadExpSum (p ^ n) a2 a1 a0 =
      (p : ℂ) ^ v * stdChar (p ^ n) (a0 : ZMod (p ^ n)) *
      stdChar (p ^ (n-v)) (-((a1 / (p ^ v : ℤ) : ℤ) : ZMod (p ^ (n-v))) ^ 2 *
        ((4 : ZMod (p ^ (n-v))) * (a : ZMod (p ^ (n-v))))⁻¹) *
      (p : ℂ) ^ ((n-v)/2) *
      (if Even (n-v) then 1 else quadGaussSum p a))
  have hd : (p ^ v : ℤ) ∣ a2 := (padicValInt_dvd_iff v a2).2 (Or.inr le_rfl)
  have ha2 : (p ^ v : ℤ) * a = a2 := by
    dsimp [a]
    rw [mul_comm, Int.ediv_mul_cancel hd]
  have hv : v < n := by
    by_contra! hh
    exact h ((padicValInt_dvd_iff n a2).2 (Or.inr hh))
  have hN : p ^ n = p ^ v * p ^ (n-v) := by rw [← pow_add]; congr 1; omega
  have ha : ¬ (p : ℤ) ∣ a := by
    rintro ⟨k, hk⟩
    have hh : (p ^ (v + 1) : ℤ) ∣ a2 := ⟨k, by rw [← ha2, hk, pow_succ, mul_assoc]⟩
    have hne : a2 ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
    have := ((padicValInt_dvd_iff (v + 1) a2).1 hh).resolve_left hne
    omega
  have hr := reduction (p ^ n) (p ^ v) (p ^ (n-v)) hN a a1 a0
  rw [Nat.cast_pow, Nat.cast_pow, ha2] at hr
  by_cases hb : (p ^ v : ℤ) ∣ a1
  · simp only [hb, not_true_eq_false, if_false, if_true] at hr ⊢
    rw [hr]
    have hu : IsUnit (2 : ZMod (p ^ (n-v))) := by
      simpa using unit_int p (n-v) 2 (p_not_dvd_two p hp)
    have hua := unit_int p (n-v) a ha
    have h4 : IsUnit (4 : ZMod (p ^ (n-v))) := by
      convert hu.mul hu using 1
      norm_num
    rw [complete_square _ a _ (hu.mul hua) (h4.mul hua), gauss_eq, gauss_formula p hp a ha]
    rw [← gauss_eq p a]
    split_ifs <;> ring
  · simpa [hb] using hr
