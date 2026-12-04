import OMAStatements.S_arxiv_2610_20182

open OMA.S_arxiv_2610_20182

namespace OMA.S_arxiv_2610_20182

lemma e_natCast_eq (m : ℕ) [NeZero m] (a : ℕ) :
    e m (a : ZMod m) = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / m) := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have ha : ((a % m : ℕ) : ℂ) + (m : ℂ) * (a / m : ℕ) = (a : ℂ) := by
    exact_mod_cast Nat.mod_add_div a m
  have hp : Complex.exp (2 * Real.pi * Complex.I * (a / m : ℕ)) = 1 := by
    rw [mul_comm, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  unfold e
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ha]
  rw [show 2 * Real.pi * Complex.I * (((a % m : ℕ) : ℂ) + (m : ℂ) * (a / m : ℕ)) / m =
      2 * Real.pi * Complex.I * (a % m : ℕ) / m +
        2 * Real.pi * Complex.I * (a / m : ℕ) by field_simp]
  rw [Complex.exp_add, hp, mul_one]

lemma e_add_eq (m : ℕ) [NeZero m] (a b : ZMod m) :
    e m (a + b) = e m a * e m b := by
  have hab : ((a.val + b.val : ℕ) : ZMod m) = a + b := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hab, e_natCast_eq, Nat.cast_add, mul_add, add_div, Complex.exp_add]
  rfl

lemma e_reduce_eq (n q : ℕ) [NeZero n] [NeZero q]
    (a : ZMod (n * q)) (x : ZMod q) :
    e (n * q) (a * ((n : ZMod (n * q)) * (x.val : ZMod (n * q)))) =
      e q (ZMod.castHom (Dvd.intro_left n rfl) (ZMod q) a * x) := by
  have ha : (a.val : ZMod (n * q)) = a := ZMod.natCast_zmod_val a
  have hx : (x.val : ZMod q) = x := ZMod.natCast_zmod_val x
  have hr : ZMod.castHom (Dvd.intro_left n rfl) (ZMod q) a = (a.val : ZMod q) := by
    conv_lhs => rw [← ha, map_natCast]
  have hl : a * ((n : ZMod (n * q)) * (x.val : ZMod (n * q))) =
      ((a.val * (n * x.val) : ℕ) : ZMod (n * q)) := by
    simp only [Nat.cast_mul, ha]
  have hr' : ZMod.castHom (Dvd.intro_left n rfl) (ZMod q) a * x =
      ((a.val * x.val : ℕ) : ZMod q) := by
    simp only [Nat.cast_mul, hx, hr]
  rw [hl, hr', e_natCast_eq, e_natCast_eq]
  push_cast
  congr 1
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

end OMA.S_arxiv_2610_20182

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20182.main := by
  intro n q _ _ h d n₂
  classical
  unfold charSum kl
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  rw [add_mul]
  rw [show (h : ZMod (n * q)) * (b : ZMod (n * q)) +
      ((d : ZMod (n * q)) * ((b⁻¹ : (ZMod (n * q))ˣ) : ZMod (n * q)) +
        (n : ZMod (n * q)) * ((x : ZMod q).val : ZMod (n * q)) *
          ((b⁻¹ : (ZMod (n * q))ˣ) : ZMod (n * q))) =
      ((h : ZMod (n * q)) * (b : ZMod (n * q)) +
        ((b⁻¹ : (ZMod (n * q))ˣ) : ZMod (n * q)) * (d : ZMod (n * q))) +
      ((b⁻¹ : (ZMod (n * q))ˣ) : ZMod (n * q)) *
        ((n : ZMod (n * q)) * ((x : ZMod q).val : ZMod (n * q))) by ring]
  conv_rhs => rw [e_add_eq (n * q), e_reduce_eq, mul_assoc]
  rw [e_add_eq q]
