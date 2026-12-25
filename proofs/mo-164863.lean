import OMAStatements.S_mo_164863

open OMA.S_mo_164863

namespace OMA.P164863


/-! ### Identities in a number t -/

/-- the product of (t - 1), ..., (t ^ n - 1) -/
def p (t : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (t ^ (i + 1) - 1)

/-- the product of (x - 1), (x - t), ..., (x - t ^ (k - 1)) -/
def fall (t x : ℚ) (k : ℕ) : ℚ := ∏ i ∈ Finset.range k, (x - t ^ i)

theorem p_succ (t : ℚ) (n : ℕ) : p t (n + 1) = p t n * (t ^ (n + 1) - 1) := Finset.prod_range_succ _ _

theorem fall_succ (t x : ℚ) (k : ℕ) : fall t x (k + 1) = fall t x k * (x - t ^ k) := Finset.prod_range_succ _ _

theorem p_ne {t : ℚ} (ht : 1 < t) (n : ℕ) : p t n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 (fun i _ => ?_)
  have := one_lt_pow₀ ht (Nat.succ_ne_zero i)
  exact (sub_pos.2 this).ne'

theorem ch (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]

theorem fall_shift (t : ℚ) (m k : ℕ) : fall t (t ^ (m + 1)) (k + 1) = (t ^ (m + 1) - 1) * t ^ k * fall t (t ^ m) k := by
  unfold fall
  rw [Finset.prod_range_succ', pow_zero]
  have e : ∀ i ∈ Finset.range k, t ^ (m + 1) - t ^ (i + 1) = t * (t ^ m - t ^ i) := by
    intro i _
    ring
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

theorem fall_p (t : ℚ) (j : ℕ) : ∀ k : ℕ, fall t (t ^ (j + k)) k * p t j = t ^ (k.choose 2) * p t (j + k)
  | 0 => by simp [fall]
  | k + 1 => by
    rw [← add_assoc, fall_shift, p_succ, ch, pow_add]
    linear_combination ((t ^ (j + k + 1) - 1) * t ^ k) * fall_p t j k

theorem fall_zero (t : ℚ) {a k : ℕ} (h : a < k) : fall t (t ^ a) k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (sub_self _)

/-- the Gaussian binomial coefficients -/
def G (t : ℚ) : ℕ → ℕ → ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | b + 1, k + 1 => G t b k + t ^ (k + 1) * G t b (k + 1)

theorem G_z (t : ℚ) : ∀ b, G t b 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem G_s (t : ℚ) (b k : ℕ) : G t (b + 1) (k + 1) = G t b k + t ^ (k + 1) * G t b (k + 1) := rfl

theorem G_big (t : ℚ) : ∀ b k, b < k → G t b k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | b + 1, k + 1, h => by
    rw [G_s, G_big t b k (by omega), G_big t b (k + 1) (by omega), mul_zero, add_zero]

theorem G_p (t : ℚ) : ∀ n k j, k + j = n → G t n k * (p t k * p t j) = p t n
  | n, 0, j, h => by
    have : j = n := by omega
    subst this
    rw [G_z]
    simp [p]
  | 0, k + 1, j, h => absurd h (by omega)
  | n + 1, k + 1, 0, h => by
    have : k = n := by omega
    subst this
    have h1 := G_p t k k 0 (by omega)
    rw [G_s, G_big t k (k + 1) (by omega), p_succ]
    linear_combination (t ^ (k + 1) - 1) * h1
  | n + 1, k + 1, j + 1, h => by
    have h1 := G_p t n k (j + 1) (by omega)
    have h2 := G_p t n (k + 1) j (by omega)
    have e : n + 1 = (k + 1) + (j + 1) := by omega
    rw [G_s, p_succ t n, e, pow_add]
    rw [p_succ t k] at h2 ⊢
    rw [p_succ t j] at h1 ⊢
    linear_combination (t ^ (k + 1) - 1) * h1 + t ^ (k + 1) * (t ^ (j + 1) - 1) * h2

theorem newton (t x : ℚ) (b : ℕ) : x ^ b = ∑ k ∈ Finset.range (b + 1), G t b k * fall t x k := by
  induction b with
  | zero => simp [G_z, fall]
  | succ b ih =>
    rw [Finset.sum_range_succ']
    have e : ∀ k ∈ Finset.range (b + 1), G t (b + 1) (k + 1) * fall t x (k + 1) =
        G t b k * fall t x (k + 1) + t ^ (k + 1) * G t b (k + 1) * fall t x (k + 1) := by
      intro k _
      rw [G_s]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    have e2 : ∑ k ∈ Finset.range (b + 1), t ^ (k + 1) * G t b (k + 1) * fall t x (k + 1) + G t (b + 1) 0 * fall t x 0 =
        ∑ k ∈ Finset.range (b + 1), t ^ k * G t b k * fall t x k := by
      have h := Finset.sum_range_succ' (fun k => t ^ k * G t b k * fall t x k) (b + 1)
      rw [Finset.sum_range_succ, G_big t b (b + 1) (by omega)] at h
      simp only [G_z, pow_zero, mul_zero, zero_mul, add_zero, one_mul] at h ⊢
      exact h.symm
    rw [add_assoc, e2, ← Finset.sum_add_distrib, pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [fall_succ]
    ring

/-! ### The counts -/

section

variable (F : Type) [Field F] [Fintype F]

theorem q_gt : 1 < q F := by
  unfold q
  exact_mod_cast Fintype.one_lt_card

theorem q_ne : q F ≠ 0 := (zero_lt_one.trans (q_gt F)).ne'

theorem cast_prod (m k : ℕ) (h : k ≤ m) :
    ((∏ i : Fin k, (Fintype.card F ^ m - Fintype.card F ^ (i : ℕ)) : ℕ) : ℚ) = fall (q F) (q F ^ m) k := by
  rw [Nat.cast_prod, fall, Finset.prod_range]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (i.2.le.trans h))]
  push_cast
  rfl

theorem gl_eq (n : ℕ) : gl F n = q F ^ (n.choose 2) * p (q F) n := by
  have h := fall_p (q F) 0 n
  rw [zero_add] at h
  rw [← h, gl, Matrix.card_GL_field, cast_prod F n n le_rfl]
  simp [p]

theorem gl_ne (n : ℕ) : gl F n ≠ 0 := by
  rw [gl_eq]
  exact mul_ne_zero (pow_ne_zero _ (q_ne F)) (p_ne (q_gt F) n)

theorem span_iff (m k : ℕ) (v : Fin m → (Fin k → F)) :
    Submodule.span F (Set.range v) = ⊤ ↔ LinearIndependent F (fun (i : Fin k) (j : Fin m) => v j i) := by
  have h1 : (Matrix.of v).rank = Module.finrank F (Submodule.span F (Set.range v)) :=
    Matrix.rank_eq_finrank_span_row (Matrix.of v)
  have h2 : (Matrix.of v).rank = Module.finrank F (Submodule.span F (Set.range (fun (i : Fin k) (j : Fin m) => v j i))) :=
    Matrix.rank_eq_finrank_span_cols (Matrix.of v)
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  unfold Set.finrank
  rw [← h2, h1]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fin_fun]
  · intro h
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← h, Module.finrank_fin_fun]

theorem card_stable (m k : ℕ) :
    (Nat.card {v : Fin m → (Fin k → F) // Submodule.span F (Set.range v) = ⊤} : ℚ) = fall (q F) (q F ^ m) k := by
  have e : Nat.card {v : Fin m → (Fin k → F) // Submodule.span F (Set.range v) = ⊤} =
      Nat.card {s : Fin k → (Fin m → F) // LinearIndependent F s} :=
    Nat.card_congr ((Equiv.piComm (fun (_ : Fin m) (_ : Fin k) => F)).subtypeEquiv (fun v => span_iff F m k v))
  rw [e]
  by_cases h : k ≤ m
  · have h1 := card_linearIndependent (K := F) (V := Fin m → F) (k := k) (by rw [Module.finrank_fin_fun]; exact h)
    rw [h1, Module.finrank_fin_fun, cast_prod F m k h]
  · rw [fall_zero _ (by omega)]
    have : IsEmpty {s : Fin k → (Fin m → F) // LinearIndependent F s} := by
      refine ⟨fun s => h ?_⟩
      have h1 := s.2.fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_fin_fun] at h1
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- the coefficients of the framed series -/
theorem framed_coeff (m k : ℕ) : q F ^ (k.choose 2) * stable F m k = fall (q F) (q F ^ m) k / p (q F) k := by
  unfold stable
  rw [card_stable, gl_eq]
  have h1 := pow_ne_zero (k.choose 2) (q_ne F)
  have h2 := p_ne (q_gt F) k
  field_simp

theorem unframed_coeff (n : ℕ) : q F ^ (n.choose 2) / gl F n = 1 / p (q F) n := by
  rw [gl_eq]
  have h1 := pow_ne_zero (n.choose 2) (q_ne F)
  have h2 := p_ne (q_gt F) n
  field_simp

theorem framed_succ (m : ℕ) : framed F (m + 1) = framed F m * (1 + PowerSeries.C (q F ^ m) * PowerSeries.X) := by
  ext k
  rw [mul_add, mul_one, map_add, mul_left_comm, PowerSeries.coeff_C_mul]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_mul_X, mul_zero, add_zero]
    simp only [framed, PowerSeries.coeff_mk, framed_coeff]
    simp [fall]
  · rw [PowerSeries.coeff_succ_mul_X]
    simp only [framed, PowerSeries.coeff_mk, framed_coeff]
    have h2 := p_ne (q_gt F) k
    have h3 := p_ne (q_gt F) (k + 1)
    have h4 : q F ^ m * (fall (q F) (q F ^ m) k / p (q F) k) =
        q F ^ m * (q F ^ (k + 1) - 1) * fall (q F) (q F ^ m) k / p (q F) (k + 1) := by
      rw [p_succ] at h3 ⊢
      have h5 := right_ne_zero_of_mul h3
      field_simp
    rw [h4, ← add_div, fall_shift, fall_succ]
    congr 1
    ring

theorem framed_prod (m : ℕ) : framed F m = ∏ j ∈ Finset.range m, (1 + PowerSeries.C (q F ^ j) * PowerSeries.X) := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero]
    ext k
    simp only [framed, PowerSeries.coeff_mk, framed_coeff, PowerSeries.coeff_one]
    rcases k with _ | k
    · simp [fall, p]
    · rw [fall_zero _ (Nat.succ_pos k), zero_div, if_neg (Nat.succ_ne_zero k)]
  | succ m ih => rw [framed_succ, ih, Finset.prod_range_succ]

theorem unframed_step : PowerSeries.rescale (q F) (unframed F) = (1 + PowerSeries.X) * unframed F := by
  ext k
  rw [PowerSeries.coeff_rescale, add_mul, one_mul, map_add]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, pow_zero, one_mul, add_zero]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [unframed, PowerSeries.coeff_mk, unframed_coeff]
    have h2 := p_ne (q_gt F) k
    have h3 := p_ne (q_gt F) (k + 1)
    rw [p_succ] at h3 ⊢
    have h5 := right_ne_zero_of_mul h3
    field_simp
    ring

theorem framed_wall (m : ℕ) : PowerSeries.rescale (q F ^ m) (unframed F) = framed F m * unframed F := by
  induction m with
  | zero =>
    rw [pow_zero, PowerSeries.rescale_one, framed_prod, Finset.prod_range_zero, one_mul]
    rfl
  | succ m ih =>
    have h1 : PowerSeries.rescale (q F ^ (m + 1)) (unframed F) =
        PowerSeries.rescale (q F ^ m) (PowerSeries.rescale (q F) (unframed F)) := by
      rw [PowerSeries.rescale_rescale, pow_succ']
    have h2 : PowerSeries.rescale (q F ^ m) (PowerSeries.X : PowerSeries ℚ) = PowerSeries.C (q F ^ m) * PowerSeries.X := by
      rw [PowerSeries.rescale_X]
    rw [h1, unframed_step, map_mul, map_add, map_one, h2, ih, framed_succ]
    ring

/-! ### The primitive wall -/

theorem all_eq (a b : ℕ) : all F (a, b) = q F ^ (a * b) / (gl F a * gl F b) := by
  have h : Nat.card (Fin b → Fin a → F) = Fintype.card F ^ (a * b) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
  unfold all q
  congr 1
  rw [← Nat.cast_pow, ← h]
  rfl

theorem wall_left (d : ℕ × ℕ) : tw F (S2 F) (S1 F) d = all F d := by
  obtain ⟨a, b⟩ := d
  unfold tw
  rw [Finset.sum_eq_single (0, a), Finset.sum_eq_single (b, 0), all_eq]
  · simp only [S1, S2, if_true, euler]
    have e : -(((a : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ) * (b : ℤ)) = ((a * b : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, zpow_natCast]
    have h1 := gl_ne F a
    have h2 := gl_ne F b
    field_simp
  · rintro ⟨y, z⟩ hy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have : z ≠ 0 := by
      rintro rfl
      exact hne (by simp_all)
    simp [S1, this]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
  · rintro ⟨x, y⟩ hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : x ≠ 0 := by
      rintro rfl
      exact hne (by simp_all)
    refine Finset.sum_eq_zero (fun z _ => ?_)
    simp [S2, this]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

theorem inner (j c : ℕ) : tw F (S1 F) (S12 F) (j + c, c) = q F ^ (-(c * j : ℕ) : ℤ) / (gl F j * gl F c) := by
  unfold tw
  rw [Finset.sum_eq_single (j, c), Finset.sum_eq_single (0, c)]
  · simp only [S1, S12, if_true, euler]
    have e : -(((c : ℕ) : ℤ) * (j : ℤ) + (c : ℤ) * ((0 : ℕ) : ℤ) - (c : ℤ) * ((0 : ℕ) : ℤ)) = (-(c * j : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    have h1 := gl_ne F j
    have h2 := gl_ne F c
    field_simp
  · rintro ⟨y, z⟩ hy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have : y ≠ 0 := by
      rintro rfl
      exact hne (by simp_all)
    simp [S1, this]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
  · rintro ⟨x, y⟩ hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine Finset.sum_eq_zero (fun z hz => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
    by_cases h0 : z.1 = 0
    · have h1 : y ≠ z.2 := by
        intro h2
        refine hne (Prod.ext ?_ ?_) <;> simp only at hx hz ⊢ <;> omega
      simp [S12, h1]
    · simp [S1, h0]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

theorem inner_zero (a c : ℕ) (h : a < c) : tw F (S1 F) (S12 F) (a, c) = 0 := by
  unfold tw
  refine Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun z hz => ?_))
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hz
  by_cases h0 : z.1 = 0
  · have h1 : x.2 ≠ z.2 := by
      simp only at hx hz
      omega
    simp [S12, h1]
  · simp [S1, h0]

theorem outer (f : ℕ × ℕ → ℚ) (a b : ℕ) : tw F f (S2 F) (a, b) =
    ∑ c ∈ Finset.range (b + 1), q F ^ (-((b - c) * c : ℕ) : ℤ) * f (a, c) / gl F (b - c) := by
  unfold tw
  rw [Finset.sum_eq_single (a, 0), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [S2, if_true, euler]
    have e : -(((0 : ℕ) : ℤ) * (a : ℤ) + ((b - c : ℕ) : ℤ) * (c : ℤ) - ((0 : ℕ) : ℤ) * (c : ℤ)) =
        (-((b - c) * c : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    ring
  · rintro ⟨x, y⟩ hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : y ≠ 0 := by
      rintro rfl
      exact hne (by simp_all)
    refine Finset.sum_eq_zero (fun z _ => ?_)
    simp [S2, this]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

theorem ch_add (c j : ℕ) : (c + j).choose 2 = c.choose 2 + j.choose 2 + c * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, ch, ch, ih]
    ring

theorem wall_right (d : ℕ × ℕ) : tw F (tw F (S1 F) (S12 F)) (S2 F) d = all F d := by
  obtain ⟨a, b⟩ := d
  have hq := q_ne F
  rw [outer, all_eq, pow_mul, newton (q F) (q F ^ a) b, Finset.sum_div]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  rw [Finset.mem_range] at hc
  obtain ⟨i, rfl⟩ : ∃ i, b = c + i := ⟨b - c, by omega⟩
  rw [Nat.add_sub_cancel_left]
  by_cases h : c ≤ a
  · obtain ⟨j, rfl⟩ : ∃ j, a = j + c := ⟨a - c, by omega⟩
    have h1 := fall_p (q F) j c
    have h2 := G_p (q F) (c + i) c i rfl
    have pc := p_ne (q_gt F) c
    have pi := p_ne (q_gt F) i
    have pj := p_ne (q_gt F) j
    have pci := p_ne (q_gt F) (c + i)
    have pjc := p_ne (q_gt F) (j + c)
    have e1 : fall (q F) (q F ^ (j + c)) c = q F ^ (c.choose 2) * p (q F) (j + c) / p (q F) j := by
      rw [eq_div_iff pj, h1]
    have e2 : G (q F) (c + i) c = p (q F) (c + i) / (p (q F) c * p (q F) i) := by
      rw [eq_div_iff (mul_ne_zero pc pi), h2]
    rw [inner, e1, e2]
    have z : ∀ n : ℕ, q F ^ (-(n : ℤ)) = (q F ^ n)⁻¹ := fun n => by rw [zpow_neg, zpow_natCast]
    rw [z, z, gl_eq, gl_eq, gl_eq, gl_eq, gl_eq, mul_comm i c]
    rw [ch_add c i, add_comm j c, ch_add c j]
    rw [add_comm j c] at pjc
    simp only [pow_add]
    field_simp
  · rw [inner_zero F a c (by omega), fall_zero _ (by omega)]
    simp

end

/-! ### Polynomiality -/

/-- the Gaussian binomial coefficients as polynomials -/
noncomputable def GP : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | b + 1, k + 1 => GP b k + Polynomial.X ^ (k + 1) * GP b (k + 1)

theorem GP_z : ∀ b, GP b 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem GP_s (b k : ℕ) : GP (b + 1) (k + 1) = GP b k + Polynomial.X ^ (k + 1) * GP b (k + 1) := rfl

theorem GP_eval (n : ℤ) (b : ℕ) : ∀ k, (((GP b k).eval n : ℤ) : ℚ) = G (n : ℚ) b k := by
  induction b with
  | zero =>
    intro k
    rcases k with _ | k
    · rw [GP_z, G_z, Polynomial.eval_one, Int.cast_one]
    · have h1 : GP 0 (k + 1) = 0 := rfl
      have h2 : G (n : ℚ) 0 (k + 1) = 0 := rfl
      rw [h1, h2, Polynomial.eval_zero, Int.cast_zero]
  | succ b ih =>
    intro k
    rcases k with _ | k
    · rw [GP_z, G_z, Polynomial.eval_one, Int.cast_one]
    · rw [G_s, ← ih k, ← ih (k + 1), GP_s, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
      push_cast
      rfl

theorem GP_one (b : ℕ) : ∀ k, (GP b k).eval 1 = (b.choose k : ℤ) := by
  induction b with
  | zero =>
    intro k
    rcases k with _ | k
    · rw [GP_z, Polynomial.eval_one, Nat.choose_self, Nat.cast_one]
    · have h1 : GP 0 (k + 1) = 0 := rfl
      rw [h1, Polynomial.eval_zero, Nat.choose_zero_succ, Nat.cast_zero]
  | succ b ih =>
    intro k
    rcases k with _ | k
    · rw [GP_z, Polynomial.eval_one, Nat.choose_zero_right, Nat.cast_one]
    · rw [GP_s, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ih k, ih (k + 1),
        one_pow, one_mul, Nat.choose_succ_succ, Nat.cast_add]

theorem stable_G (F : Type) [Field F] [Fintype F] (m k : ℕ) : stable F m k = G (q F) m k := by
  have hq := pow_ne_zero (k.choose 2) (q_ne F)
  have h := framed_coeff F m k
  have pk := p_ne (q_gt F) k
  by_cases hk : k ≤ m
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + k := ⟨m - k, by omega⟩
    have pj := p_ne (q_gt F) j
    have h1 := fall_p (q F) j k
    have h2 := G_p (q F) (j + k) k j (by omega)
    rw [eq_div_iff pk] at h
    have h3 : (q F ^ (k.choose 2) * (p (q F) k * p (q F) j)) * (stable F (j + k) k - G (q F) (j + k) k) = 0 := by
      linear_combination p (q F) j * h + h1 - q F ^ (k.choose 2) * h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero hq (mul_ne_zero pk pj)))
  · rw [fall_zero _ (by omega), zero_div] at h
    rw [G_big _ _ _ (by omega)]
    exact (mul_eq_zero.1 h).resolve_left hq

end OMA.P164863

theorem OMA.solution : type_of% @OMA.S_mo_164863.main := by
  refine ⟨fun F _ _ => ⟨OMA.P164863.framed_prod F, OMA.P164863.framed_wall F, funext (OMA.P164863.wall_left F),
    funext (OMA.P164863.wall_right F)⟩, fun m => ⟨OMA.P164863.GP m, fun F _ _ k => ?_, OMA.P164863.GP_one m⟩⟩
  exact (OMA.P164863.stable_G F m k).trans (OMA.P164863.GP_eval _ m k).symm
