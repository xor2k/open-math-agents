import OMAStatements.S_mo_402196

open OMA.S_mo_402196

namespace OMA.P402196

open Polynomial

/-- a nonvanishing function with given logarithmic derivative -/
def LD (f : ℂ → ℂ) (l t : ℂ) : Prop := f t ≠ 0 ∧ HasDerivAt f (f t * l) t

theorem LD.mul {f g : ℂ → ℂ} {l r t : ℂ} (hf : LD f l t) (hg : LD g r t) : LD (fun s => f s * g s) (l + r) t :=
  ⟨mul_ne_zero hf.1 hg.1, (hf.2.mul hg.2).congr_deriv (by ring)⟩

theorem LD.prod {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {l : ι → ℂ} {t : ℂ} (h : ∀ i ∈ s, LD (f i) (l i) t) :
    LD (fun u => ∏ i ∈ s, f i u) (∑ i ∈ s, l i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simpa using hasDerivAt_const t (1 : ℂ)⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem LD.zpow {f : ℂ → ℂ} {l t : ℂ} (hf : LD f l t) (k : ℤ) : LD (fun s => f s ^ k) (k * l) t := by
  refine ⟨zpow_ne_zero k hf.1, ((hasDerivAt_zpow k (f t) (Or.inl hf.1)).comp t hf.2).congr_deriv ?_⟩
  rw [zpow_sub_one₀ hf.1]
  have := hf.1
  field_simp

theorem LD.inv {f : ℂ → ℂ} {l t : ℂ} (hf : LD f l t) : LD (fun s => (f s)⁻¹) (-l) t := by
  have h := hf.zpow (-1)
  simp only [zpow_neg_one] at h
  convert h using 1
  push_cast; ring

/-- the coordinate `j` of the moving tuple -/
theorem coord {d : ℕ} (y : Fin d → ℂ) (i j : Fin d) :
    HasDerivAt (fun t => Function.update y i t j) (if j = i then 1 else 0) (y i) := by
  by_cases h : j = i
  · subst h
    simpa using hasDerivAt_id' (y j)
  · simpa [h] using hasDerivAt_const (y i) (y j)

theorem LD.of {f : ℂ → ℂ} {f' t : ℂ} (h0 : f t ≠ 0) (h : HasDerivAt f f' t) : LD f (f' / f t) t :=
  ⟨h0, h.congr_deriv (by field_simp)⟩

theorem potential {m d : ℕ} (z : Fin m → ℂ) (y : Fin d → ℂ) (c : ℂ) (hy : Function.Injective y)
    (hyz : ∀ i a, y i ≠ z a) (k : Fin m → ℤ) (i : Fin d) :
    LD (fun t => expW z k c (Function.update y i t)) (dW z (fun a => (k a : ℂ)) c y i) (y i) := by
  classical
  have hu : Function.update y i (y i) = y := Function.update_eq_self i y
  have h1 : LD (fun t => ∏ j, (Complex.exp (c * Function.update y i t j) *
      ∏ a, (Function.update y i t j - z a) ^ k a))
      (∑ j, (c * (if j = i then 1 else 0) + ∑ a, (k a : ℂ) * ((if j = i then 1 else 0) / (y j - z a)))) (y i) := by
    refine LD.prod _ fun j _ => LD.mul ?_ (LD.prod _ fun a _ => LD.zpow ?_ _)
    · refine ⟨Complex.exp_ne_zero _, ((coord y i j).const_mul c).cexp⟩
    · have h := LD.of (f := fun t => Function.update y i t j - z a) (t := y i)
        (by simpa [hu] using sub_ne_zero.2 (hyz j a)) ((coord y i j).sub_const (z a))
      simpa only [hu] using h
  have h2 : LD (fun t => ∏ p, ∏ q ∈ Finset.univ.erase p, (Function.update y i t p - Function.update y i t q)⁻¹)
      (∑ p, ∑ q ∈ Finset.univ.erase p,
        -((((if p = i then 1 else 0) - (if q = i then 1 else 0) : ℂ)) / (y p - y q))) (y i) := by
    refine LD.prod _ fun p _ => LD.prod _ fun q hq => LD.inv ?_
    have hpq : y p ≠ y q := fun h => (Finset.ne_of_mem_erase hq) (hy h).symm
    have h := LD.of (f := fun t => Function.update y i t p - Function.update y i t q) (t := y i)
      (by simpa [hu] using sub_ne_zero.2 hpq) ((coord y i p).sub (coord y i q))
    simpa only [hu] using h
  have h3 := h1.mul h2
  have e1 : (∑ j, (c * (if j = i then 1 else 0) + ∑ a, (k a : ℂ) * ((if j = i then 1 else 0) / (y j - z a))))
      = c + ∑ a, (k a : ℂ) / (y i - z a) := by
    rw [Finset.sum_eq_single i]
    · simp [div_eq_mul_inv]
    · intro j _ hj
      simp [hj]
    · simp
  have e2 : (∑ p, ∑ q ∈ Finset.univ.erase p,
        -((((if p = i then 1 else 0) - (if q = i then 1 else 0) : ℂ)) / (y p - y q)))
      = - ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have a1 : ∑ q ∈ Finset.univ.erase i,
        -((((if i = i then 1 else 0) - (if q = i then 1 else 0) : ℂ)) / (y i - y q))
        = - ∑ j ∈ Finset.univ.erase i, 1 / (y i - y j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp [Finset.ne_of_mem_erase hq]
    have a2 : ∑ p ∈ Finset.univ.erase i, ∑ q ∈ Finset.univ.erase p,
        -((((if p = i then 1 else 0) - (if q = i then 1 else 0) : ℂ)) / (y p - y q))
        = - ∑ j ∈ Finset.univ.erase i, 1 / (y i - y j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpi := Finset.ne_of_mem_erase hp
      rw [Finset.sum_eq_single i]
      · have : y p - y i ≠ 0 := sub_ne_zero.2 fun h => hpi (hy h)
        have h' : y i - y p ≠ 0 := sub_ne_zero.2 fun h => hpi (hy h).symm
        simp only [hpi, if_false, if_true, zero_sub]
        rw [neg_div, neg_neg, ← neg_sub (y i) (y p), div_neg]
      · intro q _ hq
        simp [hq, hpi]
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨fun h => hpi h.symm, Finset.mem_univ i⟩) h
    rw [a1, a2, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [e1, e2, ← sub_eq_add_neg] at h3
  exact h3

section roots
variable {d : ℕ} (y : Fin d → ℂ)

theorem Q_eval (i : Fin d) : (Q y).eval (y i) = 0 := by
  unfold Q
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- the cofactor of the root `y i` -/
noncomputable def R (i : Fin d) : ℂ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (y j))

theorem Q_eq (i : Fin d) : Q y = (X - C (y i)) * R y i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem R_eval (hy : Function.Injective y) (i : Fin d) : (R y i).eval (y i) ≠ 0 := by
  unfold R
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hy h).symm

theorem dprod_eval {ι : Type} [DecidableEq ι] (s : Finset ι) (w : ι → ℂ) (t : ℂ) (h : ∀ j ∈ s, t ≠ w j) :
    (derivative (∏ j ∈ s, (X - C (w j)))).eval t = (∏ j ∈ s, (X - C (w j))).eval t * ∑ j ∈ s, 1 / (t - w j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 : t - w a ≠ 0 := sub_ne_zero.2 (h a (Finset.mem_insert_self a s))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul]
    simp only [eval_add, eval_mul, h1, derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, eval_sub, eval_X,
      eval_C]
    field_simp

theorem dQ (i : Fin d) : (derivative (Q y)).eval (y i) = (R y i).eval (y i) := by
  rw [Q_eq y i, derivative_mul]
  simp

theorem ddQ (hy : Function.Injective y) (i : Fin d) : (derivative (derivative (Q y))).eval (y i)
    = (R y i).eval (y i) * ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) := by
  have h := dprod_eval (Finset.univ.erase i) y (y i)
    (fun j hj h => (Finset.ne_of_mem_erase hj) (hy h).symm)
  have e : (derivative (derivative (Q y))).eval (y i) = 2 * (derivative (R y i)).eval (y i) := by
    rw [Q_eq y i, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, derivative_add, derivative_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    ring
  rw [e, show derivative (R y i) = derivative (∏ j ∈ Finset.univ.erase i, (X - C (y j))) from rfl, h]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Q_dvd (hy : Function.Injective y) (F : ℂ[X]) (h : ∀ i, F.eval (y i) = 0) : Q y ∣ F := by
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i _ => dvd_iff_isRoot.2 (h i)
  exact pairwise_coprime_X_sub_C hy hij

theorem Q2_dvd (hy : Function.Injective y) (F : ℂ[X]) (h : ∀ i, F.eval (y i) = 0)
    (h' : ∀ i, (derivative F).eval (y i) = 0) : Q y * Q y ∣ F := by
  obtain ⟨G, rfl⟩ := Q_dvd y hy F h
  refine mul_dvd_mul_left _ (Q_dvd y hy G fun i => ?_)
  have := h' i
  rw [derivative_mul, eval_add, eval_mul, eval_mul, Q_eval, zero_mul, add_zero, dQ] at this
  exact (mul_eq_zero.1 this).resolve_left (R_eval y hy i)

end roots

theorem ode {m d : ℕ} (z : Fin m → ℂ) (y : Fin d → ℂ) (c : ℂ) (hy : Function.Injective y)
    (hyz : ∀ i a, y i ≠ z a) (κ : Fin m → ℂ) : (∀ i, dW z κ c y i = 0) ↔
      ∃ V : ℂ[X], (∏ a, (X - C (z a))) * derivative (derivative (Q y))
        - (C c * ∏ a, (X - C (z a)) + ∑ a, C (κ a) * ∏ b ∈ Finset.univ.erase a, (X - C (z b))) * derivative (Q y)
        + V * Q y = 0 := by
  classical
  set M : ℂ[X] := ∏ a, (X - C (z a)) with hM
  set F : ℂ[X] := M * derivative (derivative (Q y))
        - (C c * M + ∑ a, C (κ a) * ∏ b ∈ Finset.univ.erase a, (X - C (z b))) * derivative (Q y) with hF
  have hM0 : ∀ i, M.eval (y i) ≠ 0 := by
    intro i
    rw [hM, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by simpa using sub_ne_zero.2 (hyz i a)
  have hN : ∀ i a, (∏ b ∈ Finset.univ.erase a, (X - C (z b))).eval (y i) = M.eval (y i) / (y i - z a) := by
    intro i a
    rw [eq_div_iff (sub_ne_zero.2 (hyz i a)), hM, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), eval_mul, mul_comm]
    simp
  have key : ∀ i, F.eval (y i) = -(M.eval (y i) * (R y i).eval (y i) * dW z κ c y i) := by
    intro i
    rw [hF, eval_sub, eval_mul, eval_mul, ddQ y hy, dQ, eval_add, eval_mul, eval_C, eval_finset_sum]
    simp only [eval_mul, eval_C, hN]
    have e : ∑ a, κ a * (M.eval (y i) / (y i - z a)) = M.eval (y i) * ∑ a, κ a / (y i - z a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    unfold dW
    ring
  constructor
  · intro h
    obtain ⟨V, hV⟩ := Q_dvd y hy F fun i => by rw [key, h i]; simp
    refine ⟨-V, ?_⟩
    rw [hV]; ring
  · rintro ⟨V, hV⟩ i
    have h1 := congrArg (eval (y i)) hV
    rw [eval_add, eval_mul, Q_eval, mul_zero, add_zero, eval_zero, key] at h1
    exact (mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left (mul_ne_zero (hM0 i) (R_eval y hy i))

theorem antideriv (G : ℂ[X]) : ∃ S : ℂ[X], derivative S = G := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨S, rfl⟩ := hp
    obtain ⟨T, rfl⟩ := hq
    exact ⟨S + T, by simp⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial]
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ _ this]

theorem solve (c : ℂ) (G : ℂ[X]) : ∃ S : ℂ[X], derivative S + C c * S = G := by
  by_cases hc : c = 0
  · obtain ⟨S, hS⟩ := antideriv G
    exact ⟨S, by simp [hc, hS]⟩
  · have : ∀ (n : ℕ) (G : ℂ[X]), derivative^[n] G = 0 → ∃ S : ℂ[X], derivative S + C c * S = G := by
      intro n
      induction n with
      | zero => intro G h; exact ⟨0, by simpa using h.symm⟩
      | succ n ih =>
        intro G h
        rw [Function.iterate_succ_apply] at h
        obtain ⟨S, hS⟩ := ih (derivative G) h
        refine ⟨C c⁻¹ * (G - S), ?_⟩
        have hcc : C c * C c⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
        rw [derivative_C_mul, derivative_sub, ← hS]
        linear_combination (G - S) * hcc + C c⁻¹ * C c * S - C c⁻¹ * C c * S + S * hcc
    exact this (G.natDegree + 1) G (iterate_derivative_eq_zero (Nat.lt_succ_self _))

theorem wronsk {m d : ℕ} (z : Fin m → ℂ) (y : Fin d → ℂ) (c : ℂ) (hy : Function.Injective y)
    (hyz : ∀ i a, y i ≠ z a) (k : Fin m → ℕ) : (∀ i, dW z (fun a => (k a : ℂ)) c y i = 0) ↔
      ∃ P : ℂ[X], derivative P * Q y + C c * P * Q y - P * derivative (Q y) = ∏ a, (X - C (z a)) ^ k a := by
  classical
  set K : ℂ[X] := ∏ a, (X - C (z a)) ^ k a with hK
  have hK0 : ∀ i, K.eval (y i) ≠ 0 := by
    intro i
    rw [hK, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using sub_ne_zero.2 (hyz i a))
  have hdK : ∀ i, (derivative K).eval (y i) = K.eval (y i) * ∑ a, (k a : ℂ) / (y i - z a) := by
    intro i
    have : ∀ s : Finset (Fin m), (derivative (∏ a ∈ s, (X - C (z a)) ^ k a)).eval (y i)
        = (∏ a ∈ s, (X - C (z a)) ^ k a).eval (y i) * ∑ a ∈ s, (k a : ℂ) / (y i - z a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h2 : y i - z a ≠ 0 := sub_ne_zero.2 (hyz i a)
        have h3 : (derivative ((X - C (z a)) ^ k a)).eval (y i) = (y i - z a) ^ k a * ((k a : ℂ) / (y i - z a)) := by
          rw [derivative_X_sub_C_pow]
          simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_natCast]
          rcases Nat.eq_zero_or_pos (k a) with h | h
          · simp [h]
          · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
            rw [hn]
            simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
            field_simp
        rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul]
        simp only [eval_add, eval_mul, ih, h3, eval_pow, eval_sub, eval_X, eval_C]
        ring
    exact this Finset.univ
  constructor
  · intro h
    let v : Fin d → ℂ := fun i => -(K.eval (y i)) / (R y i).eval (y i)
    let P0 : ℂ[X] := Lagrange.interpolate Finset.univ y v
    have hP0 : ∀ i, P0.eval (y i) = v i := fun i =>
      Lagrange.eval_interpolate_at_node v hy.injOn (Finset.mem_univ i)
    have hd := Q2_dvd y hy (K - (derivative P0 * Q y + C c * P0 * Q y - P0 * derivative (Q y))) (fun i => ?_) fun i => ?_
    · obtain ⟨G, hG⟩ := hd
      obtain ⟨S, hS⟩ := solve c G
      refine ⟨P0 + Q y * S, ?_⟩
      have : K = (derivative P0 * Q y + C c * P0 * Q y - P0 * derivative (Q y)) + Q y * Q y * G := by
        rw [← hG]; ring
      rw [this, ← hS]
      simp only [derivative_add, derivative_mul]
      ring
    · have hR := R_eval y hy i
      simp only [eval_sub, eval_add, eval_mul, Q_eval, dQ, hP0, v]
      field_simp
      ring
    · have hR := R_eval y hy i
      have h1 := h i
      unfold dW at h1
      simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, eval_sub, eval_add, eval_mul, Q_eval, dQ,
        hP0, hdK, ddQ y hy, eval_C, v, mul_zero, zero_mul, zero_add, add_zero, eval_zero]
      have h2 : ∑ a, (k a : ℂ) / (y i - z a) = ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j) - c := by
        linear_combination h1
      rw [h2]
      field_simp
      ring
  · rintro ⟨P, hP⟩ i
    have hR := R_eval y hy i
    have h1 := congrArg (eval (y i)) hP
    have h2 := congrArg (fun p => eval (y i) (derivative p)) hP
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, eval_sub, eval_add, eval_mul, Q_eval, dQ,
        hdK, ddQ y hy, eval_C, mul_zero, zero_mul, zero_add, add_zero, eval_zero, zero_sub] at h1 h2
    have h3 : K.eval (y i) * dW z (fun a => (k a : ℂ)) c y i = 0 := by
      unfold dW
      linear_combination (c - ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j)) * (-h1) - h2
    exact (mul_eq_zero.1 h3).resolve_left (hK0 i)

end OMA.P402196

open OMA.P402196 in
theorem OMA.solution : type_of% @OMA.S_mo_402196.main := by
  intro m d z y c _ hy hyz
  refine ⟨fun k i => ?_, ode z y c hy hyz, wronsk z y c hy hyz⟩
  have h := potential z y c hy hyz k i
  have hu : Function.update y i (y i) = y := Function.update_eq_self i y
  unfold LD at h
  simp only [hu] at h
  exact h
