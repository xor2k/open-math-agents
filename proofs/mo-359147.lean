import OMAStatements.S_mo_359147
open OMA.S_mo_359147
open Filter Topology

namespace MO359147Proof

abbrev lx := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev ly := ContinuousLinearMap.snd ℝ ℝ ℝ

def u (n : ℕ) (p : ℝ × ℝ) : ℝ := p.1 + p.2 ^ (n + 3)

def b (n : ℕ) (p : ℝ × ℝ) : ℝ := p.2 ^ (n + 1)

def k (n : ℕ) : ℝ := ((n : ℝ) + 3) * ((n : ℝ) + 1)

def a (n : ℕ) (p : ℝ × ℝ) : ℝ := 1 + k n * p.1 * b n p

def negExpr (a b z : ℝ) : ℝ := (z + 1) * a^2 + (z + 2) * b^2

noncomputable def poly (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  let x := MvPolynomial.X 0
  let y := MvPolynomial.X 1
  let z := MvPolynomial.X 2
  (z - (1 + (x + y ^ (n + 3)) ^ 2)) *
    ((z + 1) * (1 + MvPolynomial.C (k n) * x * y ^ (n + 1)) ^ 2 +
      (z + 2) * (y ^ (n + 1)) ^ 2)

lemma eval_poly (n : ℕ) (p : ℝ × ℝ) (z : ℝ) :
    (poly n).eval ![p.1, p.2, z] =
      (z - (1 + (u n p)^2)) * negExpr (a n p) (b n p) z := by
  simp [poly, u, a, b, negExpr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]

lemma sums_pos (n : ℕ) (p : ℝ × ℝ) : 0 < (a n p)^2 + (b n p)^2 := by
  by_cases h : b n p = 0
  · have ha : a n p = 1 := by simp [a, h]
    norm_num [h, ha]
  · have hb := sq_pos_of_ne_zero h
    linarith [sq_nonneg (a n p)]

lemma sums_pos_two (n : ℕ) (p : ℝ × ℝ) : 0 < (a n p)^2 + 2 * (b n p)^2 := by
  linarith [sums_pos n p, sq_nonneg (b n p)]

lemma negExpr_alt (a b z : ℝ) :
    negExpr a b z = z * (a^2 + b^2) + (a^2 + 2 * b^2) := by
  unfold negExpr
  ring

lemma pos_eval (n : ℕ) (p : ℝ × ℝ) (z : ℝ) (hz : 0 < z) :
    (poly n).eval ![p.1, p.2, z] = 0 ↔ z = 1 + (u n p)^2 := by
  have hn : 0 < negExpr (a n p) (b n p) z := by
    rw [negExpr_alt]
    exact add_pos (mul_pos hz (sums_pos n p)) (sums_pos_two n p)
  rw [eval_poly, mul_eq_zero, sub_eq_zero]
  simp [hn.ne']

lemma neg_eval (n : ℕ) (p : ℝ × ℝ) (z : ℝ) (hz : z < 0) :
    (poly n).eval ![p.1, p.2, z] = 0 ↔ negExpr (a n p) (b n p) z = 0 := by
  have hp : z - (1 + (u n p)^2) ≠ 0 := by
    linarith [sq_nonneg (u n p)]
  rw [eval_poly, mul_eq_zero]
  simp [hp]

lemma neg_root (n : ℕ) (p : ℝ × ℝ) (z : ℝ) :
    negExpr (a n p) (b n p) z = 0 ↔
      z = -(((a n p)^2 + 2 * (b n p)^2) / ((a n p)^2 + (b n p)^2)) := by
  rw [negExpr_alt, ← neg_div, eq_div_iff (sums_pos n p).ne']
  constructor <;> intro h <;> linarith

lemma square_eventually {h j : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hc : Continuous h) (hd : Continuous j) (he : h p = j p)
    (hz : j p = 0 → ∀ q, j q = 0) :
    ∀ᶠ q in nhds p, (h q)^2 = (j q)^2 ↔ h q = j q := by
  by_cases hj : j p = 0
  · exact Filter.Eventually.of_forall fun q => by
      rw [hz hj q]
      simp
  · have hh : h p + j p ≠ 0 := by
      rw [he]
      intro heq
      apply hj
      linarith
    have hc' : ∀ᶠ q in nhds p, h q + j q ≠ 0 := by
      have ho : IsOpen {q : ℝ × ℝ | h q + j q ≠ 0} :=
        isOpen_ne_fun (hc.add hd) continuous_const
      exact ho.mem_nhds hh
    filter_upwards [hc'] with q hq
    constructor
    · intro heq
      have hmul : (h q - j q) * (h q + j q) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hq)
    · intro eq
      rw [eq]

lemma negative_cross {a b ap bp t : ℝ} (hb : bp ≠ 0) (ht : negExpr ap bp t = 0) :
    negExpr a b t = 0 ↔ (a * bp)^2 = (ap * b)^2 := by
  have ht1 : t + 1 ≠ 0 := by
    intro ht0
    have ht2 : t + 2 = 1 := by linarith
    have hbp : bp^2 = 0 := by simpa [negExpr, ht0, ht2] using ht
    exact (pow_ne_zero _ hb) hbp
  have key : negExpr a b t * bp^2 =
      (t + 1) * ((a * bp)^2 - (ap * b)^2) := by
    calc
      _ = (t + 1) * ((a * bp)^2 - (ap * b)^2) + negExpr ap bp t * b^2 := by
        unfold negExpr
        ring
      _ = _ := by rw [ht, zero_mul, add_zero]
  constructor
  · intro h
    rw [h, zero_mul] at key
    exact sub_eq_zero.mp ((mul_eq_zero.mp key.symm).resolve_left ht1)
  · intro h
    rw [h, sub_self, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ hb)

def coord (n : ℕ) (p q : ℝ × ℝ) : ℝ :=
  a n q * b n p - a n p * b n q

lemma coord_center (n : ℕ) (p : ℝ × ℝ) :
    coord n p = fun q => b n p + (k n * b n p * (q.1 - p.1) - 1) * b n q := by
  funext q
  unfold coord a
  ring

lemma smooth_u (n : ℕ) : ContDiff ℝ ⊤ (u n) := by unfold u; fun_prop

lemma smooth_coord (n : ℕ) (p : ℝ × ℝ) : ContDiff ℝ ⊤ (coord n p) := by
  unfold coord a b
  fun_prop

lemma deriv_pow (i : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ (i + 1))
      ((((i : ℝ) + 1) * p.2 ^ i) • ly) p := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow (i + 1)
  simpa [Nat.cast_add, mul_smul] using h

lemma deriv_u (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (u n) ((1 : ℝ) • lx + ((((n : ℝ) + 3) * p.2 ^ (n + 2)) • ly)) p := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add (deriv_pow (n + 2) p)
  have hc : ((↑(n + 2) : ℝ) + 1) = (n : ℝ) + 3 := by push_cast; ring
  rw [hc] at h
  rw [one_smul]
  exact h

lemma deriv_coord (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (coord n p) (((k n * (b n p)^2) • lx) +
      (-(((n : ℝ) + 1) * p.2 ^ n)) • ly) p := by
  rw [coord_center]
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const p.1
  have hl := (hx.const_mul (k n * b n p)).sub_const 1
  have hb : HasFDerivAt (b n) ((((n : ℝ) + 1) * p.2 ^ n) • ly) p := deriv_pow n p
  have h := (hl.mul hb).const_add (b n p)
  have he : b n p * (k n * b n p) = k n * (b n p)^2 := by ring
  simp only [sub_self, mul_zero, zero_sub, smul_smul, neg_mul, one_mul, he] at h
  rw [add_comm]
  exact h

lemma local_pos (n : ℕ) (p : ℝ × ℝ) (s : ℝ) (hs : 0 < s)
    (hp : (poly n).eval ![p.1, p.2, s] = 0) :
    ∀ᶠ q in nhds p, (poly n).eval ![q.1, q.2, s] = 0 ↔ u n q = u n p := by
  have hp' := (pos_eval n p s hs).mp hp
  have h := square_eventually (smooth_u n).continuous
    (continuous_const : Continuous fun _ : ℝ × ℝ => u n p) rfl (fun hz _ => hz)
  filter_upwards [h] with q hq
  rw [pos_eval n q s hs, hp']
  exact (add_right_inj 1).trans (eq_comm.trans hq)

lemma local_neg_axis (n : ℕ) (p : ℝ × ℝ) (t : ℝ) (ht : t < 0) (hy : p.2 = 0)
    (hp : (poly n).eval ![p.1, p.2, t] = 0) :
    ∀ᶠ q in nhds p, (poly n).eval ![q.1, q.2, t] = 0 ↔ q.2 = p.2 := by
  have hb : b n p = 0 := by simp [b, hy]
  have ha : a n p = 1 := by simp [a, hb]
  have hp' := (neg_eval n p t ht).mp hp
  have h0 : t + 1 = 0 := by simpa [negExpr, ha, hb] using hp'
  have h1 : t + 2 = 1 := by linarith
  exact Filter.Eventually.of_forall fun q => by
    rw [neg_eval n q t ht]
    simp [negExpr, h0, h1, b, hy]

lemma local_neg (n : ℕ) (p : ℝ × ℝ) (t : ℝ) (ht : t < 0) (hy : p.2 ≠ 0)
    (hp : (poly n).eval ![p.1, p.2, t] = 0) :
    ∀ᶠ q in nhds p, (poly n).eval ![q.1, q.2, t] = 0 ↔ coord n p q = coord n p p := by
  have hb : b n p ≠ 0 := pow_ne_zero _ hy
  have hp' := (neg_eval n p t ht).mp hp
  have hc : Continuous (fun q => a n q * b n p) := by unfold a b; fun_prop
  have hd : Continuous (fun q => a n p * b n q) := by unfold b; fun_prop
  have h := square_eventually hc hd rfl (fun hz q => by
    have ha := (mul_eq_zero.mp hz).resolve_right hb
    simp [ha])
  filter_upwards [h] with q hq
  rw [neg_eval n q t ht, negative_cross hb hp', hq]
  simp [coord, sub_eq_zero]

end MO359147Proof

open MO359147Proof

theorem OMA.solution : type_of% @OMA.S_mo_359147.main := by
  intro n
  refine ⟨poly n, ?_, ?_, ?_⟩
  · intro p
    have hs : 0 < 1 + (u n p)^2 := by positivity
    let t := -(((a n p)^2 + 2 * (b n p)^2) / ((a n p)^2 + (b n p)^2))
    have ht : t < 0 := neg_neg_of_pos (div_pos (sums_pos_two n p) (sums_pos n p))
    constructor
    · refine ⟨_, ⟨hs, (pos_eval n p _ hs).2 rfl⟩, ?_⟩
      intro z hz
      exact (pos_eval n p z hz.1).1 hz.2
    · refine ⟨t, ⟨ht, (neg_eval n p t ht).2 ((neg_root n p t).2 rfl)⟩, ?_⟩
      intro z hz
      exact (neg_root n p z).1 ((neg_eval n p z hz.1).1 hz.2)
  · intro p s t hs ht hps hpt
    let B : ℝ := ((n : ℝ) + 3) * p.2 ^ (n + 2)
    have hA : 0 < (1 : ℝ)^2 + B^2 := by positivity
    have hf := local_pos n p s hs hps
    by_cases hy : p.2 = 0
    · have hg := local_neg_axis n p t ht hy hpt
      refine ⟨u n, Prod.snd, 1, B, 0, 1, smooth_u n, by fun_prop,
        hf.and hg, deriv_u n p, ?_, hA, by norm_num, ?_⟩
      · simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      · simp [B, hy]
    · have hg := local_neg n p t ht hy hpt
      let C : ℝ := k n * (b n p)^2
      let D : ℝ := -(((n : ℝ) + 1) * p.2 ^ n)
      have hk : 0 < k n := by unfold k; positivity
      have hC : 0 < C := mul_pos hk (sq_pos_of_ne_zero (show b n p ≠ 0 from pow_ne_zero _ hy))
      refine ⟨u n, coord n p, 1, B, C, D, smooth_u n, smooth_coord n p, hf.and hg,
        deriv_u n p, deriv_coord n p, hA, ?_, ?_⟩
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hC.ne') (sq_nonneg D)
      · dsimp [B, C, D, k, b]
        simp only [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
        ring
  · intro y x
    rw [pos_eval n (x, y) 1 zero_lt_one]
    change 1 = 1 + (x + y ^ (n + 3))^2 ↔ x = -y ^ (n + 3)
    constructor
    · intro h
      have hz : (x + y ^ (n + 3))^2 = 0 := by linarith
      have he : x + y ^ (n + 3) = 0 := by simpa using hz
      linarith
    · intro h
      simp [h]
