import OMAStatements.S_mo_71184

/-!
Explicit extensions: conjugation by the quaternion u + (1 - |u|^2) j extends the squared twist
(x, y) -> (x, y + 2 x); coordinate swap and complex conjugation are linear.  A Euclidean descent on
the first column shows that these generate all matrices preserving q.
-/

open OMA.S_mo_71184

namespace P71184

lemma ext_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : Extends A) (hB : Extends B) :
    Extends (A * B) := by
  obtain ⟨F, G, hF, hG, h1, h2, h3, h4⟩ := hA
  obtain ⟨F', G', hF', hG', h1', h2', h3', h4'⟩ := hB
  refine ⟨F ∘ F', G' ∘ G, hF.comp hF', hG'.comp hG, h1.comp h1', h2.comp h2', ?_, ?_⟩
  · intro p; simp [h3, h3']
  · intro x y
    simp only [Function.comp, h4', h4, Matrix.mul_apply, Fin.sum_univ_two]
    congr 1 <;> push_cast <;> ring

lemma ext_one : Extends 1 :=
  ⟨id, id, contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun _ => rfl, by
    intro x y; simp⟩

lemma ext_swap : Extends !![0, 1; 1, 0] := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => ((p.2.1, p.1, p.2.2) : R5)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  refine ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), hs, hs,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro p; simp only [rho]; ring
  · intro x y; simp [torus]

lemma ext_neg : Extends !![-1, 0; 0, 1] := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : R5 => (((starRingEnd ℂ) p.1, p.2.1, p.2.2) : R5)) :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))
  refine ⟨fun p => ((starRingEnd ℂ) p.1, p.2.1, p.2.2),
    fun p => ((starRingEnd ℂ) p.1, p.2.1, p.2.2), hs, hs, ?_, ?_, ?_, ?_⟩
  · intro p; simp
  · intro p; simp
  · intro p; simp [rho, Complex.normSq_conj]
  · intro x y
    simp only [torus, ← Complex.exp_conj]
    simp

/-- Rotation of 3-space by the quaternion a + b i + f j, fibred over the coordinate u. -/
noncomputable def rot (s : ℝ) (p : R5) : R5 :=
  let a := p.1.re
  let b := s * p.1.im
  let f := s * (1 - (p.1.re ^ 2 + p.1.im ^ 2))
  let n := p.1.re ^ 2 + p.1.im ^ 2 + (1 - (p.1.re ^ 2 + p.1.im ^ 2)) ^ 2
  let w := p.2.1
  let t := p.2.2
  (p.1,
   ⟨((a ^ 2 - b ^ 2 + f ^ 2) * w.re - 2 * a * b * w.im + 2 * f * b * t) / n,
    (2 * a * b * w.re + (a ^ 2 - b ^ 2 - f ^ 2) * w.im - 2 * f * a * t) / n⟩,
   (t * (a ^ 2 + b ^ 2 - f ^ 2) + 2 * f * (a * w.im + b * w.re)) / n)

lemma n_pos (a b : ℝ) : 0 < a ^ 2 + b ^ 2 + (1 - (a ^ 2 + b ^ 2)) ^ 2 := by
  nlinarith [sq_nonneg (a ^ 2 + b ^ 2 - 1 / 2), sq_nonneg a, sq_nonneg b]

lemma rot_smooth (s : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rot s) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.2.1.re) :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h4 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.2.1.im) :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h5 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hn : ∀ p : R5, p.1.re ^ 2 + p.1.im ^ 2 + (1 - (p.1.re ^ 2 + p.1.im ^ 2)) ^ 2 ≠ 0 :=
    fun p => (n_pos _ _).ne'
  unfold rot
  simp only [Complex.mk_eq_add_mul_I]
  refine contDiff_fst.prodMk (ContDiff.prodMk (ContDiff.add ?_ (ContDiff.mul ?_ contDiff_const)) ?_)
  · refine Complex.ofRealCLM.contDiff.comp (ContDiff.div ?_ ?_ hn) <;> fun_prop
  · refine Complex.ofRealCLM.contDiff.comp (ContDiff.div ?_ ?_ hn) <;> fun_prop
  · refine ContDiff.div ?_ ?_ hn <;> fun_prop

lemma rot_inv (s : ℝ) (hs : s ^ 2 = 1) (p : R5) : rot (-s) (rot s p) = p := by
  obtain ⟨u, w, t⟩ := p
  have hn := (n_pos u.re u.im).ne'
  have hs' : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hs' with rfl | rfl
  all_goals
    refine Prod.ext rfl (Prod.ext (Complex.ext ?_ ?_) ?_)
    all_goals
      simp only [rot, neg_mul, one_mul, neg_neg]
      field_simp
      ring

lemma rot_rho (s : ℝ) (hs : s ^ 2 = 1) (p : R5) : rho (rot s p) = rho p := by
  obtain ⟨u, w, t⟩ := p
  have hn := (n_pos u.re u.im).ne'
  have hs' : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hs' with rfl | rfl
  all_goals
    simp [rho, rot, Complex.normSq_apply]
    field_simp
    ring

lemma ext_U : Extends !![1, 0; 2, 1] := by
  refine ⟨rot 1, rot (-1), rot_smooth 1, rot_smooth (-1), ?_, ?_, rot_rho 1 (by norm_num), ?_⟩
  · intro p; exact rot_inv 1 (by norm_num) p
  · intro p
    have := rot_inv (-1) (by norm_num) p
    rwa [neg_neg] at this
  · intro x y
    have hx : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
      rw [add_comm]; exact Real.sin_sq_add_cos_sq x
    have hc : Real.cos (2 * x + y) =
        (Real.cos x ^ 2 - Real.sin x ^ 2) * Real.cos y - 2 * Real.cos x * Real.sin x * Real.sin y := by
      rw [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (Real.cos y) * hx
    have hd : Real.sin (2 * x + y) =
        2 * Real.cos x * Real.sin x * Real.cos y + (Real.cos x ^ 2 - Real.sin x ^ 2) * Real.sin y := by
      rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (Real.sin y) * hx
    refine Prod.ext ?_ (Prod.ext (Complex.ext ?_ ?_) ?_)
    · simp [torus, rot]
    · have : (torus ((((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) * x +
          (((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ) * y)
          ((((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
          (((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) * y)).2.1.re
          = Real.cos (2 * x + y) := by
        simp only [torus, Complex.exp_ofReal_mul_I_re]
        norm_num
      rw [this, hc]
      simp [torus, rot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hx]
    · have : (torus ((((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) * x +
          (((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ) * y)
          ((((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
          (((!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) * y)).2.1.im
          = Real.sin (2 * x + y) := by
        simp only [torus, Complex.exp_ofReal_mul_I_im]
        norm_num
      rw [this, hd]
      simp [torus, rot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hx]
    · simp [torus, rot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hx]

lemma ext_of {A M N : Matrix (Fin 2) (Fin 2) ℤ} (hM : Extends M) (hN : Extends N)
    (h : M * N = A) : Extends A := h ▸ ext_mul hM hN

lemma ext_U' : Extends !![1, 0; -2, 1] :=
  ext_of ext_neg (ext_mul ext_U ext_neg) (by ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma ext_V : Extends !![1, 2; 0, 1] :=
  ext_of ext_swap (ext_mul ext_U ext_swap) (by ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma ext_V' : Extends !![1, -2; 0, 1] :=
  ext_of ext_swap (ext_mul ext_U' ext_swap) (by ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma ext_neg2 : Extends !![1, 0; 0, -1] :=
  ext_of ext_swap (ext_mul ext_neg ext_swap) (by ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma ext_pow (k : ℕ) : Extends !![1, 2 * (k : ℤ); 0, 1] := by
  induction k with
  | zero => exact ext_of ext_one ext_one (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  | succ k ih =>
    exact ext_of ih ext_V (by ext i j; fin_cases i <;> fin_cases j <;> simp; ring)

lemma ext_pow' (k : ℕ) : Extends !![1, -(2 * (k : ℤ)); 0, 1] := by
  induction k with
  | zero => exact ext_of ext_one ext_one (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  | succ k ih =>
    exact ext_of ih ext_V' (by ext i j; fin_cases i <;> fin_cases j <;> simp; ring)

lemma ext_upper (k : ℤ) : Extends !![1, 2 * k; 0, 1] := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ext_pow n
  · have := ext_pow' n
    rwa [show 2 * (-(n : ℤ)) = -(2 * (n : ℤ)) by ring]

lemma ext_diag (a d : ℤ) (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1) :
    Extends !![a, 0; 0, d] := by
  rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
  · exact ext_of ext_one ext_one (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  · exact ext_neg2
  · exact ext_neg
  · exact ext_of ext_neg ext_neg2 (by ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma ext_tri (a b d : ℤ) (h : a * d = 1 ∨ a * d = -1) (hb : 2 ∣ b) : Extends !![a, b; 0, d] := by
  have ha : a = 1 ∨ a = -1 := by
    apply Int.isUnit_iff.mp
    rcases h with h | h
    · exact IsUnit.of_mul_eq_one d h
    · exact IsUnit.of_mul_eq_one (-d) (by linarith)
  have hd : d = 1 ∨ d = -1 := by
    rcases ha with rfl | rfl <;> omega
  obtain ⟨k, rfl⟩ := hb
  refine ext_of (ext_diag a d ha hd) (ext_upper (a * k)) ?_
  have : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp
  linear_combination (2 * k) * this

lemma descent (n : ℕ) : ∀ a b c d : ℤ, a.natAbs + c.natAbs ≤ n →
    (a * d - b * c = 1 ∨ a * d - b * c = -1) →
    ((a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 1) ∨
      (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0)) → Extends !![a, b; c, d] := by
  induction n with
  | zero =>
    intro a b c d hn hdet _
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    subst ha hc; simp at hdet
  | succ n ih =>
    intro a b c d hn hdet hpar
    by_cases hc : c = 0
    · subst hc
      exact ext_tri a b d (by simpa using hdet) (by omega)
    by_cases ha : a = 0
    · subst ha
      refine ext_of ext_swap (ext_tri c d b ?_ (by omega)) ?_
      · rcases hdet with h | h
        · right; linarith
        · left; linarith
      · ext i j; fin_cases i <;> fin_cases j <;> simp
    have key1 : (a * (d - 2 * b) - b * (c - 2 * a) = a * d - b * c) := by ring
    have key2 : (a * (d + 2 * b) - b * (c + 2 * a) = a * d - b * c) := by ring
    have key3 : ((a - 2 * c) * d - (b - 2 * d) * c = a * d - b * c) := by ring
    have key4 : ((a + 2 * c) * d - (b + 2 * d) * c = a * d - b * c) := by ring
    rcases lt_trichotomy a.natAbs c.natAbs with hlt | heq | hgt
    · by_cases hsg : (c - 2 * a).natAbs < c.natAbs
      · refine ext_of ext_U (ih a b (c - 2 * a) (d - 2 * b) (by omega) (by rw [key1]; exact hdet)
          (by omega)) ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · refine ext_of ext_U' (ih a b (c + 2 * a) (d + 2 * b) (by omega) (by rw [key2]; exact hdet)
          (by omega)) ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp
    · omega
    · by_cases hsg : (a - 2 * c).natAbs < a.natAbs
      · refine ext_of ext_V (ih (a - 2 * c) (b - 2 * d) c d (by omega) (by rw [key3]; exact hdet)
          (by omega)) ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · refine ext_of ext_V' (ih (a + 2 * c) (b + 2 * d) c d (by omega) (by rw [key4]; exact hdet)
          (by omega)) ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp

lemma main2 (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1 ∨ A.det = -1)
    (hq : PreservesQ A) : Extends A := by
  have h10 := hq 1 0
  have h01 := hq 0 1
  have h11 := hq 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add, Int.ModEq] at h10 h01 h11
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.eta_fin_two A]
  refine descent _ _ _ _ _ le_rfl hdet ?_
  rw [Int.mul_emod] at h10 h01 h11
  rw [Int.add_emod, Int.add_emod (A 1 0)] at h11
  rcases Int.emod_two_eq_zero_or_one (A 0 0) with h1 | h1 <;>
  rcases Int.emod_two_eq_zero_or_one (A 0 1) with h2 | h2 <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 0) with h3 | h3 <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 1) with h4 | h4 <;>
  simp [h1, h2, h3, h4] at h10 h01 h11 ⊢

lemma conj_eq : T4 * T3 * T4⁻¹ = !![2, 1; -1, 0] := by
  have h : T4⁻¹ = !![1, 0; 1, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [T4]
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [T4, T3]

lemma conj_q : PreservesQ (T4 * T3 * T4⁻¹) := by
  rw [conj_eq]
  intro x y
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine (Int.modEq_iff_dvd.mpr ⟨x * x + x * y, by ring⟩)

end P71184

open P71184 in
theorem OMA.solution : type_of% @OMA.S_mo_71184.main := by
  refine ⟨?_, ?_, main2, conj_q, ?_, ?_⟩
  · intro x y
    simp only [rho, torus, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · refine main2 _ (Or.inl ?_) conj_q
    rw [conj_eq, Matrix.det_fin_two]; simp
  · intro h
    have := h 0 1
    revert this; simp [T3, Int.ModEq]
  · intro h
    have := h 1 0
    revert this; simp [T4, Int.ModEq]
