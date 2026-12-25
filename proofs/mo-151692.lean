import OMAStatements.S_mo_151692

open OMA.S_mo_151692
open Real

namespace OMA.S_mo_151692

open Real Complex

lemma loop_ne (A B : Circ) (h : Disj A B) (θ : ℝ) : loop A B θ ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp only [loop, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_self, zero_re, zero_im] at h1 h2
  set w := B.pt θ - A.c with hw
  have hsum := A.b.sum_repr' w
  have hsq := A.b.sum_sq_norm_inner_right w
  rw [Fin.sum_univ_three] at hsum hsq
  rw [h2] at hsum hsq
  simp only [Real.norm_eq_abs, sq_abs, zero_smul, add_zero] at hsum hsq
  have hc : (inner ℝ (A.b 0) w) ^ 2 + (inner ℝ (A.b 1) w) ^ 2 = 1 := by
    nlinarith
  set x := inner ℝ (A.b 0) w
  set y := inner ℝ (A.b 1) w
  have hz : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show x * x + y * y = 1 by nlinarith, Real.sqrt_one]
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff _).mp hz
  have hx : Real.cos t = x := by
    have := congrArg Complex.re ht
    rwa [Complex.exp_ofReal_mul_I_re] at this
  have hy : Real.sin t = y := by
    have := congrArg Complex.im ht
    rwa [Complex.exp_ofReal_mul_I_im] at this
  apply h t θ
  show A.c + (Real.cos t • A.b 0 + Real.sin t • A.b 1) = B.pt θ
  rw [hx, hy, hsum, hw]
  abel

lemma lift_plane (H : ℝ × ℝ → ℂ) (hH : Continuous H) (h0 : ∀ p, H p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = H p := by
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, h0 p⟩, by fun_prop⟩
  have he : Complex.exp (Complex.log (H (0, 0))) = H (0, 0) := Complex.exp_log (h0 _)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f
    (0, 0) (Complex.log (H (0, 0))) (Subtype.ext he)
  refine ⟨F, F.continuous, fun p => ?_⟩
  have := congrFun hF p
  exact congrArg Subtype.val this

lemma const_of_int (g : ℝ → ℂ) (hg : Continuous g)
    (h : ∀ s, ∃ k : ℤ, g s = k * (2 * π * Complex.I)) (a b : ℝ) : g a = g b := by
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  let q : ℝ → ℝ := fun s => (g s / (2 * π * Complex.I)).re
  have hq : Continuous q := Complex.continuous_re.comp (hg.div_const _)
  have hqk : ∀ s (k : ℤ), g s = k * (2 * π * Complex.I) → q s = k := by
    intro s k hk
    simp only [q, hk, mul_div_cancel_right₀ _ h2, Complex.intCast_re]
  obtain ⟨m, hm⟩ := h a
  obtain ⟨n, hn⟩ := h b
  suffices m = n by rw [hm, hn, this]
  by_contra hne
  have key : ∀ t : ℝ, t ∈ Set.uIcc (q a) (q b) → ∃ k : ℤ, t = k := by
    intro t ht
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hq.continuousOn ht
    obtain ⟨k, hk⟩ := h s
    exact ⟨k, by rw [← hs]; exact hqk s k hk⟩
  rw [hqk a m hm, hqk b n hn] at key
  have hhalf : ((min m n : ℤ) : ℝ) + 1 / 2 ∈ Set.uIcc (m : ℝ) (n : ℝ) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      rw [min_eq_left hlt.le, Set.uIcc_of_le (by linarith)]
      constructor <;> linarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      rw [min_eq_right hlt.le, Set.uIcc_of_ge (by linarith)]
      constructor <;> linarith
  obtain ⟨k, hk⟩ := key _ hhalf
  have : (2 * k : ℤ) = 2 * min m n + 1 := by
    have : (2 : ℝ) * k = 2 * ((min m n : ℤ) : ℝ) + 1 := by rw [← hk]; ring
    exact_mod_cast this
  omega

/-- Winding number is constant along a homotopy of periodic nonvanishing loops. -/
lemma homotopy (H : ℝ × ℝ → ℂ) (hH : Continuous H) (h0 : ∀ p, H p ≠ 0)
    (hper : ∀ s, H (s, 2 * π) = H (s, 0)) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ (∀ p, Complex.exp (L p) = H p) ∧
      ∀ s t, L (s, 2 * π) - L (s, 0) = L (t, 2 * π) - L (t, 0) := by
  obtain ⟨L, hL, he⟩ := lift_plane H hH h0
  refine ⟨L, hL, he, fun s t => ?_⟩
  refine const_of_int (fun s => L (s, 2 * π) - L (s, 0)) (by fun_prop) (fun s => ?_) s t
  have : Complex.exp (L (s, 2 * π) - L (s, 0)) = 1 := by
    rw [Complex.exp_sub, he, he, hper, div_self (h0 _)]
  exact Complex.exp_eq_one_iff.mp this

/-- Two lifts of one loop have the same increment. -/
lemma lift_unique (f : ℝ → ℂ) (L M : ℝ → ℂ) (hL : Continuous L) (hM : Continuous M)
    (h1 : ∀ θ, Complex.exp (L θ) = f θ) (h2 : ∀ θ, Complex.exp (M θ) = f θ) (a b : ℝ) :
    L a - M a = L b - M b := by
  refine const_of_int (fun s => L s - M s) (hL.sub hM) (fun s => ?_) a b
  have : Complex.exp (L s - M s) = 1 := by
    rw [Complex.exp_sub, h1, h2, div_self (by rw [← h2 s]; exact Complex.exp_ne_zero _)]
  exact Complex.exp_eq_one_iff.mp this

lemma winds_unique (A B : Circ) (k l : ℤ) (hk : Winds A B k) (hl : Winds A B l) : k = l := by
  obtain ⟨L, hL, h1, h2⟩ := hk
  obtain ⟨M, hM, h3, h4⟩ := hl
  have := lift_unique _ L M hL hM h1 h3 (2 * π) 0
  have h5 : (k : ℂ) * (2 * π * Complex.I) = l * (2 * π * Complex.I) := by
    rw [← h2, ← h4]; linear_combination this
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h5

lemma periodic_pt (A : Circ) : A.pt (2 * π) = A.pt 0 := by
  simp [Circ.pt]

lemma winds_exists (A B : Circ) (h : Disj A B) : ∃ k : ℤ, Winds A B k := by
  have hc : Continuous (fun p : ℝ × ℝ => loop A B p.2) := by unfold loop Circ.pt; fun_prop
  obtain ⟨L, hL, he⟩ := lift_plane _ hc (fun p => loop_ne A B h p.2)
  have hp : loop A B (2 * π) = loop A B 0 := by simp only [loop, periodic_pt]
  have : Complex.exp (L (0, 2 * π) - L (0, 0)) = 1 := by
    rw [Complex.exp_sub, he, he]
    simp only [hp]
    exact div_self (loop_ne A B h 0)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp this
  exact ⟨k, fun θ => L (0, θ), by fun_prop, fun θ => he (0, θ), hk⟩

lemma invariance (P Q : ℝ → Circ) (hP : Moves P) (hQ : Moves Q)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, Disj (P s) (Q s)) (k : ℤ) :
    Winds (P 0) (Q 0) k ↔ Winds (P 1) (Q 1) k := by
  set cl : ℝ → ℝ := fun s => max 0 (min s 1) with hcl
  have hmem : ∀ s, cl s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclc : Continuous cl := by rw [hcl]; fun_prop
  have c0 : cl 0 = 0 := by simp [hcl]
  have c1 : cl 1 = 1 := by simp [hcl]
  set H : ℝ × ℝ → ℂ := fun p => loop (P (cl p.1)) (Q (cl p.1)) p.2 with hH
  have hHc : Continuous H := by
    obtain ⟨h1, h2⟩ := hP
    obtain ⟨h3, h4⟩ := hQ
    have a1 : Continuous (fun p : ℝ × ℝ => (P (cl p.1)).c) := h1.comp (hclc.comp continuous_fst)
    have a2 : ∀ i, Continuous (fun p : ℝ × ℝ => (P (cl p.1)).b i) :=
      fun i => (h2 i).comp (hclc.comp continuous_fst)
    have a3 : Continuous (fun p : ℝ × ℝ => (Q (cl p.1)).c) := h3.comp (hclc.comp continuous_fst)
    have a4 : ∀ i, Continuous (fun p : ℝ × ℝ => (Q (cl p.1)).b i) :=
      fun i => (h4 i).comp (hclc.comp continuous_fst)
    have a20 := a2 2
    have a40 := a4 0
    have a41 := a4 1
    simp only [hH, loop, Circ.pt]
    fun_prop
  obtain ⟨L, hL, he, hconst⟩ := homotopy H hHc
    (fun p => loop_ne _ _ (hd _ (hmem _)) p.2)
    (fun s => by simp only [hH, loop, periodic_pt])
  have key : ∀ s, Winds (P (cl s)) (Q (cl s)) k ↔
      L (s, 2 * π) - L (s, 0) = (k : ℂ) * (2 * π * Complex.I) := by
    intro s
    have hLs : Continuous (fun θ => L (s, θ)) := by fun_prop
    constructor
    · rintro ⟨M, hM, h1, h2⟩
      have := lift_unique _ (fun θ => L (s, θ)) M hLs hM (fun θ => he (s, θ)) h1 (2 * π) 0
      rw [← h2]; linear_combination this
    · intro h
      exact ⟨fun θ => L (s, θ), hLs, fun θ => he (s, θ), h⟩
  have k0 := key 0
  have k1 := key 1
  rw [c0] at k0
  rw [c1] at k1
  rw [k0, k1, hconst 0 1]

noncomputable def std : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ

noncomputable def A0 : Circ := ⟨0, std⟩
noncomputable def B1 : Circ := ⟨std 0, std.reindex (Equiv.swap 1 2)⟩
noncomputable def B0 : Circ := ⟨(10 : ℝ) • std 0, std⟩

lemma std_app (i j : Fin 3) : std i j = if j = i then 1 else 0 := by
  simp [std, EuclideanSpace.basisFun_apply, PiLp.single_apply]

lemma loopB1 (θ : ℝ) : loop A0 B1 θ =
    ((1 + 2 * Real.cos θ : ℝ) : ℂ) + (Real.sin θ : ℝ) * Complex.I := by
  have h1 : (std.reindex (Equiv.swap 1 2)) 0 = std 0 := by
    rw [OrthonormalBasis.reindex_apply]; rfl
  have h2 : (std.reindex (Equiv.swap 1 2)) 1 = std 2 := by
    rw [OrthonormalBasis.reindex_apply]; rfl
  unfold loop Circ.pt A0 B1
  simp only [h1, h2, sub_zero]
  congr 2
  · congr 1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [std_app]
    linear_combination Real.sin_sq_add_cos_sq θ
  · rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    simp [std.inner_eq_ite]

lemma loopB0 (θ : ℝ) : loop A0 B0 θ =
    (((10 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 - 1 : ℝ) : ℂ) := by
  unfold loop Circ.pt A0 B0
  simp only [sub_zero]
  have h : inner ℝ (std 2) ((10 : ℝ) • std 0 + (Real.cos θ • std 0 + Real.sin θ • std 1)) = (0 : ℝ) := by
    simp only [inner_add_right, inner_smul_right]
    simp [std.inner_eq_ite]
  rw [h]
  simp only [ofReal_zero, zero_mul, add_zero]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [std_app]

lemma pos0 (θ : ℝ) : 0 < (10 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 - 1 := by
  have := Real.neg_one_le_cos θ
  nlinarith [sq_nonneg (Real.sin θ)]

lemma disj_of_loop (A B : Circ) (hA : ∀ θ, loop A B θ ≠ 0) : Disj A B := by
  intro t θ h
  apply hA θ
  have hw : B.pt θ - A.c = Real.cos t • A.b 0 + Real.sin t • A.b 1 := by
    rw [← h]; unfold Circ.pt; abel
  have h2 : inner ℝ (A.b 2) (B.pt θ - A.c) = (0 : ℝ) := by
    rw [hw]
    simp only [inner_add_right, inner_smul_right]
    simp [A.b.inner_eq_ite]
  have h1 : ‖B.pt θ - A.c‖ ^ 2 = 1 := by
    rw [← A.b.sum_sq_norm_inner_right, Fin.sum_univ_three, h2, hw]
    simp only [inner_add_right, inner_smul_right]
    simp [A.b.inner_eq_ite]
  unfold loop
  rw [h1, h2]
  simp

lemma ne1 (t θ : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((Real.cos θ * (1 + t) + t : ℝ) : ℂ) + (Real.sin θ : ℝ) * Complex.I ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_self, zero_re, zero_im] at hr hi
  have hc : Real.cos θ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hi] at this; linarith
  rcases sq_eq_one_iff.mp hc with hc | hc <;> rw [hc] at hr <;> linarith

lemma w1 : Winds A0 B1 1 := by
  set cl : ℝ → ℝ := fun s => max 0 (min s 1) with hcl
  have h0 : ∀ s, 0 ≤ cl s := fun s => le_max_left _ _
  have h1 : ∀ s, cl s ≤ 1 := fun s => max_le zero_le_one (min_le_right _ _)
  have hclc : Continuous cl := by rw [hcl]; fun_prop
  set H : ℝ × ℝ → ℂ := fun p =>
    ((Real.cos p.2 * (1 + cl p.1) + cl p.1 : ℝ) : ℂ) + (Real.sin p.2 : ℝ) * Complex.I with hH
  have hHc : Continuous H := by rw [hH]; fun_prop
  obtain ⟨L, hL, he, hconst⟩ := homotopy H hHc (fun p => ne1 _ _ (h0 _) (h1 _))
    (fun s => by simp [hH])
  have c0 : cl 0 = 0 := by simp [hcl]
  have c1 : cl 1 = 1 := by simp [hcl]
  have e0 : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = H (0, θ) := by
    intro θ
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp [hH, c0]
  have h00 := lift_unique _ (fun θ => L (0, θ)) (fun θ : ℝ => (θ : ℂ) * Complex.I)
    (by fun_prop) (by fun_prop) (fun θ => he (0, θ)) e0 (2 * π) 0
  have hinc : L (0, 2 * π) - L (0, 0) = 2 * π * Complex.I := by
    push_cast at h00
    linear_combination h00
  refine ⟨fun θ => L (1, θ), by fun_prop, fun θ => ?_, ?_⟩
  · rw [he, loopB1]
    simp only [hH, c1]
    congr 2
    ring
  · rw [hconst 1 0, hinc]
    simp

lemma w0 : Winds A0 B0 0 := by
  refine ⟨fun θ => (Real.log ((10 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 - 1) : ℂ), ?_, fun θ => ?_, ?_⟩
  · apply Complex.continuous_ofReal.comp
    exact Continuous.log (by fun_prop) (fun θ => (pos0 θ).ne')
  · rw [← ofReal_exp, Real.exp_log (pos0 θ), loopB0]
  · simp

end OMA.S_mo_151692

theorem OMA.solution : type_of% @OMA.S_mo_151692.main := by
  have inv := invariance
  refine ⟨fun A B h => ?_, fun n C hC hd i j hij k => ?_, A0, B1, B0, ?_, ?_, w1, w0, ?_⟩
  · obtain ⟨k, hk⟩ := winds_exists A B h
    exact ⟨k, hk, fun l hl => winds_unique A B l k hl hk⟩
  · exact inv _ _ (hC i) (hC j) (fun s hs => hd s hs i j hij) k
  · apply disj_of_loop
    intro θ
    rw [loopB1]
    have := ne1 1 θ zero_le_one le_rfl
    convert this using 3
    ring
  · apply disj_of_loop
    intro θ
    rw [loopB0]
    exact_mod_cast (pos0 θ).ne'
  · rintro ⟨P, Q, hP, hQ, hd, p0, q0, p1, q1⟩
    have h := (inv P Q hP hQ hd 1).mp (by rw [p0, q0]; exact w1)
    rw [p1, q1] at h
    exact absurd (winds_unique _ _ _ _ h w0) one_ne_zero
