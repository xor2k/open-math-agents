import OMAStatements.S_mo_223396

namespace OMA.S_mo_223396

private def clockFn (t : ℝ) : ℝ :=
  3 * t ^ 2 - 2 * t ^ 3

private lemma hasDerivAt_clockFn (t : ℝ) :
    HasDerivAt clockFn (6 * t - 6 * t ^ 2) t := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun x : ℝ => 3 * (x * x)) (3 * (1 * t + t * 1)) t :=
    (hid.mul hid).const_mul (3 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ => 2 * (x * x * x)) (2 * ((1 * t + t * 1) * t + t * t * 1)) t :=
    ((hid.mul hid).mul hid).const_mul (2 : ℝ)
  have hsub : HasDerivAt (fun x : ℝ => 3 * (x * x) - 2 * (x * x * x))
      (3 * (1 * t + t * 1) - 2 * ((1 * t + t * 1) * t + t * t * 1)) t :=
    h2.sub h3
  have hfun : (fun x : ℝ => 3 * (x * x) - 2 * (x * x * x)) = clockFn := by
    funext x
    simp only [clockFn]
    ring
  have hval : 3 * (1 * t + t * 1) - 2 * ((1 * t + t * 1) * t + t * t * 1) =
      6 * t - 6 * t ^ 2 := by
    ring
  rw [hfun, hval] at hsub
  exact hsub

private lemma isSmoothClock_clockFn : IsSmoothClock clockFn := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul (contDiff_id.pow 3))
  · norm_num [clockFn]
  · norm_num [clockFn]
  · rw [(hasDerivAt_clockFn 0).deriv]
    norm_num
  · rw [(hasDerivAt_clockFn 1).deriv]
    norm_num

private lemma reflect_add (a : ℂ) (u v : ℂ × ℂ) :
    reflect a (u + v) = reflect a u + reflect a v := by
  apply Prod.ext <;> simp [reflect] <;> ring

private lemma reflect_sub (a : ℂ) (u v : ℂ × ℂ) :
    reflect a (u - v) = reflect a u - reflect a v := by
  apply Prod.ext <;> simp [reflect] <;> ring

private lemma reflect_smul (a c : ℂ) (v : ℂ × ℂ) :
    reflect a (c • v) = c • reflect a v := by
  apply Prod.ext <;> simp [reflect] <;> ring

private lemma reflect_reflect {a : ℂ} (ha : a ^ 3 = 1) (v : ℂ × ℂ) :
    reflect a (reflect a v) = v := by
  apply Prod.ext
  · simp only [reflect]
    linear_combination v.1 * ha
  · simp only [reflect]
    linear_combination v.2 * ha

private lemma reflect_gen {a : ℂ} (ha : a ^ 3 = 1) (v : ℂ × ℂ) :
    reflect a (gen a v) = -gen a v := by
  rw [gen, reflect_smul, reflect_sub, reflect_reflect ha]
  apply Prod.ext <;> simp <;> ring

private lemma gen_add (a : ℂ) (u v : ℂ × ℂ) :
    gen a (u + v) = gen a u + gen a v := by
  apply Prod.ext <;> simp [gen, reflect] <;> ring

private lemma gen_smul (a c : ℂ) (v : ℂ × ℂ) :
    gen a (c • v) = c • gen a v := by
  apply Prod.ext <;> simp [gen, reflect] <;> ring

private lemma gen_gen {a : ℂ} (ha : a ^ 3 = 1) (v : ℂ × ℂ) :
    gen a (gen a v) = gen a v := by
  rw [gen, reflect_gen ha]
  apply Prod.ext <;> simp [gen] <;> ring

private lemma gen_add_reflect {a : ℂ} (ha : a ^ 3 = 1) (v : ℂ × ℂ) :
    gen a (v + reflect a v) = 0 := by
  rw [gen, reflect_add, reflect_reflect ha]
  apply Prod.ext <;> simp <;> ring

private lemma split_reflect (a : ℂ) (v : ℂ × ℂ) :
    v = (1 / 2 : ℂ) • (v + reflect a v) + gen a v := by
  apply Prod.ext <;> simp [gen, reflect] <;> ring

private lemma hasDerivAt_fst {v : ℝ → ℂ × ℂ} {v' : ℂ × ℂ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => (v s).1) v'.1 t :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hv

private lemma hasDerivAt_snd {v : ℝ → ℂ × ℂ} {v' : ℂ × ℂ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => (v s).2) v'.2 t :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hv

private lemma hasDerivAt_csmul {f : ℝ → ℂ} {g : ℝ → ℂ × ℂ} {f' : ℂ} {g' : ℂ × ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s • g s) (f' • g t + f t • g') t := by
  have h1 : HasDerivAt (fun s => f s * (g s).1) (f' * (g t).1 + f t * g'.1) t :=
    hf.mul (hasDerivAt_fst hg)
  have h2 : HasDerivAt (fun s => f s * (g s).2) (f' * (g t).2 + f t * g'.2) t :=
    hf.mul (hasDerivAt_snd hg)
  exact h1.prodMk h2

private lemma hasDerivAt_const_csmul {g : ℝ → ℂ × ℂ} {g' : ℂ × ℂ} {t : ℝ} (c : ℂ)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => c • g s) (c • g') t := by
  simpa using hasDerivAt_csmul (hasDerivAt_const t c) hg

private lemma hasDerivAt_reflect {v : ℝ → ℂ × ℂ} {v' : ℂ × ℂ} {t : ℝ} (a : ℂ)
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => reflect a (v s)) (reflect a v') t :=
  ((hasDerivAt_snd hv).const_mul (a ^ 2)).prodMk ((hasDerivAt_fst hv).const_mul a)

private lemma hasDerivAt_gen {v : ℝ → ℂ × ℂ} {v' : ℂ × ℂ} {t : ℝ} (a : ℂ)
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => gen a (v s)) (gen a v') t :=
  hasDerivAt_const_csmul (1 / 2 : ℂ) (hv.sub (hasDerivAt_reflect a hv))

private lemma hasDerivAt_exp_clock {φ : ℝ → ℝ} (hφ : IsSmoothClock φ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (φ s : ℂ)))
      (Complex.exp (c * (φ t : ℂ)) * (c * ((deriv φ t : ℝ) : ℂ))) t := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hφt : HasDerivAt φ (deriv φ t) t := (hdiff t).hasDerivAt
  have hφc : HasDerivAt (fun s : ℝ => (φ s : ℂ)) ((deriv φ t : ℝ) : ℂ) t :=
    hφt.ofReal_comp
  exact (hφc.const_mul c).cexp

private lemma underpass_formula {φ : ℝ → ℝ} {a : ℂ} {v : ℝ → ℂ × ℂ}
    (hφ : IsSmoothClock φ) (ha : a ^ 3 = 1) (hv : IsUnderpassSolution φ a v) (t : ℝ) :
    v t = (1 / 2 : ℂ) • (v 0 + reflect a (v 0)) +
      Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • gen a (v 0) := by
  let vPlus : ℝ → ℂ × ℂ := fun s => (1 / 2 : ℂ) • (v s + reflect a (v s))
  have hvPlus_deriv : ∀ s : ℝ, HasDerivAt vPlus 0 s := by
    intro s
    have h0 : (1 / 2 : ℂ) •
        ((Complex.I * ↑Real.pi * ↑(deriv φ s)) • gen a (v s) +
          reflect a ((Complex.I * ↑Real.pi * ↑(deriv φ s)) • gen a (v s))) = 0 := by
      rw [reflect_smul, reflect_gen ha, smul_neg, add_neg_cancel, smul_zero]
    rw [← h0]
    exact hasDerivAt_const_csmul (1 / 2 : ℂ) ((hv s).add (hasDerivAt_reflect a (hv s)))
  have hvPlus_const : vPlus t = vPlus 0 :=
    is_const_of_deriv_eq_zero (fun s => (hvPlus_deriv s).differentiableAt)
      (fun s => (hvPlus_deriv s).deriv) t 0
  let wMinus : ℝ → ℂ × ℂ :=
    fun s => Complex.exp (-(Complex.I * Real.pi) * (φ s : ℂ)) • gen a (v s)
  have hwMinus_deriv : ∀ s : ℝ, HasDerivAt wMinus 0 s := by
    intro s
    have h0 : (Complex.exp (-(Complex.I * ↑Real.pi) * ↑(φ s)) *
          (-(Complex.I * ↑Real.pi) * ↑(deriv φ s))) • gen a (v s) +
        Complex.exp (-(Complex.I * ↑Real.pi) * ↑(φ s)) •
          gen a ((Complex.I * ↑Real.pi * ↑(deriv φ s)) • gen a (v s)) = 0 := by
      rw [gen_smul, gen_gen ha, smul_smul, ← add_smul]
      have hzero : Complex.exp (-(Complex.I * ↑Real.pi) * ↑(φ s)) *
            (-(Complex.I * ↑Real.pi) * ↑(deriv φ s)) +
          Complex.exp (-(Complex.I * ↑Real.pi) * ↑(φ s)) *
            (Complex.I * ↑Real.pi * ↑(deriv φ s)) = 0 := by ring
      rw [hzero, zero_smul]
    rw [← h0]
    exact hasDerivAt_csmul (hasDerivAt_exp_clock hφ (-(Complex.I * Real.pi)) s)
      (hasDerivAt_gen a (hv s))
  have hwMinus_const : wMinus t = wMinus 0 :=
    is_const_of_deriv_eq_zero (fun s => (hwMinus_deriv s).differentiableAt)
      (fun s => (hwMinus_deriv s).deriv) t 0
  have hgen_t : gen a (v t) = Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • gen a (v 0) := by
    have h0 : wMinus 0 = gen a (v 0) := by
      simp [wMinus, hφ.2.1]
    have hmul := congrArg (fun x => Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • x)
      (hwMinus_const.trans h0)
    dsimp [wMinus] at hmul
    rw [smul_smul, ← Complex.exp_add] at hmul
    have hexp : Complex.I * ↑Real.pi * ↑(φ t) + -(Complex.I * ↑Real.pi) * ↑(φ t) = 0 := by ring
    rw [hexp, Complex.exp_zero, one_smul] at hmul
    exact hmul
  rw [split_reflect a (v t), ← hgen_t]
  exact congrArg (· + gen a (v t)) hvPlus_const

private lemma underpass_exists_unique {φ : ℝ → ℝ} {a : ℂ}
    (hφ : IsSmoothClock φ) (ha : a ^ 3 = 1) (v₀ : ℂ × ℂ) :
    ∃ v : ℝ → ℂ × ℂ,
      IsUnderpassSolution φ a v ∧ v 0 = v₀ ∧ v 1 = reflect a v₀ ∧
      deriv v 0 = 0 ∧ deriv v 1 = 0 ∧
      ∀ w : ℝ → ℂ × ℂ, IsUnderpassSolution φ a w → w 0 = v₀ → w = v := by
  let v : ℝ → ℂ × ℂ := fun t =>
    (1 / 2 : ℂ) • (v₀ + reflect a v₀) +
      Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • gen a v₀
  have hv_sol : IsUnderpassSolution φ a v := by
    intro t
    have h1 : HasDerivAt v
        (0 + ((Complex.exp (Complex.I * ↑Real.pi * ↑(φ t)) *
          (Complex.I * ↑Real.pi * ↑(deriv φ t))) • gen a v₀ +
          Complex.exp (Complex.I * ↑Real.pi * ↑(φ t)) • (0 : ℂ × ℂ))) t :=
      (hasDerivAt_const t ((1 / 2 : ℂ) • (v₀ + reflect a v₀))).add
        (hasDerivAt_csmul (hasDerivAt_exp_clock hφ (Complex.I * Real.pi) t)
          (hasDerivAt_const t (gen a v₀)))
    have heq : (Complex.I * ↑Real.pi * ↑(deriv φ t)) • gen a (v t) =
        0 + ((Complex.exp (Complex.I * ↑Real.pi * ↑(φ t)) *
          (Complex.I * ↑Real.pi * ↑(deriv φ t))) • gen a v₀ +
          Complex.exp (Complex.I * ↑Real.pi * ↑(φ t)) • (0 : ℂ × ℂ)) := by
      have hgenv : gen a (v t) = Complex.exp (Complex.I * ↑Real.pi * ↑(φ t)) • gen a v₀ := by
        dsimp [v]
        rw [gen_add, gen_smul, gen_add_reflect ha, smul_zero, zero_add, gen_smul, gen_gen ha]
      rw [hgenv, smul_smul, zero_add, smul_zero, add_zero]
      congr 1
      ring
    rw [heq]
    exact h1
  refine ⟨v, hv_sol, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [v]
    rw [hφ.2.1]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    exact (split_reflect a v₀).symm
  · dsimp [v]
    rw [hφ.2.2.1]
    have hexp : Complex.exp (Complex.I * ↑Real.pi * ↑(1 : ℝ)) = -1 := by
      have : Complex.I * ↑Real.pi * ↑(1 : ℝ) = ↑Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hexp]
    apply Prod.ext <;> simp [gen, reflect] <;> ring
  · rw [(hv_sol 0).deriv, hφ.2.2.2.1]
    simp
  · rw [(hv_sol 1).deriv, hφ.2.2.2.2]
    simp
  · intro w hw hw0
    funext t
    rw [underpass_formula hφ ha hw t, hw0]

private lemma solvesUnderpassODE_iff {φ : ℝ → ℝ} {a : ℂ}
    (hφ : IsSmoothClock φ) (ha : a ^ 3 = 1) (v₀ v₁ : ℂ × ℂ) :
    SolvesUnderpassODE φ a v₀ v₁ ↔ v₁ = reflect a v₀ := by
  constructor
  · rintro ⟨v, hv, h0, h1⟩
    obtain ⟨v_ex, _, _, hv1, _, _, huniq⟩ := underpass_exists_unique hφ ha v₀
    have heq := huniq v hv h0
    rw [← h1, heq, hv1]
  · rintro rfl
    obtain ⟨v, hv, h0, h1, _, _, _⟩ := underpass_exists_unique hφ ha v₀
    exact ⟨v, hv, h0, h1⟩

private lemma omega_cube : omega ^ 3 = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Complex.I * ↑Real.pi / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_ne_one : omega ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [omega, Complex.one_im, Complex.exp_im] at him
  have hre : (2 * Complex.I * ↑Real.pi / 3).re = 0 := by simp
  have him' : (2 * Complex.I * ↑Real.pi / 3).im = 2 * Real.pi / 3 := by simp
  rw [hre, him', Real.exp_zero, one_mul] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

private lemma omega_sq_ne_one : omega ^ 2 ≠ 1 := by
  intro h
  have h3 := omega_cube
  have hmul : omega * omega ^ 2 = 1 := by
    calc omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := h3
  rw [h, mul_one] at hmul
  exact omega_ne_one hmul

private lemma omega_sq_ne_omega : omega ^ 2 ≠ omega := by
  intro h
  have h0 : omega * (omega - 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h0 with hzero | hone
  · have h3 := omega_cube
    rw [hzero] at h3
    norm_num at h3
  · exact omega_ne_one (sub_eq_zero.mp hone)

private lemma encode_injective : Function.Injective encode := by
  have hval : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  intro c₁ c₂ h
  have h1 : (encode c₁).1 = (encode c₂).1 := congrArg Prod.fst h
  rcases hval c₁ with rfl | rfl | rfl <;> rcases hval c₂ with rfl | rfl | rfl
  · rfl
  · exfalso; simp only [encode, hv0, hv1, pow_zero, pow_one] at h1; exact omega_ne_one h1.symm
  · exfalso; simp only [encode, hv0, hv2, pow_zero] at h1; exact omega_sq_ne_one h1.symm
  · exfalso; simp only [encode, hv0, hv1, pow_zero, pow_one] at h1; exact omega_ne_one h1
  · rfl
  · exfalso; simp only [encode, hv1, hv2, pow_one] at h1; exact omega_sq_ne_omega h1.symm
  · exfalso; simp only [encode, hv0, hv2, pow_zero] at h1; exact omega_sq_ne_one h1
  · exfalso; simp only [encode, hv1, hv2, pow_one] at h1; exact omega_sq_ne_omega h1
  · rfl

private lemma omega_pow_mod (n : ℕ) : omega ^ n = omega ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, omega_cube, one_pow, one_mul]

private lemma encode_fst_cube (a : ZMod 3) : (encode a).1 ^ 3 = 1 := by
  simp only [encode]
  rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]

private lemma reflect_encode (a b : ZMod 3) :
    reflect (encode a).1 (encode b) = encode (2 * a - b) := by
  have hval : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hval a with rfl | rfl | rfl <;> rcases hval b with rfl | rfl | rfl
  all_goals
    refine Prod.ext ?_ ?_
    · dsimp only [reflect, encode]
      rw [← pow_mul, ← pow_add, omega_pow_mod]
      exact congrArg (omega ^ ·) (by decide)
    · dsimp only [reflect, encode]
      rw [← pow_add, omega_pow_mod]
      exact congrArg (omega ^ ·) (by decide)

private lemma solvesUnderpassODE_encode {φ : ℝ → ℝ} (hφ : IsSmoothClock φ)
    (a b : ZMod 3) (v₁ : ℂ × ℂ) :
    SolvesUnderpassODE φ (encode a).1 (encode b) v₁ ↔ v₁ = encode (2 * a - b) := by
  rw [solvesUnderpassODE_iff hφ (encode_fst_cube a), reflect_encode]

private def IsColoring (D : KnotDiagram) (c : Fin D.numArcs → ZMod 3) : Prop :=
  ∀ cr ∈ D.crossings, c cr.underOut = 2 * c cr.over - c cr.underIn

private noncomputable def consistentEquivColoring {φ : ℝ → ℝ} (hφ : IsSmoothClock φ)
    (D : KnotDiagram) :
    {s // IsConsistentState φ D s} ≃ {c // IsColoring D c} where
  toFun := fun ⟨s, hs⟩ =>
    ⟨fun i => Classical.choose (hs.1 i), by
      intro cr hcr
      have hsol := hs.2 cr hcr
      rw [Classical.choose_spec (hs.1 cr.over),
          Classical.choose_spec (hs.1 cr.underIn),
          Classical.choose_spec (hs.1 cr.underOut)] at hsol
      exact encode_injective ((solvesUnderpassODE_encode hφ _ _ _).mp hsol)⟩
  invFun := fun ⟨c, hc⟩ =>
    ⟨fun i => encode (c i),
      ⟨fun i => ⟨c i, rfl⟩, by
        intro cr hcr
        exact (solvesUnderpassODE_encode hφ _ _ _).mpr (congrArg encode (hc cr hcr))⟩⟩
  left_inv := fun ⟨s, hs⟩ =>
    Subtype.ext (funext fun i => (Classical.choose_spec (hs.1 i)).symm)
  right_inv := fun ⟨c, hc⟩ =>
    Subtype.ext (funext fun i =>
      encode_injective (Classical.choose_spec (⟨c i, rfl⟩ : ∃ x, encode (c i) = encode x)).symm)

private def unknotColoringEquiv : {c // IsColoring unknot c} ≃ ZMod 3 where
  toFun := fun ⟨c, _⟩ => c (0 : Fin 1)
  invFun := fun x => ⟨fun _ => x, by intro cr hcr; exact absurd hcr (List.not_mem_nil)⟩
  left_inv := fun ⟨c, _⟩ => by
    apply Subtype.ext
    funext i
    have hi : i = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2))
    rw [hi]
  right_inv := fun _ => rfl

private def trefoilColoringEquiv : {c // IsColoring trefoil c} ≃ ZMod 3 × ZMod 3 where
  toFun := fun ⟨c, _⟩ => (c (0 : Fin 3), c (1 : Fin 3))
  invFun := fun p =>
    ⟨fun i : Fin 3 => if i = 0 then p.1 else if i = 1 then p.2 else 2 * p.1 - p.2, by
      intro cr hcr
      have h3 : (3 : ZMod 3) = 0 := by decide
      rcases List.mem_cons.mp hcr with rfl | hcr
      · rfl
      · rcases List.mem_cons.mp hcr with rfl | hcr
        · change p.1 = 2 * p.2 - (2 * p.1 - p.2)
          linear_combination (p.1 - p.2) * h3
        · rcases List.mem_cons.mp hcr with rfl | hcr
          · change p.2 = 2 * (2 * p.1 - p.2) - p.1
            linear_combination (p.2 - p.1) * h3
          · exact absurd hcr List.not_mem_nil⟩
  left_inv := fun ⟨c, hc⟩ => by
    apply Subtype.ext
    funext i
    have hi : i = (0 : Fin 3) ∨ i = (1 : Fin 3) ∨ i = (2 : Fin 3) := by
      rcases i with ⟨v, hv⟩
      dsimp only [trefoil] at hv
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    rcases hi with rfl | rfl | rfl
    · rfl
    · rfl
    · exact (hc ⟨(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)⟩ List.mem_cons_self).symm
  right_inv := fun ⟨_, _⟩ => rfl

private def r1ColoringEquiv (D : KnotDiagram) (a : Fin D.numArcs) :
    {c // IsColoring D c} ≃ {c // IsColoring (addR1 D a) c} where
  toFun := fun ⟨c, hc⟩ =>
    let f : Fin (D.numArcs + 1) → ZMod 3 := Fin.snoc c (c a)
    ⟨f, by
      intro cr hcr
      rcases List.mem_cons.mp hcr with rfl | hcr
      · dsimp only [f]
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        ring
      · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
        dsimp only [f]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc cr₀ hcr₀⟩
  invFun := fun ⟨c', hc'⟩ =>
    ⟨fun i => c' i.castSucc, by
      intro cr hcr
      exact hc' ⟨cr.over.castSucc, cr.underIn.castSucc, cr.underOut.castSucc⟩
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hcr))⟩
  left_inv := fun ⟨c, _⟩ => by
    apply Subtype.ext
    funext i
    dsimp only
    exact Fin.snoc_castSucc _ _ _
  right_inv := fun ⟨c', hc'⟩ => by
    apply Subtype.ext
    funext j
    dsimp only
    refine Fin.lastCases ?_ ?_ j
    · refine (Fin.snoc_last _ _).trans ?_
      have h1 := hc' ⟨a.castSucc, a.castSucc, Fin.last D.numArcs⟩ List.mem_cons_self
      dsimp only at h1
      rw [h1]
      ring
    · intro i
      exact Fin.snoc_castSucc _ _ _

private def r2ColoringEquiv (D : KnotDiagram) (a b : Fin D.numArcs) :
    {c // IsColoring D c} ≃ {c // IsColoring (addR2 D a b) c} where
  toFun := fun ⟨c, hc⟩ =>
    let f : Fin (D.numArcs + 2) → ZMod 3 := Fin.snoc (Fin.snoc c (2 * c a - c b)) (c b)
    ⟨f, by
      intro cr hcr
      rcases List.mem_cons.mp hcr with rfl | hcr
      · dsimp only [f]
        rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rcases List.mem_cons.mp hcr with rfl | hcr
        · dsimp only [f]
          rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
              Fin.snoc_last]
          ring
        · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
          dsimp only [f]
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
              Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hc cr₀ hcr₀⟩
  invFun := fun ⟨c', hc'⟩ =>
    ⟨fun i => c' i.castSucc.castSucc, by
      intro cr hcr
      exact hc' ⟨cr.over.castSucc.castSucc, cr.underIn.castSucc.castSucc,
          cr.underOut.castSucc.castSucc⟩
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hcr)))⟩
  left_inv := fun ⟨c, _⟩ => by
    apply Subtype.ext
    funext i
    dsimp only
    exact (Fin.snoc_castSucc _ _ _).trans (Fin.snoc_castSucc _ _ _)
  right_inv := fun ⟨c', hc'⟩ => by
    apply Subtype.ext
    funext j
    dsimp only
    refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ ?_ k) j
    · refine (Fin.snoc_last _ _).trans ?_
      have h1 := hc' ⟨a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last D.numArcs).castSucc⟩
        List.mem_cons_self
      have h2 := hc' ⟨a.castSucc.castSucc, (Fin.last D.numArcs).castSucc, Fin.last (D.numArcs + 1)⟩
        (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at h1 h2
      rw [h2, h1]
      ring
    · refine ((Fin.snoc_castSucc _ _ _).trans (Fin.snoc_last _ _)).trans ?_
      have h1 := hc' ⟨a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last D.numArcs).castSucc⟩
        List.mem_cons_self
      dsimp only at h1
      exact h1.symm
    · intro i
      exact (Fin.snoc_castSucc _ _ _).trans (Fin.snoc_castSucc _ _ _)

private lemma r2_exit_eq {φ : ℝ → ℝ} (hφ : IsSmoothClock φ) (D : KnotDiagram)
    (a b : Fin D.numArcs) (s : Fin (addR2 D a b).numArcs → ℂ × ℂ)
    (hs : IsConsistentState φ (addR2 D a b) s) :
    s (Fin.last (D.numArcs + 1)) = s b.castSucc.castSucc := by
  let c : Fin (D.numArcs + 2) → ZMod 3 := (consistentEquivColoring hφ (addR2 D a b) ⟨s, hs⟩).1
  have hc : IsColoring (addR2 D a b) c := (consistentEquivColoring hφ (addR2 D a b) ⟨s, hs⟩).2
  have h1 : c (Fin.last D.numArcs).castSucc = 2 * c a.castSucc.castSucc - c b.castSucc.castSucc :=
    hc ⟨a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last D.numArcs).castSucc⟩ List.mem_cons_self
  have h2 : c (Fin.last (D.numArcs + 1)) =
      2 * c a.castSucc.castSucc - c (Fin.last D.numArcs).castSucc :=
    hc ⟨a.castSucc.castSucc, (Fin.last D.numArcs).castSucc, Fin.last (D.numArcs + 1)⟩
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have heq : c (Fin.last (D.numArcs + 1)) = c b.castSucc.castSucc := by
    rw [h2, h1]
    ring
  exact (Classical.choose_spec (hs.1 (Fin.last (D.numArcs + 1)))).trans
    ((congrArg encode heq).trans (Classical.choose_spec (hs.1 b.castSucc.castSucc)).symm)

private lemma lift_val_ne {n : ℕ} (i : Fin n) :
    (i.castSucc.castSucc.castSucc : Fin (n + 3)).val ≠ n := by
  simp only [Fin.val_castSucc]
  omega

private lemma u_val_eq (n : ℕ) :
    ((Fin.last n).castSucc.castSucc : Fin (n + 3)).val = n := by
  simp only [Fin.val_castSucc, Fin.val_last]

private lemma y_val_ne (n : ℕ) :
    ((Fin.last (n + 1)).castSucc : Fin (n + 3)).val ≠ n := by
  simp only [Fin.val_castSucc, Fin.val_last]
  omega

private lemma z_val_ne (n : ℕ) :
    (Fin.last (n + 2) : Fin (n + 3)).val ≠ n := by
  simp only [Fin.val_last]
  omega

private def r3Step (n : ℕ) (x y : Fin (n + 3)) (f : Fin (n + 3) → ZMod 3) :
    Fin (n + 3) → ZMod 3 :=
  fun j => if j.val = n then 2 * f x - f y else f j

private def r3ColoringEquiv (D : KnotDiagram) (a b c : Fin D.numArcs) :
    {col // IsColoring (addR3LHS D a b c) col} ≃ {col // IsColoring (addR3RHS D a b c) col} where
  toFun := fun ⟨col, hcol⟩ =>
    let f : Fin (D.numArcs + 3) → ZMod 3 := col
    ⟨r3Step D.numArcs a.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc f, by
      intro cr hcr
      rcases List.mem_cons.mp hcr with rfl | hcr
      · dsimp only [r3Step]
        rw [if_neg (y_val_ne D.numArcs), if_neg (lift_val_ne a), if_neg (lift_val_ne b)]
        exact hcol ⟨a.castSucc.castSucc.castSucc, b.castSucc.castSucc.castSucc,
          (Fin.last (D.numArcs + 1)).castSucc⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hcr with rfl | hcr
        · dsimp only [r3Step]
          rw [if_pos (u_val_eq D.numArcs), if_neg (lift_val_ne a), if_neg (lift_val_ne c)]
        · rcases List.mem_cons.mp hcr with rfl | hcr
          · dsimp only [r3Step]
            rw [if_neg (z_val_ne D.numArcs), if_neg (y_val_ne D.numArcs),
                if_pos (u_val_eq D.numArcs)]
            have hu : f (Fin.last D.numArcs).castSucc.castSucc =
                2 * f b.castSucc.castSucc.castSucc - f c.castSucc.castSucc.castSucc :=
              hcol ⟨b.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
                (Fin.last D.numArcs).castSucc.castSucc⟩ List.mem_cons_self
            have hy : f (Fin.last (D.numArcs + 1)).castSucc =
                2 * f a.castSucc.castSucc.castSucc - f b.castSucc.castSucc.castSucc :=
              hcol ⟨a.castSucc.castSucc.castSucc, b.castSucc.castSucc.castSucc,
                (Fin.last (D.numArcs + 1)).castSucc⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hz : f (Fin.last (D.numArcs + 2)) =
                2 * f a.castSucc.castSucc.castSucc - f (Fin.last D.numArcs).castSucc.castSucc :=
              hcol ⟨a.castSucc.castSucc.castSucc, (Fin.last D.numArcs).castSucc.castSucc,
                Fin.last (D.numArcs + 2)⟩
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [hz, hu, hy]
            ring
          · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
            dsimp only [r3Step]
            rw [if_neg (lift_val_ne cr₀.underOut), if_neg (lift_val_ne cr₀.over),
                if_neg (lift_val_ne cr₀.underIn)]
            exact hcol ⟨cr₀.over.castSucc.castSucc.castSucc, cr₀.underIn.castSucc.castSucc.castSucc,
              cr₀.underOut.castSucc.castSucc.castSucc⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map_of_mem hcr₀))))⟩
  invFun := fun ⟨col, hcol⟩ =>
    let f : Fin (D.numArcs + 3) → ZMod 3 := col
    ⟨r3Step D.numArcs b.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc f, by
      intro cr hcr
      rcases List.mem_cons.mp hcr with rfl | hcr
      · dsimp only [r3Step]
        rw [if_pos (u_val_eq D.numArcs), if_neg (lift_val_ne b), if_neg (lift_val_ne c)]
      · rcases List.mem_cons.mp hcr with rfl | hcr
        · dsimp only [r3Step]
          rw [if_neg (y_val_ne D.numArcs), if_neg (lift_val_ne a), if_neg (lift_val_ne b)]
          exact hcol ⟨a.castSucc.castSucc.castSucc, b.castSucc.castSucc.castSucc,
            (Fin.last (D.numArcs + 1)).castSucc⟩ List.mem_cons_self
        · rcases List.mem_cons.mp hcr with rfl | hcr
          · dsimp only [r3Step]
            rw [if_neg (z_val_ne D.numArcs), if_neg (lift_val_ne a), if_pos (u_val_eq D.numArcs)]
            have hy : f (Fin.last (D.numArcs + 1)).castSucc =
                2 * f a.castSucc.castSucc.castSucc - f b.castSucc.castSucc.castSucc :=
              hcol ⟨a.castSucc.castSucc.castSucc, b.castSucc.castSucc.castSucc,
                (Fin.last (D.numArcs + 1)).castSucc⟩ List.mem_cons_self
            have hw : f (Fin.last D.numArcs).castSucc.castSucc =
                2 * f a.castSucc.castSucc.castSucc - f c.castSucc.castSucc.castSucc :=
              hcol ⟨a.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
                (Fin.last D.numArcs).castSucc.castSucc⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hz : f (Fin.last (D.numArcs + 2)) =
                2 * f (Fin.last (D.numArcs + 1)).castSucc -
                  f (Fin.last D.numArcs).castSucc.castSucc :=
              hcol ⟨(Fin.last (D.numArcs + 1)).castSucc, (Fin.last D.numArcs).castSucc.castSucc,
                Fin.last (D.numArcs + 2)⟩
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [hz, hy, hw]
            ring
          · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
            dsimp only [r3Step]
            rw [if_neg (lift_val_ne cr₀.underOut), if_neg (lift_val_ne cr₀.over),
                if_neg (lift_val_ne cr₀.underIn)]
            exact hcol ⟨cr₀.over.castSucc.castSucc.castSucc, cr₀.underIn.castSucc.castSucc.castSucc,
              cr₀.underOut.castSucc.castSucc.castSucc⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map_of_mem hcr₀))))⟩
  left_inv := fun ⟨col, hcol⟩ => by
    apply Subtype.ext
    funext j
    dsimp only [r3Step]
    by_cases hj : j.val = D.numArcs
    · have hjeq : j = (Fin.last D.numArcs).castSucc.castSucc := Fin.ext (by simpa using hj)
      subst hjeq
      rw [if_pos (u_val_eq D.numArcs), if_neg (lift_val_ne b), if_neg (lift_val_ne c)]
      exact (hcol ⟨b.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
        (Fin.last D.numArcs).castSucc.castSucc⟩ List.mem_cons_self).symm
    · rw [if_neg hj, if_neg hj]
  right_inv := fun ⟨col, hcol⟩ => by
    apply Subtype.ext
    funext j
    dsimp only [r3Step]
    by_cases hj : j.val = D.numArcs
    · have hjeq : j = (Fin.last D.numArcs).castSucc.castSucc := Fin.ext (by simpa using hj)
      subst hjeq
      rw [if_pos (u_val_eq D.numArcs), if_neg (lift_val_ne a), if_neg (lift_val_ne c)]
      exact (hcol ⟨a.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
        (Fin.last D.numArcs).castSucc.castSucc⟩ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    · rw [if_neg hj, if_neg hj]

end OMA.S_mo_223396

theorem OMA.solution : type_of% @OMA.S_mo_223396.main := by
  open OMA.S_mo_223396 in
  refine ⟨⟨clockFn, isSmoothClock_clockFn⟩, ?_⟩
  intro φ hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hfix t
      rw [underpass_formula hφ ha hv t, hfix, gen, hfix, sub_self, smul_zero, smul_zero, add_zero]
      apply Prod.ext <;> simp <;> ring
    · intro v hv hneg t
      rw [underpass_formula hφ ha hv t, hneg, add_neg_cancel, smul_zero, zero_add, gen, hneg]
      have hsub : (1 / 2 : ℂ) • (v 0 - -v 0) = v 0 := by
        apply Prod.ext <;> simp <;> ring
      rw [hsub]
    · exact underpass_exists_unique hφ ha
  · exact ⟨omega_cube, omega_ne_one, encode_injective, solvesUnderpassODE_encode hφ⟩
  · constructor
    · rw [Nat.card_congr ((consistentEquivColoring hφ unknot).trans unknotColoringEquiv)]
      exact Nat.card_zmod 3
    · rw [Nat.card_congr ((consistentEquivColoring hφ trefoil).trans trefoilColoringEquiv)]
      rw [Nat.card_prod, Nat.card_zmod 3]
  · intro D a b c
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · exact ⟨(consistentEquivColoring hφ D).trans
        ((r1ColoringEquiv D a).trans (consistentEquivColoring hφ (addR1 D a)).symm)⟩
    · exact ⟨(consistentEquivColoring hφ D).trans
        ((r2ColoringEquiv D a b).trans (consistentEquivColoring hφ (addR2 D a b)).symm)⟩
    · exact r2_exit_eq hφ D a b
    · refine ⟨(consistentEquivColoring hφ (addR3LHS D a b c)).trans
        ((r3ColoringEquiv D a b c).trans (consistentEquivColoring hφ (addR3RHS D a b c)).symm), ?_⟩
      intro s
      refine ⟨?_, ?_, ?_⟩
      · intro i
        exact (congrArg encode (if_neg (lift_val_ne i))).trans
          (Classical.choose_spec (s.2.1 i.castSucc.castSucc.castSucc)).symm
      · exact (congrArg encode (if_neg (y_val_ne D.numArcs))).trans
          (Classical.choose_spec (s.2.1 (Fin.last (D.numArcs + 1)).castSucc)).symm
      · exact (congrArg encode (if_neg (z_val_ne D.numArcs))).trans
          (Classical.choose_spec (s.2.1 (Fin.last (D.numArcs + 2)))).symm
