import OMAStatements.S_mo_376264

open OMA.S_mo_376264
open scoped Topology ContDiff
open Filter

abbrev MOE := EuclideanSpace ℝ (Fin 3)

def moT (x : MOE) : ℝ := x.ofLp (2 : Fin 3)

noncomputable def moQ (x : MOE) : ℝ := 4 - ‖x‖ ^ 2

noncomputable def moG (a e t : ℝ) : ℝ :=
  e / (1 - a) * ((1 + t / e) ^ (1 - a) - 1)

noncomputable def moD (a e t : ℝ) : ℝ := (1 + t / e) ^ (-a)

noncomputable def moU (a e : ℝ) (x : MOE) : ℝ := (1 / 20) * (moQ x * moG a e (moT x))

lemma moT_line (i : Fin 3) (x : MOE) (s : ℝ) :
    moT (x + s • EuclideanSpace.single i (1 : ℝ)) =
      moT x + s * (if (2 : Fin 3) = i then 1 else 0) := by
  simp [moT, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]

lemma moQ_line (i : Fin 3) (x : MOE) (s : ℝ) :
    moQ (x + s • EuclideanSpace.single i (1 : ℝ)) =
      moQ x - 2 * x.ofLp i * s - s ^ 2 := by
  simp only [moQ, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true, mul_one]
  rw [show (∑ j ∈ Finset.univ.erase i, (x.ofLp j + s * (if j = i then 1 else 0)) ^ 2) =
      ∑ j ∈ Finset.univ.erase i, x.ofLp j ^ 2 by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]]
  ring

lemma moG_der {a e t : ℝ} (ha : a ≠ 1) (he : 0 < e) (ht : 0 < 1 + t / e) :
    HasDerivAt (moG a e) (moD a e t) t := by
  have hb : HasDerivAt (fun s : ℝ => 1 + s / e) (1 / e) t := by
    simpa using ((hasDerivAt_id t).div_const e).const_add 1
  have h := (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl ht.ne')).comp t hb
  have h' := (h.sub_const 1).const_mul (e / (1 - a))
  convert h' using 1 <;> try rfl
  simp only [moD, sub_sub_cancel_left]
  have hne : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  field_simp

lemma moD_der {a e t : ℝ} (he : 0 < e) (ht : 0 < 1 + t / e) :
    HasDerivAt (moD a e) ((-a) * moD a e t / (t + e)) t := by
  have hb : HasDerivAt (fun s : ℝ => 1 + s / e) (1 / e) t := by
    simpa using ((hasDerivAt_id t).div_const e).const_add 1
  have h := (Real.hasDerivAt_rpow_const (p := -a) (Or.inl ht.ne')).comp t hb
  convert h using 1 <;> try rfl
  unfold moD
  rw [Real.rpow_sub_one ht.ne']
  have hh : (1 + t / e) * e = t + e := by
    field_simp
    ring
  rw [← hh]
  field_simp

lemma moT_der (i : Fin 3) (x : MOE) :
    HasDerivAt (fun s : ℝ => moT (x + s • EuclideanSpace.single i (1 : ℝ)))
      (if (2 : Fin 3) = i then 1 else 0) 0 := by
  simp only [moT_line]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (if (2 : Fin 3) = i then (1 : ℝ) else 0)).const_add (moT x)

lemma moQ_der (i : Fin 3) (x : MOE) :
    HasDerivAt (fun s : ℝ => moQ (x + s • EuclideanSpace.single i (1 : ℝ)))
      (-2 * x.ofLp i) 0 := by
  simp only [moQ_line]
  have h := (hasDerivAt_const (0 : ℝ) (moQ x)).sub
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x.ofLp i))
  simpa [neg_mul, Pi.sub_def, Pi.pow_def, id_eq] using h.sub ((hasDerivAt_id (0 : ℝ)).pow 2)

lemma moX_der (i : Fin 3) (x : MOE) :
    HasDerivAt (fun s : ℝ => (x + s • EuclideanSpace.single i (1 : ℝ)).ofLp i) 1 0 := by
  simpa [EuclideanSpace.single, PiLp.single_apply, smul_eq_mul] using
    (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp i)

lemma moT_chain (i : Fin 3) (x : MOE) {F : ℝ → ℝ} {v : ℝ}
    (h : HasDerivAt F v (moT x)) :
    HasDerivAt (fun s : ℝ => F (moT (x + s • EuclideanSpace.single i (1 : ℝ))))
      (v * (if (2 : Fin 3) = i then 1 else 0)) 0 := by
  have hh : HasDerivAt F v (moT (x + (0 : ℝ) • EuclideanSpace.single i 1)) := by
    simpa using h
  exact hh.comp 0 (moT_der i x)

lemma moCoord {a e : ℝ} (ha : a ≠ 1) (he : 0 < e) (x : MOE)
    (ht : 0 < 1 + moT x / e) (i : Fin 3) :
    coordDeriv (moU a e) i x = (1 / 20) *
      (-2 * x.ofLp i * moG a e (moT x) +
        moQ x * (moD a e (moT x) * (if (2 : Fin 3) = i then 1 else 0))) := by
  have h := (moQ_der i x).mul (moT_chain i x (moG_der ha he ht))
  simpa [coordDeriv, moU, Function.comp_def, add_comm] using
    (h.const_mul (1 / 20 : ℝ)).deriv

lemma moCoord2 {a e : ℝ} (ha : a ≠ 1) (he : 0 < e) (x : MOE)
    (ht : 0 < 1 + moT x / e) (i : Fin 3) :
    coordDeriv2 (moU a e) i x = (1 / 20) *
      (-2 * moG a e (moT x) + (if (2 : Fin 3) = i then 1 else 0) *
        (-4 * moT x * moD a e (moT x) +
          moQ x * ((-a) * moD a e (moT x) / (moT x + e)))) := by
  let k : ℝ := if (2 : Fin 3) = i then 1 else 0
  have hG := moT_chain i x (moG_der ha he ht)
  have hD := moT_chain i x (moD_der (a := a) he ht)
  have hd := ((((moX_der i x).const_mul (-2)).mul hG).add
    ((moQ_der i x).mul (hD.mul_const k))).const_mul (1 / 20 : ℝ)
  have hc : ContinuousAt (fun s : ℝ => 1 + moT (x + s • EuclideanSpace.single i (1 : ℝ)) / e) 0 :=
    (moT_der i x).continuousAt.div_const e |>.const_add 1
  have hev : ∀ᶠ s : ℝ in 𝓝 0, 0 <
      1 + moT (x + s • EuclideanSpace.single i (1 : ℝ)) / e :=
    hc (Ioi_mem_nhds (by simpa using ht))
  have heq : (fun s : ℝ => coordDeriv (moU a e) i
        (x + s • EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 0]
      (fun s : ℝ => (1 / 20) *
        (-2 * (x + s • EuclideanSpace.single i (1 : ℝ)).ofLp i *
          moG a e (moT (x + s • EuclideanSpace.single i (1 : ℝ))) +
          moQ (x + s • EuclideanSpace.single i (1 : ℝ)) *
            (moD a e (moT (x + s • EuclideanSpace.single i (1 : ℝ))) * k))) := by
    filter_upwards [hev] with s hs using moCoord ha he _ hs i
  unfold coordDeriv2
  rw [heq.deriv_eq]
  erw [hd.deriv]
  simp only [zero_smul, add_zero]
  by_cases hi : (2 : Fin 3) = i
  · subst i
    simp [k, moT]
    ring
  · simp [k, hi]

lemma moBase {e t : ℝ} (he : 0 < e) (ht : 0 ≤ t) : 0 < 1 + t / e := by
  linarith [div_nonneg ht he.le]

lemma moD_bound {a e t : ℝ} (ha : 0 < a) (he : 0 < e) (ht : 0 ≤ t) :
    0 ≤ moD a e t ∧ moD a e t ≤ 1 := by
  have hb : 1 ≤ 1 + t / e := le_add_of_nonneg_right (div_nonneg ht he.le)
  exact ⟨Real.rpow_nonneg (moBase he ht).le _, by
    simpa [moD] using Real.rpow_le_rpow_of_exponent_le hb (neg_nonpos.mpr ha.le)⟩

lemma moG_zero (a e : ℝ) : moG a e 0 = 0 := by
  simp [moG]

lemma moG_bound {a e t : ℝ} (ha : 0 < a) (ha' : a ≠ 1)
    (he : 0 < e) (ht : 0 ≤ t) : |moG a e t| ≤ t := by
  have h := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := moG a e) (f' := moD a e) (C := 1)
    (fun s hs => (moG_der ha' he (moBase he hs.1)).hasDerivWithinAt)
    (fun s hs => by
      obtain ⟨h0, h1⟩ := moD_bound ha he hs.1
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1)
    (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
  simpa [moG_zero, Real.norm_eq_abs, abs_of_nonneg ht] using h

lemma moT_contDiff : ContDiff ℝ ∞ moT :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

lemma moHalfOpen (hN : 3 ≤ 3) : IsOpen (halfBall hN 2) := by
  change IsOpen ({x : MOE | ‖x‖ < 2} ∩ {x | 0 < moT x})
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const moT_contDiff.continuous)

lemma moClosure (hN : 3 ≤ 3) :
    closure (halfBall hN 2) ⊆ {x : MOE | ‖x‖ ≤ 2 ∧ 0 ≤ moT x} := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const moT_contDiff.continuous)

lemma moSmooth (hN : 3 ≤ 3) (a e : ℝ) (he : 0 < e) :
    SmoothUpToBoundary hN 2 (moU a e) := by
  let V : Set MOE := {x | 0 < 1 + moT x / e}
  have hb : ContDiff ℝ ∞ (fun x => 1 + moT x / e) :=
    contDiff_const.add (moT_contDiff.div_const e)
  refine ⟨V, isOpen_lt continuous_const hb.continuous, ?_, ?_⟩
  · intro x hx
    exact moBase he (moClosure hN hx).2
  · intro x hx
    have hg : ContDiffAt ℝ ∞ (fun y : MOE => (1 + moT y / e) ^ (1 - a)) x := by
      have hr : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (1 - a)) (1 + moT x / e) :=
        Real.contDiffAt_rpow_const_of_ne (show 0 < 1 + moT x / e from hx).ne'
      change ContDiffAt ℝ ∞
        ((fun t : ℝ => t ^ (1 - a)) ∘ (fun y : MOE => 1 + moT y / e)) x
      exact hr.comp x hb.contDiffAt
    have hq : ContDiff ℝ ∞ moQ := contDiff_const.sub (contDiff_norm_sq ℝ)
    exact (contDiffAt_const.mul (hq.contDiffAt.mul
      (contDiffAt_const.mul (hg.sub contDiffAt_const)))).contDiffWithinAt

lemma moBoundary (hN : 3 ≤ 3) (a e : ℝ) (x : MOE)
    (hx : x ∈ frontier (halfBall hN 2)) : moU a e x = 0 := by
  rw [frontier, (moHalfOpen hN).interior_eq] at hx
  obtain ⟨hn, ht⟩ := moClosure hN hx.1
  by_cases h : moT x = 0
  · simp [moU, h, moG_zero]
  · have hn' : ‖x‖ = 2 := by
      by_contra hn'
      exact hx.2 ⟨lt_of_le_of_ne hn hn', lt_of_le_of_ne ht (Ne.symm h)⟩
    norm_num [moU, moQ, hn']

noncomputable def moF (a e : ℝ) (x : MOE) : ℝ :=
  (1 / 20) * (6 * moG a e (moT x) + 4 * moT x * moD a e (moT x) +
    2 * a * (moT x / (moT x + e)) * moG a e (moT x))

lemma moPDE (hN : 3 ≤ 3) {a e : ℝ} (ha : a ≠ 1) (he : 0 < e) :
    IsHalfBallSolution hN a e (moU a e) (moF a e) := by
  refine ⟨moSmooth hN a e he, ?_, moBoundary hN a e⟩
  intro x hx
  have ht : 0 < moT x := hx.2
  have hb := moBase he ht.le
  change -laplacian (moU a e) x - a * coordDeriv (moU a e) 2 x / (moT x + e)
    = moF a e x
  rw [moCoord ha he x hb]
  simp only [laplacian, moCoord2 ha he x hb, Fin.sum_univ_three]
  norm_num [moF, moT, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  ring

lemma moT_le (x : MOE) : |moT x| ≤ ‖x‖ := by
  exact PiLp.norm_apply_le x (2 : Fin 3)

lemma moGrad_eq {a e : ℝ} (ha : a ≠ 1) (he : 0 < e) (x : MOE)
    (ht : 0 ≤ moT x) :
    gradVec (moU a e) x =
      (1 / 20 : ℝ) • ((-2 * moG a e (moT x)) • x +
        (moQ x * moD a e (moT x)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  apply PiLp.ext
  intro i
  simp only [gradVec, WithLp.ofLp_toLp, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, moCoord ha he x (moBase he ht)]
  by_cases h : i = (2 : Fin 3)
  · subst i
    simp
    ring
  · simp [h, Ne.symm h]
    ring

lemma moGrad_bound (hN : 3 ≤ 3) {a e : ℝ} (ha : 0 < a) (ha' : a ≠ 1)
    (he : 0 < e) (x : MOE) (hx : x ∈ halfBall hN 2) :
    ‖gradVec (moU a e) x‖ ≤ 1 := by
  have hn : ‖x‖ < 2 := hx.1
  have ht : 0 ≤ moT x := hx.2.le
  have ht' : moT x ≤ 2 := by
    have h := moT_le x
    rw [abs_of_nonneg ht] at h
    linarith
  have hg := (moG_bound ha ha' he ht).trans ht'
  obtain ⟨hd0, hd1⟩ := moD_bound ha he ht
  have hq0 : 0 ≤ moQ x := by unfold moQ; nlinarith [norm_nonneg x]
  have hq1 : moQ x ≤ 4 := by unfold moQ; nlinarith
  rw [moGrad_eq ha' he x ht, norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
  calc
    _ ≤ (1 / 20 : ℝ) * (‖(-2 * moG a e (moT x)) • x‖ +
      ‖(moQ x * moD a e (moT x)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 20 : ℝ) * (4 * 2 + 4 * 1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [norm_smul, norm_smul]
      simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
        abs_one, mul_one, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hd0]
      apply add_le_add
      · apply mul_le_mul _ hn.le (norm_nonneg x) (by norm_num)
        norm_num
        linarith
      · simpa using mul_le_mul hq1 hd1 hd0 (by norm_num : (0 : ℝ) ≤ 4)
    _ ≤ 1 := by norm_num

lemma moF_bound (hN : 3 ≤ 3) {a e : ℝ} (ha : 0 < a) (ha' : a ≠ 1)
    (he : 0 < e) (x : MOE) (hx : x ∈ halfBall hN 2) :
    |moF a e x| ≤ 20 + 4 * a := by
  have ht : 0 ≤ moT x := hx.2.le
  have ht' : moT x ≤ 2 := by
    have h := moT_le x
    rw [abs_of_nonneg ht] at h
    exact h.trans hx.1.le
  have hg := (moG_bound ha ha' he ht).trans ht'
  obtain ⟨hd0, hd1⟩ := moD_bound ha he ht
  have hr0 : 0 ≤ moT x / (moT x + e) := div_nonneg ht (by positivity)
  have hr1 : moT x / (moT x + e) ≤ 1 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold moF
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (1 : ℝ) / 20 by norm_num)]
  calc
    _ ≤ (1 / 20 : ℝ) * (|6 * moG a e (moT x)| +
      |4 * moT x * moD a e (moT x)| +
      |2 * a * (moT x / (moT x + e)) * moG a e (moT x)|) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ (1 / 20 : ℝ) * (6 * 2 + 4 * 2 * 1 + 2 * a * 1 * 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simp only [abs_mul, abs_of_nonneg ha.le, abs_of_nonneg ht, abs_of_nonneg hd0,
        abs_of_nonneg hr0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
    _ ≤ 20 + 4 * a := by linarith

noncomputable def moAxis (s : ℝ) : MOE := EuclideanSpace.single (2 : Fin 3) s

lemma moAxis_t (s : ℝ) : moT (moAxis s) = s := by
  simp [moT, moAxis, EuclideanSpace.single]

lemma moAxis_norm (s : ℝ) : ‖moAxis s‖ = |s| := by
  simp [moAxis, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

lemma moAxis_sub (s t : ℝ) : moAxis s - moAxis t = moAxis (s - t) := by
  apply PiLp.ext
  intro i
  simp only [moAxis, EuclideanSpace.single, PiLp.sub_apply, PiLp.single_apply]
  split <;> simp

lemma moAxis_diff {a e : ℝ} (ha : a ≠ 1) (he : 0 < e) (k : ℝ) (hk : 0 ≤ k) :
    coordDeriv (moU a e) 2 (moAxis (k * e)) =
      (1 / 20) * (-2 * (k * e) * (e / (1 - a) * ((1 + k) ^ (1 - a) - 1)) +
        (4 - (k * e) ^ 2) * (1 + k) ^ (-a)) := by
  have ht : 0 ≤ moT (moAxis (k * e)) := by rw [moAxis_t]; positivity
  rw [moCoord ha he _ (moBase he ht)]
  change (1 / 20) * (-2 * moT (moAxis (k * e)) * moG a e (moT (moAxis (k * e))) +
    moQ (moAxis (k * e)) * (moD a e (moT (moAxis (k * e))) *
      (if (2 : Fin 3) = 2 then 1 else 0))) = _
  simp [moAxis_t, moQ, moG, moD, moAxis_norm, abs_of_nonneg hk, abs_of_pos he, he.ne']

lemma moAxis_limit {a : ℝ} (ha : a ≠ 1) {ε : ℕ → ℝ} (he : ∀ m, 0 < ε m)
    (hε : Tendsto ε atTop (𝓝 0)) (k : ℝ) (hk : 0 ≤ k) :
    Tendsto (fun m => coordDeriv (moU a (ε m)) 2 (moAxis (k * ε m)))
      atTop (𝓝 ((1 / 5) * (1 + k) ^ (-a))) := by
  let F : ℝ → ℝ := fun e =>
    (1 / 20) * (-2 * (k * e) * (e / (1 - a) * ((1 + k) ^ (1 - a) - 1)) +
      (4 - (k * e) ^ 2) * (1 + k) ^ (-a))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hf : F 0 = (1 / 5) * (1 + k) ^ (-a) := by
    dsimp [F]
    ring
  have h := (hc.continuousAt (x := 0)).tendsto.comp hε
  rw [hf] at h
  exact h.congr (fun m => (moAxis_diff ha (he m) k hk).symm)

lemma moNoEstimate (hN : 3 ≤ 3) {a : ℝ} (ha : 0 < a) (ha' : a ≠ 1) :
    ¬ HasUniformC1HolderEstimate hN a := by
  intro H
  let ε : ℕ → ℝ := fun m => (1 / (↑m + 1)) * (1 / 4)
  have he (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have he' (m : ℕ) : ε m ≤ 1 / 4 := by
    dsimp [ε]
    have h : (1 : ℝ) / (↑m + 1) ≤ 1 :=
      (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / 4 : ℝ)
  obtain ⟨δ, hδ, _, C, hC, hbound⟩ :=
    H (fun m => moU a (ε m)) (fun m => moF a (ε m)) ε he hε
      (fun m => moPDE hN ha' (he m)) (fun m => moGrad_bound hN ha ha' (he m))
      ⟨20 + 4 * a, by positivity, fun m => moF_bound hN ha ha' (he m)⟩
  have hlim1 := moAxis_limit ha' he hε 1 (by norm_num)
  have hlim2 := moAxis_limit ha' he hε 2 (by norm_num)
  have hlim := hlim1.sub hlim2
  have hr : ContinuousAt (fun t : ℝ => t ^ δ) 0 :=
    Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)
  have hr' : Tendsto (fun m => C * (ε m) ^ δ) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hδ.ne'] using (hr.tendsto.comp hε).const_mul C
  have hub (m : ℕ) :
      coordDeriv (moU a (ε m)) 2 (moAxis (1 * ε m)) -
        coordDeriv (moU a (ε m)) 2 (moAxis (2 * ε m)) ≤ C * (ε m) ^ δ := by
    let y := moAxis (1 * ε m)
    let z := moAxis (2 * ε m)
    have hy : y ∈ halfBall hN 1 := by
      change ‖y‖ < 1 ∧ 0 < moT y
      dsimp [y]
      rw [one_mul, moAxis_t, moAxis_norm, abs_of_pos (he m)]
      exact ⟨by linarith [he' m], he m⟩
    have hz : z ∈ halfBall hN 1 := by
      change ‖z‖ < 1 ∧ 0 < moT z
      dsimp [z]
      rw [moAxis_t, moAxis_norm, abs_of_pos (by positivity)]
      exact ⟨by linarith [he' m], by positivity⟩
    have hd : ‖y - z‖ = ε m := by
      dsimp [y, z]
      rw [moAxis_sub, moAxis_norm, show 1 * ε m - 2 * ε m = -(ε m) by ring,
        abs_neg, abs_of_pos (he m)]
    have hn : y ≠ z := by
      intro h
      rw [h, sub_self, norm_zero] at hd
      exact (he m).ne' hd.symm
    have hb := hbound m y hy y hy y hy z hz hn
    have hquot : ‖gradVec (moU a (ε m)) y - gradVec (moU a (ε m)) z‖ /
        (ε m) ^ δ ≤ C := by
      rw [hd] at hb
      linarith [abs_nonneg (moU a (ε m) y), norm_nonneg (gradVec (moU a (ε m)) y)]
    have hcomp := PiLp.norm_apply_le
      (gradVec (moU a (ε m)) y - gradVec (moU a (ε m)) z) (2 : Fin 3)
    simp only [gradVec, PiLp.sub_apply, Real.norm_eq_abs] at hcomp
    exact (le_abs_self _).trans (hcomp.trans ((div_le_iff₀ (Real.rpow_pos_of_pos (he m) δ)).mp hquot))
  have hle := le_of_tendsto_of_tendsto' hlim hr' hub
  have hpow : (3 : ℝ) ^ (-a) < (2 : ℝ) ^ (-a) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_lt_zero.mpr ha)
  norm_num at hle
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376264.main) := by
  intro H
  let hN : 3 ≤ 3 := le_rfl
  obtain ⟨a, b, ha, hab, h⟩ := H 3 hN
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  by_cases hc : c = 1
  · obtain ⟨d, had, hdc⟩ := exists_between hac
    have hd : d ≠ 1 := ne_of_lt (hc ▸ hdc)
    exact moNoEstimate hN (ha.trans_lt had) hd (h d had (hdc.trans hcb))
  · exact moNoEstimate hN (ha.trans_lt hac) hc (h c hac hcb)
