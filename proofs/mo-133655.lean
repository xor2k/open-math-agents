import OMAStatements.S_mo_133655

open OMA.S_mo_133655

namespace Counter655

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def a : ℕ → ℝ
  | 0 => 1
  | k + 1 => a k / ((k : ℝ) + 3 / 2)

noncomputable def v (k : ℕ) (t : ℝ) : ℝ := a k * t ^ ((k : ℝ) + 1 / 2)

lemma av (k : ℕ) : 0 ≤ a k ∧ a k ≤ 1 := by
  induction k with
  | zero => norm_num [a]
  | succ k ih =>
    rw [a]
    constructor
    · exact div_nonneg ih.1 (by positivity)
    · apply (div_le_iff₀ (by positivity)).2
      linarith [show (0 : ℝ) ≤ k by positivity]

lemma hv (k : ℕ) (t : ℝ) : HasDerivAt (v (k + 1)) (v k t) t := by
  have hh : (↑(k + 1) : ℝ) + 1 / 2 = (k : ℝ) + 3 / 2 := by push_cast; ring
  have hp : (k : ℝ) + 3 / 2 - 1 = (k : ℝ) + 1 / 2 := by ring
  unfold v
  rw [hh]
  have hd := HasDerivAt.const_mul (a (k + 1)) (Real.hasDerivAt_rpow_const
    (x := t) (p := (k : ℝ) + 3 / 2) (Or.inr (by linarith [show (0 : ℝ) ≤ k by positivity])))
  rw [hp] at hd
  have he : a (k + 1) * (((k : ℝ) + 3 / 2) * t ^ ((k : ℝ) + 1 / 2)) =
      a k * t ^ ((k : ℝ) + 1 / 2) := by
    rw [a]
    have hn : (k : ℝ) + 3 / 2 ≠ 0 := by positivity
    field_simp
  rw [he] at hd
  exact hd

lemma vzero (t : ℝ) : v 0 t = Real.sqrt t := by simp [v, a, Real.sqrt_eq_rpow]

lemma smoothV (k : ℕ) : ContDiff ℝ (k : ℕ) (v k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero, show v 0 = Real.sqrt from funext vzero]
    exact Real.continuous_sqrt
  | succ k ih =>
    have hh : (↑(k + 1) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by simp
    rw [hh, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hv k t).differentiableAt, by simp, ?_⟩
    rwa [show deriv (v (k + 1)) = v k from funext fun t => (hv k t).deriv]

lemma coord (k : ℕ) (i : Fin 2) (x : E) :
    coordDeriv i (fun y : E => v (k + 1) (y 0)) x =
      if i = 0 then v k (x 0) else 0 := by
  have hh (t : ℝ) :
      (x + (t - x i) • EuclideanSpace.single i (1 : ℝ)) 0 =
        x 0 + (t - x i) * (if (0 : Fin 2) = i then 1 else 0) := by
    exact congrArg (fun z : ℝ => x 0 + (t - x i) * z)
      (EuclideanSpace.single_apply i 1 0)
  unfold coordDeriv
  simp only [hh]
  by_cases hi : i = 0
  · subst i
    simpa only [ite_true, mul_one, add_sub_cancel] using (hv k (x 0)).deriv
  · simp [hi, Ne.symm hi]

lemma parts (w : List (Fin 2)) (k : ℕ) (x : E) :
    partDeriv w (fun y : E => v (w.length + k) (y 0)) x =
      if ∀ i ∈ w, i = 0 then v k (x 0) else 0 := by
  classical
  induction w generalizing k x with
  | nil => simp [partDeriv]
  | cons i w ih =>
    simp only [List.length_cons, partDeriv]
    rw [show w.length + 1 + k = w.length + (k + 1) by omega]
    rw [show partDeriv w (fun y : E => v (w.length + (k + 1)) (y 0)) =
      (fun x => if ∀ j ∈ w, j = 0 then v (k + 1) (x 0) else 0) from
      funext (ih (k + 1))]
    have he : (∀ j ∈ i :: w, j = 0) ↔ i = 0 ∧ (∀ j ∈ w, j = 0) := by
      constructor
      · intro h
        exact ⟨h i (List.mem_cons_self), fun j hj => h j (List.mem_cons_of_mem i hj)⟩
      · rintro ⟨hi, hw⟩ j hj
        rcases List.mem_cons.mp hj with h | h
        · exact h.trans hi
        · exact hw j h
    by_cases hw : ∀ j ∈ w, j = 0
    · simp only [if_pos hw]
      by_cases hi : i = 0
      · rw [if_pos (he.mpr ⟨hi, hw⟩)]
        simpa only [if_pos hi] using coord k i x
      · rw [if_neg (fun hh => hi (he.mp hh).1)]
        simpa only [if_neg hi] using coord k i x
    · rw [if_neg (fun hh => hw (he.mp hh).2)]
      simp only [if_neg hw, coordDeriv, deriv_const]

noncomputable def u (x : E) : ℝ := v 4 (x 0)
noncomputable def g (x : E) : ℝ := Real.sqrt (x 0)

lemma tensor (x : E) (b : Fin 4 → Fin 2) :
    derivTensor 4 u x b = if b = (fun _ => 0) then g x else 0 := by
  classical
  have h : (∀ i ∈ List.ofFn b, i = 0) ↔ b = (fun _ => 0) := by
    simp only [List.mem_ofFn, forall_exists_index, funext_iff]
    exact ⟨fun h j => h (b j) j rfl, fun h i j hj => hj ▸ h j⟩
  change partDeriv (List.ofFn b) (fun y : E => v 4 (y 0)) x = _
  simpa only [g, ← vzero, List.length_ofFn, Nat.add_zero, h] using
    parts (List.ofFn b) 0 x

lemma projection (x : E) (i : Fin 2) : |x i| ≤ ‖x‖ :=
  PiLp.norm_apply_le x i

lemma vbdd (k : ℕ) (t : ℝ) (ht : |t| ≤ 1) : |v k t| ≤ 1 := by
  have hp : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
  have hh : |t ^ ((k : ℝ) + 1 / 2)| ≤ 1 := by
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg (Real.rpow_nonneg h _)]
      exact Real.rpow_le_one h (le_trans (le_abs_self t) ht) hp
    · rw [Real.rpow_def_of_neg (lt_of_not_ge h), abs_mul,
        abs_of_nonneg (Real.exp_pos _).le]
      have hl : Real.log t ≤ 0 := by
        rw [← Real.log_abs]
        exact Real.log_nonpos (abs_nonneg _) ht
      exact mul_le_one₀ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hl hp))
        (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [v, abs_mul, abs_of_nonneg (av k).1]
  exact mul_le_one₀ (av k).2 (abs_nonneg _) hh

lemma sqrtBound (s t : ℝ) : |Real.sqrt s - Real.sqrt t| ≤ Real.sqrt |s - t| := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm (Real.sqrt s), abs_sub_comm s]
    exact this t s (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases ht : 0 ≤ t
  · have hs := ht.trans h
    have hst := Real.sqrt_le_sqrt h
    have hm := mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hst)
    have hsq := Real.sq_sqrt (sub_nonneg.mpr h)
    have ha := Real.sq_sqrt ht
    have hb := Real.sq_sqrt hs
    by_contra! hh
    have hc := pow_lt_pow_left₀ hh (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    nlinarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht), sub_zero]
    exact Real.sqrt_le_sqrt (by linarith)

lemma gHolder (x y : E) : |g x - g y| ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact (sqrtBound _ _).trans (Real.sqrt_le_sqrt (projection (x - y) 0))

lemma gRange (x : E) (hx : x ∈ Metric.ball (0 : E) 1) : 0 ≤ g x ∧ g x ≤ 1 := by
  rw [mem_ball_zero_iff] at hx
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  simpa [g] using Real.sqrt_le_sqrt
    ((le_abs_self (x 0)).trans ((projection x 0).trans hx.le))

lemma uHolder : IsC4HolderOn (1 / 2) (Metric.ball (0 : E) 1) u := by
  classical
  have hs : ContDiff ℝ 4 u := by
    let p : E →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hp : ContDiff ℝ (4 : ℕ) p := p.contDiff
    exact (smoothV 4).comp hp
  refine ⟨hs.contDiffOn,
    ⟨1, by norm_num, ?_⟩, ⟨1, by norm_num, ?_⟩⟩
  · intro w hw x hx
    rw [mem_ball_zero_iff] at hx
    have he : w.length + (4 - w.length) = 4 := by omega
    have hh := parts w (4 - w.length) x
    rw [he] at hh
    change |partDeriv w (fun x : E => v 4 (x 0)) x| ≤ 1
    rw [hh]
    split_ifs
    · exact vbdd _ _ ((projection x 0).trans hx.le)
    · norm_num
  · intro b x hx y hy
    rw [tensor, tensor, one_mul]
    split_ifs
    · exact gHolder x y
    · simp; positivity


noncomputable def L : LinearDiffOp4 2 where
  coeff := fun k b _ =>
    if k.val = 4 then
      (if b = (fun _ => 0) then 1 else 0) + (if b = (fun _ => 1) then 1 else 0)
    else 0

lemma ell : IsSmoothBoundedElliptic4 (Metric.ball (0 : E) 1) L := by
  classical
  refine ⟨fun k b => contDiffOn_const, ⟨2, by norm_num, ?_⟩, ⟨1 / 2, by norm_num, ?_⟩⟩
  · intro k b x hx
    dsimp [L]
    split_ifs <;> norm_num
  · intro x hx z
    have hh : (∑ b : Fin 4 → Fin 2, L.coeff ⟨4, by decide⟩ b x * ∏ j : Fin 4, z (b j)) =
        z 0 ^ 4 + z 1 ^ 4 := by
      simp [L, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.prod_const]
    rw [hh, EuclideanSpace.norm_eq]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    have hs : 0 ≤ ∑ i : Fin 2, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i hi => sq_nonneg _
    rw [Real.sq_sqrt hs, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 0 ^ 2 - z 1 ^ 2)]

lemma applyL (x : E) : L.apply u x = g x := by
  classical
  unfold LinearDiffOp4.apply
  rw [Finset.sum_eq_single (4 : Fin 5)]
  · simp [L, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', tensor,
      show (fun _ : Fin 4 => (0 : Fin 2)) ≠ (fun _ => 1) by decide]
  · intro k hk hne
    have h : k.val ≠ 4 := fun he => hne (Fin.ext he)
    simp [L, h]
  · simp

noncomputable def N (p : Jet234 2) : ℝ := 1 / 2 - p.2.2 (fun _ => 0)

lemma localN : IsLocHolderJet (3 / 4) N := by
  intro R hR
  refine ⟨max 1 (2 * R), by positivity, ?_⟩
  intro p hp q hq
  have hc : |N p - N q| ≤ ‖p - q‖ := by
    have hh := (norm_le_pi_norm (p - q).2.2 (fun _ => 0)).trans
      ((norm_snd_le (p - q).2).trans (norm_snd_le (p - q)))
    unfold N
    rw [show (1 / 2 - p.2.2 (fun _ => 0)) - (1 / 2 - q.2.2 (fun _ => 0)) =
      -(p.2.2 (fun _ => 0) - q.2.2 (fun _ => 0)) by ring, abs_neg]
    exact hh
  have hb : ‖p - q‖ ≤ 2 * R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hp hq
    linarith [norm_sub_le p q]
  apply hc.trans
  by_cases h : ‖p - q‖ ≤ 1
  · rcases eq_or_lt_of_le (norm_nonneg (p - q)) with hz | hz
    · rw [← hz]; positivity
    have hh := Real.rpow_le_rpow_of_exponent_ge hz h
        (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    simp only [Real.rpow_one] at hh
    exact hh.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have hh : 1 ≤ ‖p - q‖ ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (le_of_not_ge h) (by norm_num)
    exact (hb.trans (le_max_right _ _)).trans (le_mul_of_one_le_right (by positivity) hh)

lemma jetN (x : E) : N (jet234 u x) = 1 / 2 - g x := by
  simp [N, jet234, tensor]

lemma holdG : IsHolderOn (1 / 2) (Metric.ball (0 : E) 1) g := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    have h := gRange x hx
    rw [abs_of_nonneg h.1]
    exact h.2
  · intro x hx y hy
    simpa using gHolder x y

lemma shiftAbs (x : E) (hx : x ∈ Metric.ball (0 : E) 1) : |1 / 2 - g x| ≤ 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := gRange x hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma holdShift : IsHolderOn (1 / 2) (Metric.ball (0 : E) 1) (fun x => 1 / 2 - g x) := by
  refine ⟨1 / 2, 1, by norm_num, by norm_num, shiftAbs, ?_⟩
  intro x hx y hy
  rw [show 1 / 2 - g x - (1 / 2 - g y) = -(g x - g y) by ring, abs_neg, one_mul]
  exact gHolder x y

lemma normLt : holderNorm (1 / 2) (Metric.ball (0 : E) 1) (fun x => 1 / 2 - g x) <
    holderNorm (1 / 2) (Metric.ball (0 : E) 1) g := by
  let s : (E → ℝ) → Set ℝ := fun h =>
    {C | 0 ≤ C ∧ ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ M + H ≤ C ∧
      (∀ x ∈ Metric.ball (0 : E) 1, |h x| ≤ M) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, ∀ y ∈ Metric.ball (0 : E) 1,
        |h x - h y| ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ))}
  change sInf (s (fun x => 1 / 2 - g x)) < sInf (s g)
  suffices hh : sInf (s (fun x => 1 / 2 - g x)) + 1 / 4 ≤ sInf (s g) by linarith
  apply le_csInf
  · obtain ⟨M, H, hM, hH, ha, hb⟩ := holdG
    exact ⟨M + H, add_nonneg hM hH, M, H, hM, hH, le_rfl, ha, hb⟩
  · intro C hC
    obtain ⟨hC, M, H, hM, hH, hMH, ha, hb⟩ := hC
    let x : E := EuclideanSpace.single 0 (9 / 16)
    have hx : x ∈ Metric.ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, EuclideanSpace.norm_single, Real.norm_eq_abs]
      norm_num
    have hg : g x = 3 / 4 := by
      change Real.sqrt ((EuclideanSpace.single 0 (9 / 16 : ℝ) : E) 0) = _
      rw [EuclideanSpace.single_apply, if_pos rfl]
      have he := Real.sqrt_mul_self (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      convert he using 2 <;> norm_num
    have hm := ha x hx
    rw [hg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hm
    have hle : sInf (s (fun x => 1 / 2 - g x)) ≤ 1 / 2 + H := by
      apply csInf_le
      · exact ⟨0, fun c hc => hc.1⟩
      · refine ⟨by positivity, 1 / 2, H, by norm_num, hH, le_rfl, shiftAbs, ?_⟩
        intro x hx y hy
        rw [show 1 / 2 - g x - (1 / 2 - g y) = -(g x - g y) by ring, abs_neg]
        exact hb x hx y hy
    linarith

lemma notHolder : ¬ IsC4HolderOn (3 / 4) (Metric.ball (0 : E) (1 / 2)) u := by
  intro h
  obtain ⟨H, hH, hh⟩ := h.2.2
  let r : ℝ := 1 / (2 * (H + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 / 2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hmul : H * r < 1 := by
    dsimp [r]
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  let x : E := EuclideanSpace.single 0 (r ^ 4)
  have hn : ‖x‖ = r ^ 4 := by
    rw [show x = EuclideanSpace.single 0 (r ^ 4) from rfl, EuclideanSpace.norm_single,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hx : x ∈ Metric.ball (0 : E) (1 / 2) := by
    rw [mem_ball_zero_iff, hn]
    exact (pow_le_pow_left₀ hr.le hrle 4).trans_lt (by norm_num)
  have h0 : (0 : E) ∈ Metric.ball (0 : E) (1 / 2) := Metric.mem_ball_self (by norm_num)
  have hineq := hh (fun _ => 0) x hx 0 h0
  have hg : g x = r ^ 2 := by
    change Real.sqrt ((EuclideanSpace.single 0 (r ^ 4) : E) 0) = _
    rw [EuclideanSpace.single_apply, if_pos rfl, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact Real.sqrt_sq (by positivity)
  have hpow : (r ^ 4) ^ (3 / 4 : ℝ) = r ^ 3 := by
    rw [← Real.rpow_natCast_mul hr.le 4]
    norm_num
  have gz : g (0 : E) = 0 := by simp [g]
  simp only [tensor, if_true, gz, sub_zero, hn, hpow] at hineq
  rw [hg, abs_of_nonneg (by positivity)] at hineq
  have hhpos : 0 < r ^ 2 * (1 - H * r) := mul_pos (by positivity) (sub_pos.mpr hmul)
  nlinarith

end Counter655

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133655.main) := by
  intro h
  open Counter655 in
  have he := h 1 (by norm_num) (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    L ell N localN (fun _ => 1 / 2) u
  apply Counter655.notHolder
  apply he
  · refine ⟨1 / 2, 0, by norm_num, by norm_num, ?_, ?_⟩
    · intros
      norm_num
    · intros
      simp
  · exact Counter655.uHolder
  · simpa only [Counter655.jetN] using Counter655.holdShift
  · rw [show Counter655.L.apply Counter655.u = Counter655.g from funext Counter655.applyL]
    exact Counter655.holdG
  · intro x hx
    rw [Counter655.applyL, Counter655.jetN]
    ring
  · rw [show Counter655.L.apply Counter655.u = Counter655.g from funext Counter655.applyL]
    simpa only [Counter655.jetN] using Counter655.normLt
