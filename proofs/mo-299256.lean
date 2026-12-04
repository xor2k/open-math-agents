import OMAStatements.S_mo_299256
open OMA.S_mo_299256
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable def mc (k n : ℕ) : ℝ :=
  (-1 : ℝ)^n / ((n.factorial : ℝ) * ((n+k).factorial : ℝ))

noncomputable def mf (k : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, mc k n * x^n

lemma mc_shift (k n : ℕ) : mc k (n+1) * (n+1 : ℕ) = -mc (k+1) n := by
  unfold mc
  rw [Nat.factorial_succ]
  push_cast
  rw [show n + 1 + k = n + (k+1) by omega, pow_succ]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

lemma mc_bound (k n : ℕ) (x R : ℝ) (h : |x| ≤ R) :
    ‖mc k n * x^n‖ ≤ R^n / n.factorial := by
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hk : (1 : ℝ) ≤ (n+k).factorial := by exact_mod_cast Nat.factorial_pos (n+k)
  have hr : 0 ≤ R := (abs_nonneg x).trans h
  simp only [mc, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, abs_of_nonneg (show (0 : ℝ) ≤ n.factorial by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ (n+k).factorial by positivity)]
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)).trans
  exact div_le_div_of_nonneg_left (by positivity) hn (by nlinarith)

lemma mf_sum (k : ℕ) (x : ℝ) : Summable (fun n => mc k n * x^n) :=
  (Real.summable_pow_div_factorial |x|).of_norm_bounded (fun n => mc_bound k n x |x| le_rfl)

noncomputable def md (k n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | n+1 => -(mc (k+1) n * x^n)

lemma mf_deriv (k : ℕ) (x : ℝ) : HasDerivAt (mf k) (-mf (k+1) x) x := by
  let R := |x| + 1
  let D := Ioo (-R) R
  let U : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | j+1 => R^j / j.factorial
  have hU : Summable U := by
    apply (summable_nat_add_iff 1).mp
    exact Real.summable_pow_div_factorial R
  have hd (n : ℕ) (y : ℝ) : HasDerivAt (fun z => mc k n * z^n) (md k n y) y := by
    cases n with
    | zero => simpa [md] using hasDerivAt_const y (mc k 0)
    | succ n =>
      have he : md k (n+1) y = mc k (n+1) * ((n+1 : ℕ) * y^n) := by
        change -(mc (k+1) n * y^n) = _
        rw [← neg_mul, ← mc_shift k n]
        ring
      rw [he]
      exact (hasDerivAt_pow (n+1) y).const_mul (mc k (n+1))
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ D) : ‖md k n y‖ ≤ U n := by
    have hh : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    cases n with
    | zero => simp [md, U]
    | succ n => simpa [md, U] using mc_bound (k+1) n y R hh
  have h0 : (0 : ℝ) ∈ D := by
    dsimp [D, R]
    constructor <;> linarith [abs_nonneg x]
  have hx : x ∈ D := by
    dsimp [D, R]
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have H := hasDerivAt_tsum_of_isPreconnected hU (isOpen_Ioo : IsOpen D)
    (convex_Ioo _ _).isPreconnected (fun n y _ => hd n y) hb h0 (mf_sum k 0) hx
  have hs : Summable (fun n => md k n x) := hU.of_norm_bounded (fun n => hb n x hx)
  rw [hs.tsum_eq_zero_add] at H
  simp only [md, zero_add, tsum_neg] at H
  exact H

lemma mf_cont (k : ℕ) : Continuous (mf k) :=
  continuous_iff_continuousAt.mpr fun x => (mf_deriv k x).continuousAt

lemma mf_zero (k : ℕ) : mf k 0 = 1 / k.factorial := by
  unfold mf
  rw [(mf_sum k 0).tsum_eq_zero_add]
  simp [mc]

lemma mf_rec (k : ℕ) (x : ℝ) :
    mf k x = ((k : ℝ)+1) * mf (k+1) x - x * mf (k+2) x := by
  have hh (n : ℕ) : mc k n = ((k : ℝ)+1) * mc (k+1) n + (n : ℝ) * mc (k+1) n := by
    unfold mc
    rw [show n + (k+1) = (n+k)+1 by omega, Nat.factorial_succ]
    push_cast
    have hn : (n : ℝ) + k + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hg (n : ℕ) : (n : ℝ) * mc (k+1) n * x^n =
      match n with
      | 0 => 0
      | j+1 => -(x * (mc (k+2) j * x^j)) := by
    cases n with
    | zero => simp
    | succ n =>
      have h := mc_shift (k+1) n
      push_cast at h ⊢
      change ((n : ℝ)+1) * mc (k+1) (n+1) * x^(n+1) = -(x * (mc (k+2) n * x^n))
      rw [pow_succ, mul_comm ((n : ℝ)+1) (mc (k+1) (n+1)), h]
      ring
  have hs : Summable (fun n : ℕ => (n : ℝ) * mc (k+1) n * x^n) := by
    apply (summable_nat_add_iff 1).mp
    convert ((mf_sum (k+2) x).mul_left x).neg using 1
    funext n
    exact hg (n+1)
  unfold mf
  calc
    _ = ∑' n : ℕ, (((k : ℝ)+1) * (mc (k+1) n * x^n) +
        (n : ℝ) * mc (k+1) n * x^n) := by
          congr 1
          funext n
          rw [hh]
          ring
    _ = _ := by
      rw [((mf_sum (k+1) x).mul_left ((k : ℝ)+1)).tsum_add hs, tsum_mul_left, hs.tsum_eq_zero_add]
      simp only [hg, zero_add, tsum_neg, tsum_mul_left, sub_eq_add_neg]
noncomputable def mu (k : ℕ) (a r : ℝ) : ℝ := r^k * mf k (a*r^2)

noncomputable def mv (k : ℕ) (a r : ℝ) : ℝ :=
  (k : ℝ)*r^(k-1)*mf k (a*r^2) - 2*a*mu (k+1) a r

noncomputable def mp (k : ℕ) (a r : ℝ) : ℝ :=
  (k : ℝ)*mu k a r - 2*a*r*mu (k+1) a r

lemma mu_deriv (k : ℕ) (a r : ℝ) : HasDerivAt (mu k a) (mv k a r) r := by
  have H := (hasDerivAt_pow k r).mul
    ((mf_deriv k (a*r^2)).comp r ((hasDerivAt_pow 2 r).const_mul a))
  refine H.congr_deriv ?_
  simp only [mv, mu, Function.comp_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, pow_succ]
  ring

lemma mu_cont (k : ℕ) (a : ℝ) : Continuous (mu k a) :=
  continuous_iff_continuousAt.mpr fun x => (mu_deriv k a x).continuousAt

lemma mp_cont (k : ℕ) (a : ℝ) : Continuous (mp k a) := by
  unfold mp
  exact (continuous_const.mul (mu_cont _ _)).sub
    ((continuous_const.mul continuous_id).mul (mu_cont _ _))

lemma mp_eq (k : ℕ) (a r : ℝ) : mp k a r = r * mv k a r := by
  cases k with
  | zero => simp [mp, mv]; ring
  | succ k =>
    simp only [mp, mv, mu, Nat.succ_sub_one, pow_succ]
    ring

lemma mp_deriv (k : ℕ) (a r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (mp k a) (((k : ℝ)^2 - 4*a*r^2) * mu k a r / r) r := by
  have H := ((mu_deriv k a r).const_mul (k : ℝ)).sub
    (((hasDerivAt_id r).const_mul (2*a)).mul (mu_deriv (k+1) a r))
  refine H.congr_deriv ?_
  symm
  change _ = (k : ℝ) * mv k a r -
    (2*a*1*mu (k+1) a r + 2*a*r*mv (k+1) a r)
  apply (div_eq_iff hr).2
  have h (j : ℕ) := mp_eq j a r
  have hrec : r * mu k a r = ((k : ℝ)+1)*mu (k+1) a r - a*r*mu (k+2) a r := by
    unfold mu
    rw [mf_rec k (a*r^2)]
    simp only [pow_succ]
    ring
  have h1 := h k
  have h2 := h (k+1)
  unfold mp at h1 h2
  push_cast at h2
  linear_combination (k : ℝ)*h1 - (2*a*r)*h2 - (4*a*r)*hrec
  
lemma bessel_mu (k : ℕ) (l : ℝ) :
    (fun r : ℝ => besselJNat k (l*r)) =
      fun r : ℝ => (l/2)^k * mu k ((l/2)^2) r := by
  funext r
  unfold besselJNat mu mf
  rw [← mul_assoc, ← mul_pow, ← tsum_mul_left]
  congr 1
  funext n
  rw [show (l*r/2) = l/2*r by ring, pow_add, pow_mul, mul_pow (l/2) r 2, ← mul_pow]
  unfold mc
  ring
lemma tail_anti (f d : ℝ → ℝ) (c : ℝ) (hc : ContinuousOn f (Ici c))
    (hd : ∀ x > c, HasDerivAt f (d x) x) (hs : ∀ x > c, d x ≤ 0) :
    AntitoneOn f (Ici c) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici c) hc
  · rw [interior_Ici]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun x hx => (hd x hx).deriv ▸ hs x hx

lemma no_pos_tail (k : ℕ) (A : ℝ) (hA : (k : ℝ)+1 < A) (f p : ℝ → ℝ)
    (hf : Continuous f) (hp : Continuous p)
    (hfd : ∀ x > 0, HasDerivAt f (p x / x) x)
    (hpd : ∀ x > 0, HasDerivAt p (((k : ℝ)^2-x^2)*f x/x) x)
    (hpos : ∀ x ≥ A, 0 < f x) : False := by
  have hA0 : 0 < A := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs (x : ℝ) (hx : A ≤ x) : ((k : ℝ)^2-x^2)*f x/x ≤ -f x := by
    have hx0 : 0 < x := hA0.trans_le hx
    apply (div_le_iff₀ hx0).2
    have hk : (k : ℝ)+1 ≤ x := hA.le.trans hx
    have hh : (k : ℝ)^2-x^2 ≤ -x := by
      nlinarith [mul_nonneg (show 0 ≤ x-(k : ℝ)-1 by linarith)
        (show 0 ≤ x+(k : ℝ) by positivity)]
    simpa [neg_mul, mul_comm] using mul_le_mul_of_nonneg_right hh (hpos x hx).le
  have ha := tail_anti p _ A hp.continuousOn
    (fun x hx => hpd x (hA0.trans hx))
    (fun x hx => (hs x hx.le).trans (neg_nonpos.mpr (hpos x hx.le).le))
  have hpn (c : ℝ) (hc : A ≤ c) : 0 ≤ p c := by
    by_contra! hn
    have hc0 := hA0.trans_le hc
    have H := tail_anti (fun x => f x - p c * Real.log x)
      (fun x => p x / x - p c * x⁻¹) c
      (hf.continuousOn.sub (continuousOn_const.mul
        (Real.continuousOn_log.mono (fun x hx => (hc0.trans_le (show c ≤ x from hx)).ne'))))
      (fun x hx => (hfd x (hc0.trans hx)).sub
        ((Real.hasDerivAt_log (hc0.trans hx).ne').const_mul (p c)))
      (fun x hx => by
        rw [← div_eq_mul_inv, ← sub_div]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (ha hc (hc.trans hx.le) hx.le)) (hc0.trans hx).le)
    let B := (f c + 1) / (-p c)
    have hB : 0 ≤ B := div_nonneg (by linarith [hpos c hc]) (by linarith)
    let x := c * Real.exp B
    have hx : c ≤ x := by
      have hh := Real.one_le_exp_iff.mpr hB
      dsimp [x]
      nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hh)]
    have hh := H (show c ∈ Ici c from mem_Ici.mpr le_rfl) (show x ∈ Ici c from hx) hx
    have hlog : Real.log x = Real.log c + B := by
      dsimp [x]
      rw [Real.log_mul hc0.ne' (Real.exp_ne_zero _), Real.log_exp]
    dsimp only at hh
    rw [hlog] at hh
    have hBe : p c * B = -(f c + 1) := by
      dsimp [B]
      field_simp [hn.ne]
    nlinarith [hpos x (hc.trans hx)]
  have hm : MonotoneOn f (Ici A) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici A) hf.continuousOn
    · rw [interior_Ici]
      exact fun x hx => (hfd x (hA0.trans hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hfd x (hA0.trans hx)).deriv]
      exact div_nonneg (hpn x hx.le) (hA0.trans hx).le
  have ha2 := tail_anti (fun x => p x + f A*x)
    (fun x => ((k : ℝ)^2-x^2)*f x/x + f A) A
    (hp.add (continuous_const.mul continuous_id)).continuousOn
    (fun x hx => by
      simpa using (hpd x (hA0.trans hx)).fun_add ((hasDerivAt_id x).const_mul (f A)))
    (fun x hx => by linarith [hs x hx.le, hm (show A ∈ Ici A from mem_Ici.mpr le_rfl) hx.le hx.le])
  let B := (p A+1)/f A
  have hB : 0 ≤ B := div_nonneg (by linarith [hpn A le_rfl]) (hpos A le_rfl).le
  have hx : A ≤ A+B := by linarith
  have hh := ha2 (show A ∈ Ici A from mem_Ici.mpr le_rfl) (show A+B ∈ Ici A from hx) hx
  have hBe : f A * B = p A+1 := by
    dsimp [B]
    field_simp [(hpos A le_rfl).ne']
  dsimp only at hh
  nlinarith [hpn (A+B) hx]

lemma mu_root (k : ℕ) (T : ℝ) :
    ∃ x > max T 0, mu k (1/4) x = 0 := by
  by_contra! H
  let A := max (max T 0) ((k : ℝ)+1) + 1
  have hA : (k : ℝ)+1 < A := by dsimp [A]; linarith [le_max_right (max T 0) ((k : ℝ)+1)]
  have hAT : max T 0 < A := by dsimp [A]; linarith [le_max_left (max T 0) ((k : ℝ)+1)]
  let f := mu k (1/4)
  let p := mp k (1/4)
  have hc : Continuous f := mu_cont _ _
  have hp : Continuous p := mp_cont _ _
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (p x/x) x := by
    dsimp [p, f]
    rw [mp_eq, mul_comm x, mul_div_cancel_right₀ _ hx.ne']
    exact mu_deriv _ _ _
  have hd' (x : ℝ) (hx : 0 < x) :
      HasDerivAt p (((k : ℝ)^2-x^2)*f x/x) x := by
    convert! mp_deriv k (1/4) x hx.ne' using 1 <;> ring
  have hn (x : ℝ) (hx : A ≤ x) : f x ≠ 0 := H x (hAT.trans_le hx)
  have hsign (g : ℝ → ℝ) (hg : Continuous g) (hgA : 0 < g A)
      (hg0 : ∀ x ≥ A, g x ≠ 0) (x : ℝ) (hx : A ≤ x) : 0 < g x := by
    by_contra! h
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hx hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g x) (g A) from ⟨h, hgA.le⟩)
    exact hg0 z hz.1 he
  rcases lt_or_gt_of_ne (hn A le_rfl) with h | h
  · apply no_pos_tail k A hA (-f) (-p) hc.neg hp.neg
    · intro x hx
      simpa only [Pi.neg_apply, neg_div] using (hd x hx).neg
    · intro x hx
      simpa only [Pi.neg_apply, mul_neg, neg_div] using (hd' x hx).neg
    · exact hsign (-f) hc.neg (neg_pos.mpr h) (fun x hx => neg_ne_zero.mpr (hn x hx))
  · exact no_pos_tail k A hA f p hc hp hd hd' (hsign f hc h hn)

lemma mu_scale (k : ℕ) (l : ℝ) :
    (fun r : ℝ => mu k (1/4) (l*r)) =
      fun r : ℝ => l^k * mu k ((l/2)^2) r := by
  funext r
  unfold mu
  rw [mul_pow, mul_assoc]
  congr 2
  ring

lemma mv_scale (k : ℕ) (l : ℝ) (hl : l ≠ 0) :
    mv k (1/4) l = 0 → mv k ((l/2)^2) 1 = 0 := by
  intro h
  have H := (mu_deriv k (1/4) (l*1)).comp 1 ((hasDerivAt_id 1).const_mul l)
  have H' := (mu_deriv k ((l/2)^2) 1).const_mul (l^k)
  change HasDerivAt (fun r : ℝ => mu k (1/4) (l*r)) _ 1 at H
  rw [mu_scale] at H
  have he := H.unique H'
  rw [mul_one, h, zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hl)
noncomputable def mw (k : ℕ) (a b r : ℝ) : ℝ :=
  mu k a r * mp k b r - mp k a r * mu k b r

noncomputable def mg (k : ℕ) (b r : ℝ) : ℝ :=
  r * mu k b r^2 + 2*r^2*mu k b r*mv k b r

lemma mo_mv_cont (k : ℕ) (a : ℝ) : Continuous (mv k a) := by
  unfold mv
  have H := mf_cont k
  have J := mu_cont (k+1) a
  fun_prop

lemma mg_cont (k : ℕ) (a : ℝ) : Continuous (mg k a) := by
  unfold mg
  have H := mu_cont k a
  have J := mo_mv_cont k a
  fun_prop

lemma mw_cont (k : ℕ) (a b : ℝ) : Continuous (mw k a b) := by
  unfold mw
  have A := mu_cont k a
  have B := mu_cont k b
  have C := mp_cont k a
  have D := mp_cont k b
  fun_prop

lemma mw_deriv (k : ℕ) (a b r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (mw k a b) (4*(a-b)*r*mu k a r*mu k b r) r := by
  refine (((mu_deriv k a r).fun_mul (mp_deriv k b r hr)).fun_sub
    ((mp_deriv k a r hr).fun_mul (mu_deriv k b r))).congr_deriv ?_
  rw [mp_eq k a r, mp_eq k b r]
  field_simp
  <;> ring

lemma mg_integral (k : ℕ) (a b : ℝ) (hb : mw k a b 1 = 0) :
    (∫ r in (0 : ℝ)..1, mu k a r^2 * mg k b r) =
      mu k a 1^2 * mu k b 1^2 / 2 := by
  let Q : ℝ → ℝ := fun r => r^2 * mu k a r^2 * mu k b r^2 / 2
  have hQ (r : ℝ) : HasDerivAt Q
      (mu k a r^2 * mg k b r - r * mu k a r * mu k b r * mw k a b r) r := by
    refine ((((hasDerivAt_pow 2 r).fun_mul ((mu_deriv k a r).pow 2)).fun_mul
      ((mu_deriv k b r).pow 2)).div_const 2).congr_deriv ?_
    simp only [Pi.pow_apply]
    unfold mg mw
    rw [mp_eq k a r, mp_eq k b r]
    ring
  let P : ℝ → ℝ := fun r => Q r + mw k a b r^2 / (8*(a-b))
  have hP (r : ℝ) (hr : r ≠ 0) :
      HasDerivAt P (mu k a r^2 * mg k b r) r := by
    refine ((hQ r).fun_add (((mw_deriv k a b r hr).pow 2).div_const _)).congr_deriv ?_
    by_cases h : a = b
    · subst b
      simp [mw, mul_comm]
    · have h' : (8 : ℝ)*(a-b) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h)
      field_simp [h']
      <;> ring
  have Hq : Continuous Q := by
    have H := mu_cont k a
    have J := mu_cont k b
    dsimp [Q]
    fun_prop
  have Hp : Continuous P := Hq.add (((mw_cont k a b).pow 2).div_const _)
  have HI : Continuous (fun r => mu k a r^2 * mg k b r) :=
    ((mu_cont k a).pow 2).mul (mg_cont k b)
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one Hp.continuousOn
    (fun r hr => hP r hr.1.ne') (HI.intervalIntegrable _ _)]
  have hw0 : mw k a b 0 = 0 := by simp [mw, mp_eq]
  simp [P, Q, hb, hw0]

lemma mg_linear_integral (k : ℕ) (a b c d e : ℝ)
    (hb : mw k a b 1 = 0) (hc : mw k a c 1 = 0) :
    (∫ r in (0 : ℝ)..1, mu k a r^2 * (d*mg k b r + e*mg k c r)) =
      mu k a 1^2 * (d*mu k b 1^2 + e*mu k c 1^2) / 2 := by
  have hi (x y : ℝ) : IntervalIntegrable (fun r => x * (mu k a r^2 * mg k y r))
      volume 0 1 :=
    (continuous_const.mul (((mu_cont k a).pow 2).mul (mg_cont k y))).intervalIntegrable _ _
  calc
    _ = ∫ r in (0 : ℝ)..1, (d*(mu k a r^2 * mg k b r) + e*(mu k a r^2 * mg k c r)) := by
      congr 1
      funext r
      ring
    _ = _ := by
      rw [integral_add (hi d b) (hi e c), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        mg_integral k a b hb, mg_integral k a c hc]
      ring
lemma mg_nonzero (k : ℕ) (b c d e : ℝ) (hbc : b ≠ c) (hde : d ≠ 0 ∨ e ≠ 0) :
    ∃ r ∈ Icc (0 : ℝ) 1, d * mg k b r + e * mg k c r ≠ 0 := by
  by_contra! hz
  let L : ℝ → ℝ := fun s => d * mf k (b*s)^2 + e * mf k (c*s)^2
  have LC : Continuous L := by
    have H := mf_cont k
    dsimp [L]
    fun_prop
  let F : ℝ → ℝ := fun r => r*(d*mu k b r^2 + e*mu k c r^2)
  have FC : Continuous F := by
    have H := mu_cont k b
    have J := mu_cont k c
    dsimp [F]
    fun_prop
  have hF (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt F 0 r := by
    have H := (hasDerivAt_id r).fun_mul
      ((((mu_deriv k b r).pow 2).const_mul d).fun_add
        (((mu_deriv k c r).pow 2).const_mul e))
    refine H.congr_deriv ?_
    have h := hz r ⟨hr.1.le, hr.2.le⟩
    unfold mg at h
    simp only [Pi.pow_apply, id_eq]
    apply (mul_left_cancel₀ hr.1.ne')
    linear_combination h
  have hFz (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : F r = 0 := by
    have H := integral_eq_sub_of_hasDerivAt_of_le hr.1.le FC.continuousOn
      (fun x hx => hF x ⟨hx.1, hx.2.trans hr.2⟩)
      ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).intervalIntegrable 0 r)
    simpa [F] using H.symm
  have hL : EqOn L (fun _ => 0) (Ioo (0 : ℝ) 1) := by
    intro s hs
    have hsq := Real.sq_sqrt hs.1.le
    have hpos := Real.sqrt_pos.2 hs.1
    have hlt : Real.sqrt s < 1 := by nlinarith [hs.2]
    have h := hFz (Real.sqrt s) ⟨hpos, hlt⟩
    change Real.sqrt s * (d*mu k b (Real.sqrt s)^2 + e*mu k c (Real.sqrt s)^2) = 0 at h
    unfold mu at h
    rw [hsq] at h
    have hh : Real.sqrt s * ((Real.sqrt s)^k)^2 * L s = 0 := by
      change _ * _ * (d * mf k (b*s)^2 + e * mf k (c*s)^2) = 0
      simp only [mul_pow] at h
      linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  have hL' := hL.closure LC continuous_const
  rw [closure_Ioo zero_ne_one] at hL'
  have h0 := hL' (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hd (a : ℝ) :
      HasDerivAt (fun s => mf k (a*s)^2) (2 * mf k 0 * (-mf (k+1) 0 * a)) 0 := by
    have H := ((mf_deriv k (a*0)).comp 0 ((hasDerivAt_id 0).const_mul a)).pow 2
    change HasDerivAt (fun s => mf k (a*s)^2) _ 0 at H
    simpa only [Function.comp_apply, Pi.pow_apply, id_eq, mul_zero, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one] using H
  have Hd := ((hd b).const_mul d).fun_add ((hd c).const_mul e)
  have H0 : HasDerivWithinAt L 0 (Icc 0 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun x hx => hL' hx) h0
  have hdi := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  have h1 := Hd.hasDerivWithinAt.derivWithin hdi
  have h2 := H0.derivWithin hdi
  change derivWithin L (Icc 0 1) 0 = _ at h1
  rw [h2] at h1
  have hm (j : ℕ) : 0 < mf j 0 := by rw [mf_zero]; positivity
  have hh0 : d + e = 0 := by
    change d * mf k (b*0)^2 + e * mf k (c*0)^2 = 0 at h0
    simp only [mul_zero] at h0
    have h : (d+e) * mf k 0^2 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (hm k).ne')
  have hh1 : 0 = d*b + e*c := by
    have h : (2 * mf k 0 * mf (k+1) 0) * (d*b + e*c) = 0 := by
      linear_combination h1
    exact ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (hm k).ne') (hm (k+1)).ne')).symm
  have hh : d * (b-c) = 0 := by linear_combination -hh1 - c*hh0
  have hd0 := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hbc)
  exact hde.elim (fun h => h hd0) (fun h => h (by linarith))

lemma mg_single_nonzero (k : ℕ) (b : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, mg k b r ≠ 0 := by
  simpa using mg_nonzero k b (b+1) 1 0 (by linarith) (Or.inl one_ne_zero)
lemma mo_roots (k : ℕ) :
    (∃ b : ℝ, mu k b 1 = 0) ∧
      (∃ b c : ℝ, b ≠ c ∧ mv k b 1 = 0 ∧ mv k c 1 = 0) := by
  obtain ⟨x, hx, hx0⟩ := mu_root k 0
  obtain ⟨y, hy, hy0⟩ := mu_root k x
  obtain ⟨z, hz, hz0⟩ := mu_root k y
  have hx' : 0 < x := by simpa using hx
  have hxy := (le_max_left x 0).trans_lt hy
  have hyz := (le_max_left y 0).trans_lt hz
  obtain ⟨s, hs, hs0⟩ := exists_deriv_eq_zero hxy (mu_cont k (1/4)).continuousOn
    (hx0.trans hy0.symm)
  obtain ⟨t, ht, ht0⟩ := exists_deriv_eq_zero hyz (mu_cont k (1/4)).continuousOn
    (hy0.trans hz0.symm)
  rw [(mu_deriv k (1/4) s).deriv] at hs0
  rw [(mu_deriv k (1/4) t).deriv] at ht0
  have hs' := hx'.trans hs.1
  have hst := hs.2.trans ht.1
  have ht' := hs'.trans hst
  refine ⟨⟨(x/2)^2, ?_⟩, ⟨(s/2)^2, (t/2)^2, ?_,
    mv_scale k s hs'.ne' hs0, mv_scale k t ht'.ne' ht0⟩⟩
  · have H := congrFun (mu_scale k x) 1
    simp only [mul_one] at H
    exact (mul_eq_zero.mp (H.symm.trans hx0)).resolve_left (pow_ne_zero _ hx'.ne')
  · exact ne_of_lt (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))

lemma mo_amplitude (k : ℤ) :
    ∃ (j : ℕ) (A : ℝ → ℝ), ∀ l : ℝ,
      (fun r : ℝ => besselJ k (l*r)) = fun r => A l * mu j ((l/2)^2) r := by
  by_cases hk : 0 ≤ k
  · refine ⟨k.toNat, fun l => (l/2)^k.toNat, fun l => ?_⟩
    simpa [besselJ, hk] using bessel_mu k.toNat l
  · refine ⟨k.natAbs, fun l => (-1 : ℝ)^k.natAbs * (l/2)^k.natAbs, fun l => ?_⟩
    funext r
    simp only [besselJ, if_neg hk]
    rw [congrFun (bessel_mu k.natAbs l) r, mul_assoc]

lemma mo_transfer (k : ℤ) (j : ℕ) (A : ℝ → ℝ)
    (H : ∀ l : ℝ, (fun r : ℝ => besselJ k (l*r)) =
      fun r => A l * mu j ((l/2)^2) r)
    (g : ℝ → ℝ) (l : ℝ)
    (hi : A l ≠ 0 → (∫ r in (0 : ℝ)..1, mu j ((l/2)^2) r^2 * g r) = 0) :
    (∫ r in (0 : ℝ)..1, besselJ k (l*r)^2 * g r) = 0 := by
  simp_rw [congrFun (H l), mul_pow, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  by_cases ha : A l = 0
  · simp [ha]
  · rw [hi ha, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_299256.main := by
  intro k
  obtain ⟨j, A, H⟩ := mo_amplitude k
  obtain ⟨⟨q, hq⟩, ⟨b, c, hbc, hb, hc⟩⟩ := mo_roots j
  have hs : ∃ d e : ℝ, (d ≠ 0 ∨ e ≠ 0) ∧
      d*mu j b 1^2 + e*mu j c 1^2 = 0 := by
    by_cases h : mu j b 1 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨mu j c 1^2, -mu j b 1^2, Or.inr (neg_ne_zero.mpr (pow_ne_zero _ h)), by ring⟩
  obtain ⟨d, e, hde, hsum⟩ := hs
  constructor
  · refine ⟨fun r => d*mg j b r + e*mg j c r, ?_, mg_nonzero j b c d e hbc hde, ?_⟩
    · exact ((continuous_const.mul (mg_cont j b)).add
        (continuous_const.mul (mg_cont j c))).continuousOn
    · intro l hl
      apply mo_transfer k j A H
      intro ha
      rw [H l, ((mu_deriv j ((l/2)^2) 1).const_mul (A l)).deriv] at hl
      have hh := (mul_eq_zero.mp hl).resolve_left ha
      have hW (p : ℝ) (hp : mv j p 1 = 0) : mw j ((l/2)^2) p 1 = 0 := by
        simp [mw, mp_eq, hh, hp]
      rw [mg_linear_integral j ((l/2)^2) b c d e (hW b hb) (hW c hc), hsum]
      ring
  · refine ⟨mg j q, (mg_cont j q).continuousOn, mg_single_nonzero j q, ?_⟩
    intro l hl
    apply mo_transfer k j A H
    intro ha
    have hh := congrFun (H l) 1
    rw [mul_one, hl] at hh
    have hz := (mul_eq_zero.mp hh.symm).resolve_left ha
    have hw : mw j ((l/2)^2) q 1 = 0 := by simp [mw, hz, hq]
    rw [mg_integral j ((l/2)^2) q hw]
    simp [hq]
