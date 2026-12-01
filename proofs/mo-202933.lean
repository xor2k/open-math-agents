import OMAStatements.S_mo_202933
import Mathlib

namespace OMA.P202933

open S_mo_202933
open scoped BigOperators

private noncomputable def moment {n : ℕ} (w : Vec n) (p : ℝ) (f : Vec n) : ℝ :=
  ∑ i, w i * |f i| ^ p

private theorem moment_nonneg {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (f : Vec n) : 0 ≤ moment w p f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem lp_nonneg {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (f : Vec n) : 0 ≤ lp n w p f :=
  Real.rpow_nonneg (moment_nonneg hw p f) _

private theorem zero_mem_ball {n : ℕ} (w : Vec n) {p : ℝ} (hp : 0 < p) :
    ball n w p (fun _ => 0) := by
  simp [ball, avg, S_mo_202933.lp, Real.zero_rpow hp.ne',
    Real.zero_rpow (inv_ne_zero hp.ne')]

private theorem avg_scale {n : ℕ} (w f : Vec n) (a : ℝ) :
    avg n w (fun i => a * f i) = a * avg n w f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem lp_scale {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : 0 < p) (a : ℝ) (f : Vec n) :
    lp n w p (fun i => a * f i) = |a| * lp n w p f := by
  have h : moment w p (fun i => a * f i) = |a| ^ p * moment w p f := by
    unfold moment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  change moment w p (fun i => a * f i) ^ (1 / p) = |a| * moment w p f ^ (1 / p)
  rw [h, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (moment_nonneg hw p f),
    ← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem weighted_holder {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {p q : ℝ} (hpq : p.HolderConjugate q) (f g : Vec n) :
    avg n w (fun i => f i * g i) ≤ lp n w p f * lp n w q g := by
  have hprod (i : Fin n) :
      (w i ^ (1 / p) * f i) * (w i ^ (1 / q) * g i) = w i * (f i * g i) := by
    calc
      _ = (w i ^ (1 / p) * w i ^ (1 / q)) * (f i * g i) := by ring
      _ = _ := by
        rw [← Real.rpow_add' (hw i) (by simpa only [one_div, hpq.inv_add_inv_eq_one]
          using (one_ne_zero : (1 : ℝ) ≠ 0)), one_div, one_div, hpq.inv_add_inv_eq_one,
          Real.rpow_one]
  have hpower {r : ℝ} (hr : 0 < r) (u : Vec n) (i : Fin n) :
      |w i ^ (1 / r) * u i| ^ r = w i * |u i| ^ r := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw i) _),
      Real.mul_rpow (Real.rpow_nonneg (hw i) _) (abs_nonneg _), ← Real.rpow_mul (hw i),
      one_div_mul_cancel hr.ne', Real.rpow_one]
  change avg n w (fun i => f i * g i) ≤ moment w p f ^ (1 / p) * moment w q g ^ (1 / q)
  simpa only [hprod, hpower hpq.pos, hpower hpq.symm.pos, avg, moment] using
    Real.inner_le_Lp_mul_Lq Finset.univ (fun i => w i ^ (1 / p) * f i)
      (fun i => w i ^ (1 / q) * g i) hpq

private theorem col_mul_cond {n m : ℕ} {P : Joint n m} (hc : ∀ j, 0 < col n m P j)
    (f : Vec n) (j : Fin m) :
    col n m P j * cond n m P f j = ∑ i, P i j * f i := by
  rw [S_mo_202933.cond, mul_div_cancel₀ _ (hc j).ne']

private theorem avg_cond {n m : ℕ} {P : Joint n m} (hc : ∀ j, 0 < col n m P j)
    (f : Vec n) : avg m (col n m P) (cond n m P f) = avg n (row n m P) f := by
  unfold avg
  simp only [col_mul_cond hc]
  rw [Finset.sum_comm]
  simp only [row, Finset.sum_mul]

private theorem bilinear_eq_avg_cond {n m : ℕ} {P : Joint n m}
    (hc : ∀ j, 0 < col n m P j) (f : Vec n) (g : Vec m) :
    bilinear n m P f g = avg m (col n m P) (fun j => cond n m P f j * g j) := by
  unfold bilinear avg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, col_mul_cond hc, Finset.sum_mul]

/-- Jensen's inequality for the conditional weights, using the finite weighted-sum
argument of `arxiv-2206.15277`. -/
private theorem lp_cond_le {n m : ℕ} {P : Joint n m} (hP : ∀ i j, 0 ≤ P i j)
    (hc : ∀ j, 0 < col n m P j) {p : ℝ} (hp : 1 ≤ p) (f : Vec n) :
    lp m (col n m P) p (cond n m P f) ≤ lp n (row n m P) p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  apply Real.rpow_le_rpow (moment_nonneg (fun j => (hc j).le) p _) _ (by positivity)
  change moment (col n m P) p (cond n m P f) ≤ moment (row n m P) p f
  unfold moment
  calc
    _ ≤ ∑ j, ∑ i, P i j * |f i| ^ p := by
      refine Finset.sum_le_sum fun j _ => ?_
      let a : Vec n := fun i => P i j / col n m P j
      have ha (i : Fin n) : 0 ≤ a i := div_nonneg (hP i j) (hc j).le
      have hsum : ∑ i, a i = 1 := by
        change (∑ i, P i j / col n m P j) = 1
        rw [← Finset.sum_div]
        exact div_self (hc j).ne'
      have hcond : cond n m P f j = ∑ i, a i * f i := by
        rw [S_mo_202933.cond, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [a]
        ring
      have habs : |cond n m P f j| ≤ ∑ i, a i * |f i| := by
        rw [hcond]
        simpa only [abs_mul, abs_of_nonneg (ha _)] using
          (Finset.abs_sum_le_sum_abs (fun i => a i * f i) Finset.univ)
      have hjensen := (convexOn_rpow hp).map_sum_le (t := Finset.univ)
        (w := a) (p := fun i => |f i|) (fun i _ => ha i) hsum
        (fun i _ => Set.mem_Ici.mpr (abs_nonneg (f i)))
      simp only [smul_eq_mul] at hjensen
      calc
        _ ≤ col n m P j * ∑ i, a i * |f i| ^ p :=
          mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (abs_nonneg _) habs hp0.le).trans hjensen) (hc j).le
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, show col n m P j * a i = P i j from
            mul_div_cancel₀ _ (hc j).ne']
    _ = _ := by rw [Finset.sum_comm]; simp only [row, Finset.sum_mul]

private theorem avg_sub_const_pairing {n : ℕ} (w h g : Vec n) (c : ℝ)
    (hg : avg n w g = 0) :
    avg n w (fun i => (h i - c) * g i) = avg n w (fun i => h i * g i) := by
  calc
    _ = avg n w (fun i => h i * g i) - avg n w (fun i => c * g i) := by
      simp only [avg, sub_mul, mul_sub, Finset.sum_sub_distrib]
    _ = _ := by rw [avg_scale, hg, mul_zero, sub_zero]

private theorem distConst_le_lp {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (h : Vec n) (c : ℝ) :
    distConst n w p h ≤ lp n w p (fun i => h i - c) := by
  unfold distConst
  refine csInf_le ⟨0, ?_⟩ ⟨c, rfl⟩
  rintro _ ⟨t, rfl⟩
  exact lp_nonneg hw p _

private theorem avg_le_distConst {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {p q : ℝ} (hpq : p.HolderConjugate q) (h g : Vec n) (hg : ball n w q g) :
    avg n w (fun i => h i * g i) ≤ distConst n w p h := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  rw [← avg_sub_const_pairing w h g c hg.1]
  calc
    _ ≤ lp n w p (fun i => h i - c) * lp n w q g := weighted_holder hw hpq _ _
    _ ≤ _ := mul_le_of_le_one_right (lp_nonneg hw p _) hg.2

private noncomputable def dualPower (p x : ℝ) : ℝ := |x| ^ (p - 2) * x

private theorem abs_dualPower {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |dualPower p x| = |x| ^ (p - 1) := by
  rw [dualPower, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_add_one' (abs_nonneg _) (ne_of_gt (by linarith : 0 < p - 2 + 1))]
  congr 1
  ring

private theorem mul_dualPower {p : ℝ} (hp : 1 < p) (x : ℝ) :
    x * dualPower p x = |x| ^ p := by
  calc
    _ = |x| ^ (p - 2) * |x| ^ (2 : ℕ) := by rw [dualPower, sq_abs]; ring
    _ = _ := by
      rw [← Real.rpow_two, ← Real.rpow_add' (abs_nonneg _)
        (ne_of_gt (by linarith : 0 < p - 2 + 2)), sub_add_cancel]

private theorem dualPower_two (x : ℝ) : dualPower 2 x = x := by
  simp [dualPower]

private theorem exists_norming_vector {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {p q : ℝ} (hpq : p.HolderConjugate q) (h : Vec n)
    (hcenter : avg n w (fun i => dualPower p (h i)) = 0) :
    ∃ g, ball n w q g ∧ avg n w (fun i => h i * g i) = lp n w p h := by
  let d : Vec n := fun i => dualPower p (h i)
  let A := moment w p h
  have hA : 0 ≤ A := moment_nonneg hw p h
  have hqA : moment w q d = A := by
    unfold A d moment
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_dualPower hpq.lt, ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
  have hpair : avg n w (fun i => h i * d i) = A := by
    unfold A d avg moment
    exact Finset.sum_congr rfl fun i _ => by simp only [mul_dualPower hpq.lt]
  by_cases hA0 : A = 0
  · refine ⟨fun _ => 0, zero_mem_ball w hpq.symm.pos, ?_⟩
    change avg n w (fun i => h i * 0) = A ^ (1 / p)
    simp [avg, hA0, Real.zero_rpow (inv_ne_zero hpq.pos.ne')]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  let B := A ^ (1 / q)
  have hB : 0 < B := Real.rpow_pos_of_pos hApos _
  have hlp : lp n w q d = B := congrArg (fun t : ℝ => t ^ (1 / q)) hqA
  refine ⟨fun i => B⁻¹ * d i, ⟨?_, ?_⟩, ?_⟩
  · rw [avg_scale]
    exact mul_eq_zero_of_right _ hcenter
  · rw [lp_scale hw hpq.symm.pos, hlp, abs_of_pos (inv_pos.mpr hB), inv_mul_cancel₀ hB.ne']
  · have hab : A ^ (1 / p) * B = A := by
      dsimp only [B]
      rw [← Real.rpow_add hApos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    calc
      _ = avg n w (fun i => B⁻¹ * (h i * d i)) :=
        congrArg (avg n w) (funext fun i => by ring)
      _ = B⁻¹ * A := by rw [avg_scale, hpair]
      _ = B⁻¹ * (A ^ (1 / p) * B) := congrArg (B⁻¹ * ·) hab.symm
      _ = lp n w p h := by rw [mul_left_comm, inv_mul_cancel₀ hB.ne', mul_one]; rfl

/-- Moving any constant outside `[-M, M]` to the nearest endpoint decreases every distance,
where `M` bounds the absolute values of all coordinates. -/
private theorem exists_min_moment {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : 0 < p) (h : Vec n) :
    ∃ c, IsMinOn (fun t => moment w p (fun i => h i - t)) Set.univ c := by
  let M := ∑ i, |h i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg (h i)
  have hbound (i : Fin n) : -M ≤ h i ∧ h i ≤ M :=
    abs_le.mp (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i))
  let F : ℝ → ℝ := fun t => moment w p (fun i => h i - t)
  have hcont : Continuous F := by
    unfold F moment
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_const.sub continuous_id).abs.rpow_const (fun _ => Or.inr hp.le))
  have hinterval : -M ≤ M := by linarith
  obtain ⟨c, _, hc⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hinterval) hcont.continuousOn
  refine ⟨c, ?_⟩
  intro t _
  have hcompare (s : ℝ) (hst : ∀ i, |h i - s| ≤ |h i - t|) : F s ≤ F t :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hst i) hp.le) (hw i)
  rcases le_or_gt (-M) t with hleft | hleft
  · rcases le_or_gt t M with hright | hright
    · exact hc ⟨hleft, hright⟩
    · refine (hc (show M ∈ Set.Icc (-M) M from ⟨hinterval, le_rfl⟩)).trans (hcompare M ?_)
      intro i
      rw [abs_of_nonpos (sub_nonpos.mpr (hbound i).2),
        abs_of_nonpos (sub_nonpos.mpr ((hbound i).2.trans hright.le))]
      linarith
  · refine (hc (show -M ∈ Set.Icc (-M) M from ⟨le_rfl, hinterval⟩)).trans (hcompare (-M) ?_)
    intro i
    rw [abs_of_nonneg (sub_nonneg.mpr (hbound i).1),
      abs_of_nonneg (sub_nonneg.mpr (hleft.le.trans (hbound i).1))]
    exact sub_le_sub_left hleft.le _

/-- The derivative at a minimizing shift gives a centered norming vector. -/
private theorem exists_pairing_eq_distConst {n : ℕ} {w : Vec n} (hw : ∀ i, 0 ≤ w i)
    {p q : ℝ} (hpq : p.HolderConjugate q) (h : Vec n) :
    ∃ g, ball n w q g ∧ avg n w (fun i => h i * g i) = distConst n w p h := by
  obtain ⟨c, hc⟩ := exists_min_moment hw hpq.pos h
  let u : Vec n := fun i => h i - c
  have hderiv : HasDerivAt (fun t => moment w p (fun i => h i - t))
      (-p * avg n w (fun i => dualPower p (u i))) c := by
    unfold moment avg
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    have hsub : HasDerivAt (fun t : ℝ => h i - t) (-1) c :=
      (hasDerivAt_id c).const_sub (h i)
    refine (((hasDerivAt_abs_rpow (h i - c) hpq.lt).comp c hsub).const_mul (w i)).congr_deriv ?_
    change w i * (p * |h i - c| ^ (p - 2) * (h i - c) * (-1)) =
      -p * (w i * (|h i - c| ^ (p - 2) * (h i - c)))
    ring
  have hcenter := (mul_eq_zero.mp ((hc.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hderiv))
    |>.resolve_left (neg_ne_zero.mpr hpq.pos.ne')
  have hdist : distConst n w p h = lp n w p u := by
    apply le_antisymm (distConst_le_lp hw p h c)
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    exact Real.rpow_le_rpow (moment_nonneg hw p u) (hc (Set.mem_univ t)) hpq.one_div_pos.le
  obtain ⟨g, hg, hpair⟩ := exists_norming_vector hw hpq u hcenter
  exact ⟨g, hg, (avg_sub_const_pairing w h g c hg.1).symm.trans (hpair.trans hdist.symm)⟩

private theorem correlation_bounds {n m : ℕ} {P : Joint n m} (hP : ∀ i j, 0 ≤ P i j)
    (hc : ∀ j, 0 < col n m P j) {p q : ℝ} (hpq : p.HolderConjugate q) :
    rho n m P p q = quotientNorm n m P p ∧
    0 ≤ rho n m P p q ∧ rho n m P p q ≤ opNorm n m P p ∧ opNorm n m P p ≤ 1 ∧
    (p = 2 → rho n m P p q = opNorm n m P p) := by
  let R : Set ℝ := {v | ∃ f g, ball n (row n m P) p f ∧
    ball m (col n m P) q g ∧ v = bilinear n m P f g}
  let Q : Set ℝ := {v | ∃ f, ball n (row n m P) p f ∧
    v = distConst m (col n m P) p (cond n m P f)}
  let O : Set ℝ := {v | ∃ f, ball n (row n m P) p f ∧
    v = lp m (col n m P) p (cond n m P f)}
  change sSup R = sSup Q ∧ 0 ≤ sSup R ∧ sSup R ≤ sSup O ∧ sSup O ≤ 1 ∧
    (p = 2 → sSup R = sSup O)
  have hw (j : Fin m) : 0 ≤ col n m P j := (hc j).le
  have hzero := zero_mem_ball (row n m P) hpq.pos
  have hR0 : 0 ∈ R :=
    ⟨fun _ => 0, fun _ => 0, hzero, zero_mem_ball (col n m P) hpq.symm.pos, by simp [bilinear]⟩
  have hQne : Q.Nonempty := ⟨_, fun _ => 0, hzero, rfl⟩
  have hOne : O.Nonempty := ⟨_, fun _ => 0, hzero, rfl⟩
  have hO1 : ∀ v ∈ O, v ≤ 1 := by
    rintro _ ⟨f, hf, rfl⟩
    exact (lp_cond_le hP hc hpq.lt.le f).trans hf.2
  have hObdd : BddAbove O := ⟨1, hO1⟩
  have hQO : ∀ v ∈ Q, v ≤ sSup O := by
    rintro _ ⟨f, hf, rfl⟩
    have hdist := distConst_le_lp hw p (cond n m P f) 0
    simp only [sub_zero] at hdist
    exact hdist.trans (le_csSup hObdd ⟨f, hf, rfl⟩)
  have hRQ : ∀ v ∈ R, v ≤ sSup Q := by
    rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [bilinear_eq_avg_cond hc]
    exact (avg_le_distConst hw hpq _ g hg).trans (le_csSup ⟨_, hQO⟩ ⟨f, hf, rfl⟩)
  have hRbdd : BddAbove R := ⟨_, hRQ⟩
  have hEq : sSup R = sSup Q := by
    apply le_antisymm (csSup_le ⟨0, hR0⟩ hRQ) (csSup_le hQne ?_)
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hpair⟩ := exists_pairing_eq_distConst hw hpq (cond n m P f)
    rw [← hpair, ← bilinear_eq_avg_cond hc]
    exact le_csSup hRbdd ⟨f, g, hf, hg, rfl⟩
  have hle : sSup R ≤ sSup O := hEq.le.trans (csSup_le hQne hQO)
  refine ⟨hEq, le_csSup hRbdd hR0, hle, csSup_le hOne hO1, ?_⟩
  intro hp
  apply le_antisymm hle (csSup_le hOne ?_)
  rintro _ ⟨f, hf, rfl⟩
  -- Rényi's witness is the normalized conditional expectation (arXiv:1304.6133, §II-A.1).
  have hcenter : avg m (col n m P) (fun j => dualPower p (cond n m P f j)) = 0 := by
    simpa only [hp, dualPower_two, avg_cond hc] using hf.1
  obtain ⟨g, hg, hpair⟩ := exists_norming_vector hw hpq (cond n m P f) hcenter
  rw [← hpair, ← bilinear_eq_avg_cond hc]
  exact le_csSup hRbdd ⟨f, g, hf, hg, rfl⟩

private noncomputable def exampleWeight (i : Fin 2) : ℝ :=
  if i.val = 0 then 1 / 3 else 2 / 3

private noncomputable def exampleVector (i : Fin 2) : ℝ :=
  if i.val = 0 then 2 else -1

private theorem example_weight_pos (i : Fin 2) : 0 < exampleWeight i := by
  unfold exampleWeight
  split <;> norm_num

private theorem example_nonneg (i j : Fin 2) : 0 ≤ exampleLaw i j := by
  unfold exampleLaw
  split_ifs <;> norm_num

private theorem example_row : row 2 2 exampleLaw = exampleWeight := by
  funext i
  fin_cases i <;> norm_num [row, exampleLaw, exampleWeight, Fin.sum_univ_two]

private theorem example_col : col 2 2 exampleLaw = exampleWeight := by
  funext j
  fin_cases j <;> norm_num [col, exampleLaw, exampleWeight, Fin.sum_univ_two]

private theorem example_cond (f : Vec 2) : cond 2 2 exampleLaw f = f := by
  funext j
  fin_cases j <;>
    norm_num [S_mo_202933.cond, exampleLaw, example_col, exampleWeight, Fin.sum_univ_two,
      div_eq_mul_inv] <;> ring

private theorem exampleVector_centered : avg 2 exampleWeight exampleVector = 0 := by
  norm_num [avg, exampleWeight, exampleVector, Fin.sum_univ_two]

private theorem example_centered_multiple (f : Vec 2) (hf : avg 2 exampleWeight f = 0) :
    ∃ a : ℝ, f = fun i => a * exampleVector i := by
  have hmean : (1 / 3 : ℝ) * f 0 + (2 / 3) * f 1 = 0 := by
    simpa [avg, exampleWeight, Fin.sum_univ_two] using hf
  refine ⟨-f 1, ?_⟩
  funext i
  fin_cases i
  · have h0 : f 0 = -f 1 * 2 := by linarith
    simpa [exampleVector] using h0
  · simp [exampleVector]

private theorem example_strict :
    rho 2 2 exampleLaw 3 (3 / 2) < 1 ∧ opNorm 2 2 exampleLaw 3 = 1 := by
  have hp : (0 : ℝ) < 3 := by norm_num
  have hw (i : Fin 2) : 0 ≤ exampleWeight i := (example_weight_pos i).le
  have hc : ∀ j, 0 < col 2 2 exampleLaw j := by simpa only [example_col] using example_weight_pos
  obtain ⟨hrho, _, _, hOpUpper, _⟩ := correlation_bounds (p := 3) (q := 3 / 2)
    example_nonneg hc (Real.holderConjugate_iff.mpr (by norm_num))
  -- The shift by one quarter lowers the cubed norm of the centered generator `(2, -1)`.
  let shifted : Vec 2 := fun i => exampleVector i - 1 / 4
  let A := lp 2 exampleWeight 3 exampleVector
  let B := lp 2 exampleWeight 3 shifted
  have hMoment : moment exampleWeight 3 exampleVector = 10 / 3 := by
    norm_num [moment, exampleWeight, exampleVector, Fin.sum_univ_two, Real.rpow_ofNat]
  have hShift : moment exampleWeight 3 shifted = 593 / 192 := by
    norm_num [shifted, moment, exampleWeight, exampleVector, Fin.sum_univ_two, Real.rpow_ofNat]
  have hA : 0 < A := by
    change 0 < moment exampleWeight 3 exampleVector ^ (1 / (3 : ℝ))
    rw [hMoment]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 ≤ B := lp_nonneg hw 3 shifted
  have hBA : B < A := by
    change moment exampleWeight 3 shifted ^ (1 / (3 : ℝ)) <
      moment exampleWeight 3 exampleVector ^ (1 / (3 : ℝ))
    apply Real.rpow_lt_rpow (moment_nonneg hw 3 shifted) _ (by norm_num)
    rw [hMoment, hShift]
    norm_num
  constructor
  · rw [hrho]
    apply lt_of_le_of_lt (b := B / A) ?_ ((div_lt_one hA).2 hBA)
    apply csSup_le
    · exact ⟨_, fun _ => 0, zero_mem_ball (row 2 2 exampleLaw) hp, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      rw [example_cond, example_col]
      have hfc : avg 2 exampleWeight f = 0 := by simpa only [example_row] using hf.1
      obtain ⟨a, ha⟩ := example_centered_multiple f hfc
      have hscale : |a| * A ≤ 1 := by
        simpa only [example_row, ha, lp_scale hw hp] using hf.2
      have haA : |a| ≤ 1 / A := (le_div_iff₀ hA).2 hscale
      have hshifted : (fun i => f i - a * (1 / 4)) = fun i => a * shifted i := by
        funext i
        rw [ha]
        dsimp only [shifted]
        ring
      calc
        _ ≤ lp 2 exampleWeight 3 (fun i => f i - a * (1 / 4)) :=
          distConst_le_lp hw 3 f (a * (1 / 4))
        _ = |a| * B := by rw [hshifted, lp_scale hw hp]
        _ ≤ (1 / A) * B := mul_le_mul_of_nonneg_right haA hB
        _ = B / A := by ring
  · refine le_antisymm hOpUpper (le_csSup ⟨1, ?_⟩ ?_)
    · rintro _ ⟨f, hf, rfl⟩
      simpa only [example_cond, example_col, example_row] using hf.2
    · let f : Vec 2 := fun i => A⁻¹ * exampleVector i
      have hfLp : lp 2 exampleWeight 3 f = 1 := by
        dsimp only [f]
        rw [lp_scale hw hp, abs_of_pos (inv_pos.mpr hA)]
        exact inv_mul_cancel₀ hA.ne'
      have hfBall : ball 2 (row 2 2 exampleLaw) 3 f := by
        rw [example_row]
        refine ⟨?_, hfLp.le⟩
        dsimp only [f]
        rw [avg_scale, exampleVector_centered, mul_zero]
      exact ⟨f, hfBall, by rw [example_cond, example_col, hfLp]⟩

end OMA.P202933

theorem OMA.solution : type_of% @OMA.S_mo_202933.main := by
  constructor
  · intro n m P p q hP _ _ hc hp _ hpq
    exact P202933.correlation_bounds hP hc
      (Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩)
  · exact P202933.example_strict
