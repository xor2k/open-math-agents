import OMAStatements.S_mo_379999

namespace FourierAux
open Complex UpperHalfPlane Matrix MatrixGroups CongruenceSubgroup OMA.S_mo_379999
open scoped ModularForm Pointwise Topology Manifold
noncomputable section

def term (k l : ℕ) (q : ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  if Odd (p.2 : ℕ) then
    ((p.2 : ℕ) : ℂ)^k / ((p.1 : ℕ) * (p.2 : ℕ) : ℂ)^l * q ^ ((p.1 : ℕ) * (p.2 : ℕ))
  else 0

lemma tsum_odd (k l : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ+, (sigmaOdd k n : ℂ) / (n : ℂ)^l * q ^ (n : ℕ)) =
    ∑' m : ℕ+, ∑' d : ℕ+, term k l q (m,d) := by
  have hs : Summable (term k l q) := by
    refine (summable_prod_mul_pow k hq).norm.of_norm_bounded ?_
    intro p
    have h1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.pos
    have h2 : (1 : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast p.2.pos
    unfold term
    split
    · simp only [norm_mul, norm_div, norm_pow, norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h1 h2)))
        (by positivity)
    · rw [norm_zero]
      exact norm_nonneg _
  let e := sigmaAntidiagonalEquivProd.trans (Equiv.prodComm ℕ+ ℕ+)
  rw [← hs.tsum_prod, ← e.tsum_eq]
  refine Eq.trans ?_ ((e.summable_iff.mpr hs).tsum_sigma.symm)
  refine tsum_congr fun n => ?_
  refine Eq.trans ?_ (Finset.tsum_subtype' (n : ℕ).divisorsAntidiagonal
    (fun p => if Odd p.1 then (p.1 : ℂ)^k / ((p.2 : ℂ) * p.1)^l * q^(p.2*p.1)
              else 0)).symm
  simp only [sigmaOdd, Finset.sum_filter, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_pow,
    Nat.cast_zero, Finset.sum_div, Finset.sum_mul]
  rw [← Nat.sum_divisorsAntidiagonal (fun d _ =>
    ((if Odd d then (d : ℂ)^k else 0) / (n : ℂ)^l * q ^ (n : ℕ)))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hc : (p.2 : ℂ) * p.1 = (n : ℕ) := by exact_mod_cast (mul_comm _ _).trans h
  simp only [hc, mul_comm p.2 p.1, h]
  split <;> simp_all

lemma odd_geom {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' d : ℕ+, if Odd (d : ℕ) then x^(d : ℕ) else 0) = x / (1 - x^2) := by
  let f : ℕ → ℕ+ := fun n => ⟨2*n+1, by omega⟩
  have hi : Function.Injective f := by
    intro i j h
    have e : 2*i+1 = 2*j+1 := congrArg PNat.val h
    omega
  rw [← hi.tsum_eq]
  · have hs : ‖x^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
    rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hs, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    change (if Odd (2*n+1) then x^(2*n+1) else 0) = _
    rw [if_pos (show Odd (2*n+1) from ⟨n,rfl⟩), pow_succ, pow_mul, mul_comm]
  · intro d hd
    by_cases h : Odd (d : ℕ)
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, PNat.coe_injective hn.symm⟩
    · exact (hd (if_neg h)).elim

lemma shifted (k : ℕ) (z : ℍ) : fk k (shift z) / (2 * Complex.I) = gExp k z := by
  let q := cexp (2 * Real.pi * Complex.I * (z : ℂ))
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one z
  unfold fk gExp
  rw [tsum_odd k k hq, ← tsum_div_const]
  refine tsum_congr fun m => ?_
  let x := q ^ (m : ℕ)
  have hx : ‖x‖ < 1 := by
    rw [show x = q ^ (m : ℕ) from rfl, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq m.ne_zero
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
  have he : x = cexp (Real.pi * (2 * (z : ℂ)) * m * Complex.I) := by
    unfold x q
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have ht : (∑' d : ℕ+, term k k q (m,d)) =
      (x / (1 - x^2)) / (m : ℂ)^k := by
    rw [← odd_geom hx, ← tsum_div_const]
    refine tsum_congr fun d => ?_
    have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
    simp only [term, pow_mul, x, mul_pow]
    split <;> field_simp
    ring
  rw [ht]
  have hs : sin (Real.pi * (shift z : ℂ) * m) =
      (-1 : ℂ)^(m : ℕ) * ((x - x⁻¹) / (2 * Complex.I)) := by
    have hsin (w : ℂ) (n : ℕ) : sin (w + n * Real.pi) = (-1 : ℂ)^n * sin w := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, sin_add_pi, ih, pow_succ]
        ring
    rw [show (shift z : ℂ) = 2 * z + 1 from rfl,
      show (Real.pi : ℂ) * (2 * z + 1) * m =
        Real.pi * (2 * (z : ℂ)) * m + ((m : ℕ) : ℂ) * Real.pi by ring,
      hsin, he, Complex.sin]
    simp [Complex.exp_neg, div_eq_mul_inv, Complex.inv_I]
    ring
  have hx0 : x ≠ 0 := he.symm ▸ Complex.exp_ne_zero _
  have hx2 : 1 - x^2 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (by
    rw [norm_one, norm_pow]
    exact (pow_lt_one₀ (norm_nonneg _) hx (by decide : (2 : ℕ) ≠ 0)).ne'))
  rw [hs, pow_succ, show x - x⁻¹ = -(1-x^2)/x by field_simp; ring]
  field_simp

lemma diff (k : ℕ) (z : ℍ) :
    iteratedDerivWithin k (gExp k) upperHalfPlaneSet (z : ℂ) =
    (2 * Real.pi * Complex.I)^k * thetaSeries k z := by
  let a := fun n : ℕ => (sigmaOdd k n : ℂ) / (n : ℂ)^k
  let C := 2 * Real.pi * Complex.I
  let u := fun (n : ℕ) (w : ℂ) => cexp (C * w)^n
  have ha : a =O[Filter.atTop] (fun n : ℕ => (n : ℝ)^1) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    have hb : sigmaOdd k n ≤ n * n^k := by
      unfold sigmaOdd
      refine (Finset.sum_le_card_nsmul _ _ (n^k) ?_).trans ?_
      · intro d hd
        have h := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
        exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1) k
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self n))
    simp only [a, norm_div, norm_pow, norm_natCast, Real.norm_natCast, pow_one]
    by_cases hn : n = 0
    · simp [hn, sigmaOdd]
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hb)
  have ho := isOpen_upperHalfPlaneSet
  have he (n j : ℕ) : Set.EqOn
      (iteratedDerivWithin j (fun w => a n * u n w) upperHalfPlaneSet)
      (a n • iteratedDerivWithin j (u n) upperHalfPlaneSet) upperHalfPlaneSet := by
    intro w hw
    exact iteratedDerivWithin_const_mul hw ho.uniqueDiffOn _ (by unfold u; fun_prop)
  have hu (j : ℕ) : SummableLocallyUniformlyOn
      (fun n => iteratedDerivWithin j (fun w => a n * u n w) upperHalfPlaneSet)
      upperHalfPlaneSet := by
    refine SummableLocallyUniformlyOn_congr (fun n => (he n j).symm) ?_
    simpa only [ofReal_one, div_one] using
      summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp j 1 (p := 1) zero_lt_one ha
  have hg : gExp k = fun w => ∑' n : ℕ, a n * u n w := by
    funext w
    refine PNat.coe_injective.tsum_eq (f := fun n => a n * u n w) ?_
    intro n hn
    by_cases h : n = 0
    · exact (hn (by simp [h, a, sigmaOdd])).elim
    exact ⟨⟨n, Nat.pos_of_ne_zero h⟩, rfl⟩
  rw [hg, iteratedDerivWithin_tsum (f := fun n w => a n * u n w) k ho
    (show (z : ℂ) ∈ upperHalfPlaneSet from z.2)]
  · unfold thetaSeries
    rw [← tsum_mul_left, ← PNat.coe_injective.tsum_eq]
    · refine tsum_congr fun n => ?_
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
      rw [he n k z.2, Pi.smul_apply, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv
        ho.uniqueDiffOn (by unfold u; fun_prop) z.2]
      have h (m : ℕ) : u m = fun w => cexp ((m * C) * w) := by
        funext w
        rw [mul_assoc, Complex.exp_nat_mul]
      rw [h, iteratedDeriv_cexp_const_mul]
      simp only [mul_assoc ((n : ℕ) : ℂ) C, Complex.exp_nat_mul]
      simp only [a, C, mul_pow]
      field_simp
    · intro n hn
      by_cases h : n = 0
      · subst n
        exact (hn (by simp [a, sigmaOdd])).elim
      exact ⟨⟨n, Nat.pos_of_ne_zero h⟩, rfl⟩
  · intro w hw
    simpa using (hu 0).summable hw
  · exact fun j _ _ => hu j
  · intro n j w _ hw
    exact ((he n j).eventuallyEq_of_mem (ho.mem_nhds hw)).differentiableAt_iff.mpr
      ((differentiableAt_iteratedDerivWithin_cexp n j ho hw).const_mul (a n))

def twice (z : ℍ) : ℍ :=
  ⟨2 * (z : ℂ), by norm_num; linarith [z.im_pos]⟩

def full (k : ℕ) (z : ℍ) :=
  ∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) * cexp (2 * Real.pi * Complex.I * z)^(n : ℕ)

lemma theta (k : ℕ) (z : ℍ) :
    thetaSeries k z = full k z - 2^k * full k (twice z) := by
  let q := cexp (2 * Real.pi * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one z
  have he : cexp (2 * Real.pi * Complex.I * twice z) = q^2 := by
    unfold q
    rw [← Complex.exp_nat_mul, show (twice z : ℂ) = 2 * z from rfl]
    congr 1
    norm_num
    ring
  have h2 : ‖q^2‖ < 1 := he ▸ norm_exp_two_pi_I_lt_one (twice z)
  have ht := tsum_odd k 0 hq
  simp only [pow_zero, div_one] at ht
  unfold thetaSeries full
  rw [ht, he, ← tsum_prod_pow_eq_tsum_sigma k hq, ← tsum_prod_pow_eq_tsum_sigma k h2,
    ← tsum_mul_left, ← (summable_prod_mul_pow k hq).prod.tsum_sub
      ((summable_prod_mul_pow k h2).prod.mul_left (2^k))]
  refine tsum_congr fun m => ?_
  let f (d : ℕ+) := ((d : ℕ) : ℂ)^k * q^((m : ℕ)*(d : ℕ))
  let g (d : ℕ+) := if Odd (d : ℕ) then (0 : ℂ) else f d
  let dbl (d : ℕ+) : ℕ+ := ⟨2*(d : ℕ), by positivity⟩
  have hi : Function.Injective dbl := by
    intro i j h
    exact PNat.coe_injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (congrArg PNat.val h))
  have hg : (∑' d, g d) =
      2^k * ∑' d : ℕ+, ((d : ℕ) : ℂ)^k * (q^2)^((m : ℕ)*(d : ℕ)) := by
    rw [← hi.tsum_eq, ← tsum_mul_left]
    · refine tsum_congr fun d => ?_
      have hn : ¬ Odd (2 * (d : ℕ)) := Nat.not_odd_iff_even.mpr (even_two_mul _)
      simp only [g, f, show (dbl d : ℕ) = 2 * (d : ℕ) from rfl, hn, if_false, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← pow_mul]
      rw [show (m : ℕ) * (2 * (d : ℕ)) = 2 * ((m : ℕ)*(d : ℕ)) by ring]
      ring
    · intro d hd
      have hh : ¬Odd (d : ℕ) := fun h => hd (if_pos h)
      obtain ⟨i,hi⟩ := Nat.not_odd_iff_even.mp hh
      have hp := d.pos
      exact ⟨⟨i,by omega⟩, PNat.coe_injective (show 2*i = (d : ℕ) by omega)⟩
  have hf : Summable f := (summable_prod_mul_pow k hq).prod_factor m
  have hs : Summable g := by
    refine hf.norm.of_norm_bounded fun d => ?_
    unfold g
    split <;> simp
  change _ = (∑' d, f d) - 2^k * ∑' d : ℕ+, ((d : ℕ) : ℂ)^k * (q^2)^((m : ℕ)*(d : ℕ))
  rw [← hg, ← hf.tsum_sub hs]
  refine tsum_congr fun d => ?_
  simp only [term, pow_zero, div_one, g, f]
  split <;> simp

open Matrix.SpecialLinearGroup EisensteinSeries

def A : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![2,0;0,1] (by norm_num [det_fin_two])

lemma A_det : A.det.val = 2 := by
  change (!![2,0;0,1] : Matrix (Fin 2) (Fin 2) ℝ).det = 2
  norm_num [det_fin_two]

lemma scale (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(k : ℤ)+1] A) z = 2^k * f (twice z) := by
  have ha : A • z = twice z := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (show 0 < A.det.val by rw [A_det]; norm_num)]
    simp [num, denom, A, twice]
  rw [ModularForm.slash_def]
  simp [ha, UpperHalfPlane.σ, denom, show A.val = !![2,0;0,1] from rfl, mul_comm]

lemma lift_gamma (γ : SL(2, ℤ)) (hg : γ ∈ Gamma0 2) :
    ∃ δ : SL(2, ℤ), A * mapGL ℝ γ = mapGL ℝ δ * A ∧
      2 * δ 1 0 = γ 1 0 ∧ δ 1 1 = γ 1 1 := by
  have hd : (2 : ℤ) ∣ γ 1 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  obtain ⟨b,hb⟩ := hd
  have ht := γ.property
  rw [det_fin_two, hb] at ht
  let δ : SL(2, ℤ) := ⟨!![γ 0 0, 2 * γ 0 1; b, γ 1 1], by
    simp [det_fin_two]
    linarith⟩
  refine ⟨δ, ?_, hb.symm, rfl⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, hb] <;> simp [δ, mul_comm]

lemma slash_diff (w : ℤ) (g : GL (Fin 2) ℝ) (f h : ℍ → ℂ) :
    (f - h) ∣[w] g = f ∣[w] g - h ∣[w] g := by
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, sub_eq_add_neg]

def build (w : ℤ) (F : ℍ → ℂ) (D : SL(2, ℤ) → ℍ → ℂ)
    (hF : MDiff F)
    (hb : ∀ c : OnePoint ℝ, IsCusp c (mapGL ℝ (R := ℤ) (n := Fin 2)).range →
      c.IsBoundedAt F w)
    (ht : ∀ γ : SL(2, ℤ), F ∣[w] (mapGL ℝ γ) = F - D γ)
    (hd : ∀ γ δ : SL(2, ℤ), 2 * δ 1 0 = γ 1 0 → δ 1 1 = γ 1 1 →
      D δ ∣[w] A = D γ) :
    ModularForm (Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) w where
  toFun := F - F ∣[w] A
  slash_action_eq' := by
    rintro g ⟨γ,hg,rfl⟩
    obtain ⟨δ,h,hc,hd'⟩ := lift_gamma γ hg
    rw [slash_diff, ← SlashAction.slash_mul, h, SlashAction.slash_mul, ht, ht,
      slash_diff, hd γ δ hc hd']
    abel
  holo' := hF.sub (hF.slash w A)
  bdd_at_cusps' := by
    intro c hc
    have h1 := hb c (hc.mono (by
      rintro _ ⟨γ,_,rfl⟩
      exact ⟨γ,rfl⟩))
    have h2 : c.IsBoundedAt (F ∣[w] A) w := by
      apply OnePoint.IsBoundedAt.smul_iff.mp
      apply hb
      refine (hc.smul A).mono ?_
      intro g hg
      obtain ⟨x, ⟨γ,hγ,rfl⟩, rfl⟩ :=
        (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hg
      obtain ⟨δ,h,_⟩ := lift_gamma γ hγ
      exact ⟨δ, by rw [ConjAct.toConjAct_smul, h, mul_inv_cancel_right]⟩
    intro g hg
    rw [slash_diff]
    exact (h1 g hg).sub (h2 g hg)

def anomaly (γ : SL(2, ℤ)) : ℍ → ℂ :=
  (1 / (2 * riemannZeta 2)) • D2 γ

lemma E2_bdd (c : OnePoint ℝ)
    (hc : IsCusp c (mapGL ℝ (R := ℤ) (n := Fin 2)).range) :
    c.IsBoundedAt E2 2 := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  rw [E2_slash_action]
  apply isBoundedAtImInfty_E2.sub
  apply isBoundedAtImInfty_iff.mpr
  refine ⟨‖1 / (2 * riemannZeta 2)‖ * ‖2 * Real.pi * Complex.I‖, 1, ?_⟩
  intro z hz
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : ‖(γ 1 0 : ℂ)‖ ≤ ‖denom γ z‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [denom, abs_mul, abs_of_pos z.im_pos]
    exact le_mul_of_one_le_right (abs_nonneg _) hz
  unfold D2
  rw [norm_div, norm_mul]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))

lemma anomaly_scale (γ δ : SL(2, ℤ)) (hc : 2 * δ 1 0 = γ 1 0) (hd : δ 1 1 = γ 1 1) :
    anomaly δ ∣[(2 : ℤ)] A = anomaly γ := by
  funext z
  have h := scale 1 (anomaly δ) z
  norm_num at h
  rw [h]
  simp [anomaly, D2, denom, twice, ← hc, hd]
  ring

lemma eisen (k : ℕ) (hk : Odd k) :
    ∃ H : ModularForm (Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) ((k : ℤ) + 1),
    ∀ z : ℍ, H z = 1 - (2 : ℂ)^k +
      (-(2 * ((k : ℂ) + 1) / (bernoulli (k+1) : ℂ))) * thetaSeries k z := by
  by_cases h : k = 1
  · subst k
    norm_num only [Nat.cast_one, show (1 : ℤ) + 1 = 2 by decide]
    let H := build 2 E2 anomaly E2_mdifferentiable E2_bdd
      (fun γ => E2_slash_action γ) anomaly_scale
    refine ⟨H, fun z => ?_⟩
    change E2 z - (E2 ∣[(2 : ℤ)] A) z = _
    have hs := scale 1 E2 z
    norm_num at hs
    rw [hs, E2_eq_tsum_cexp, E2_eq_tsum_cexp, theta]
    unfold full
    norm_num [bernoulli_two]
    ring
  · have hp := hk.pos
    have hl : 3 ≤ k + 1 := by omega
    have hev : Even (k + 1) := hk.add_odd (by decide)
    let F := ModularForm.E hl
    let H := build (↑(k+1 : ℕ)) F (fun _ => 0) (ModularFormClass.holo F)
      (fun _ hc => ModularFormClass.bdd_at_cusps F hc)
      (fun γ => by
        rw [sub_zero]
        exact SlashInvariantFormClass.slash_action_eq F _ ⟨γ,rfl⟩)
      (fun _ _ _ _ => SlashAction.zero_slash _ _)
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
    refine ⟨H, fun z => ?_⟩
    change F z - (⇑F ∣[((k+1 : ℕ) : ℤ)] A) z = _
    have hs : (⇑F ∣[((k+1 : ℕ) : ℤ)] A) z = 2^k * F (twice z) := by
      exact scale k F z
    have hf (w : ℍ) : F w = 1 - (2 * ((k : ℂ)+1) / (bernoulli (k+1) : ℂ)) * full k w := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Complex.cpow_natCast, zpow_natCast, F, full] using
        q_expansion_bernoulli hl hev w
    rw [hs, hf, hf, theta]
    ring

end
end FourierAux

theorem OMA.solution : type_of% @OMA.S_mo_379999.main := by
  intro k hk
  obtain ⟨H, hH⟩ := FourierAux.eisen k hk
  exact ⟨H, FourierAux.shifted k, FourierAux.diff k, hH⟩
