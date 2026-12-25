import OMAStatements.S_mo_180381

open OMA.S_mo_180381

namespace OMA.P_mo_180381

open Filter Topology Complex PeriodPair

section Surjectivity

lemma weierstrassP_surjective (L : PeriodPair) (c : ℂ) :
    ∃ a : ℂ, a ∉ L.lattice ∧ L.weierstrassP a = c := by
  by_contra! hc
  classical
  let g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (℘[L] z - c)⁻¹
  have hg_per : ∀ z : ℂ, ∀ l : L.lattice, g (z + l.1) = g z := by
    intro z l
    have hmem : z + l.1 ∈ L.lattice ↔ z ∈ L.lattice :=
      ⟨fun h => by simpa using sub_mem h l.2, fun h => add_mem h l.2⟩
    simp only [g, hmem, L.weierstrassP_add_coe]
  have hg_diff_zero : DifferentiableAt ℂ g 0 := by
    let φ : ℂ → ℂ := fun w => w ^ 2 / (1 + w ^ 2 * (℘[L - (0 : ℂ)] w - c))
    have hφ_diff : DifferentiableAt ℂ φ 0 := by
      have hP0 : DifferentiableAt ℂ ℘[L - (0 : ℂ)] 0 :=
        (L.differentiableOn_weierstrassPExcept 0).differentiableAt
          (L.compl_lattice_sdiff_singleton_mem_nhds 0)
      refine .div (by fun_prop) (.add (differentiableAt_const 1)
        (.mul (by fun_prop) (hP0.sub (differentiableAt_const c)))) (by norm_num)
    refine hφ_diff.congr_of_eventuallyEq ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [g, φ]
    · have hwn : w ∉ L.lattice := fun hm => hw ⟨hm, hw0⟩
      have hP : ℘[L - (0 : ℂ)] w = ℘[L] w - 1 / w ^ 2 := by
        simpa [sub_eq_add_neg] using L.weierstrassPExcept_def 0 w
      have hne : ℘[L] w - c ≠ 0 := sub_ne_zero.mpr (hc w hwn)
      have hden : 1 + w ^ 2 * (℘[L - (0 : ℂ)] w - c) ≠ 0 := by
        rw [hP]
        have heq : 1 + w ^ 2 * (℘[L] w - 1 / w ^ 2 - c) = w ^ 2 * (℘[L] w - c) := by
          field_simp [hw0]
          ring
        rw [heq]
        exact mul_ne_zero (pow_ne_zero 2 hw0) hne
      simp only [g, if_neg hwn, φ, hP]
      have h_eq : 1 + w ^ 2 * (℘[L] w - 1 / w ^ 2 - c) = (℘[L] w - c) * w ^ 2 := by
        field_simp [hw0]; ring
      rw [h_eq]
      have hmul_ne : (℘[L] w - c) * w ^ 2 ≠ 0 := mul_ne_zero hne (pow_ne_zero 2 hw0)
      field_simp [hne, hw0, hmul_ne]
  have hg_diff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hd0 : DifferentiableAt ℂ g ((fun w => w - z) z) := by simpa using hg_diff_zero
      have heq : g =ᶠ[𝓝 z] fun w => g (w - z) :=
        Eventually.of_forall fun w => by simpa using (hg_per (w - z) ⟨z, hz⟩)
      exact (DifferentiableAt.comp (g := g) (f := fun w => w - z) z hd0
        (differentiableAt_id.sub_const z)).congr_of_eventuallyEq heq
    · have hP : DifferentiableAt ℂ ℘[L] z :=
        L.differentiableOn_weierstrassP.differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
      have hinv : DifferentiableAt ℂ (fun w => (℘[L] w - c)⁻¹) z :=
        (hP.sub (differentiableAt_const c)).inv (sub_ne_zero.mpr (hc z hz))
      refine hinv.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      have hw' : w ∉ L.lattice := hw
      simp [g, hw']
  have hbd : Bornology.IsBounded (Set.range g) :=
    (IsZLattice.isCompact_range_of_periodic L.lattice g hg_diff.continuous
      fun z w hw => hg_per z ⟨w, hw⟩).isBounded
  have hconst := hg_diff.apply_eq_apply_of_bounded hbd (L.ω₁ / 2) 0
  have hg0 : g 0 = 0 := if_pos (zero_mem _)
  have hg1 : g (L.ω₁ / 2) = (℘[L] (L.ω₁ / 2) - c)⁻¹ := if_neg L.ω₁_div_two_notMem_lattice
  rw [hg0, hg1, inv_eq_zero] at hconst
  exact hc (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice (sub_eq_zero.mp hconst)

end Surjectivity

section Zeta

noncomputable def zetaTerm (z l : ℂ) : ℂ :=
  1 / (z - l) + 1 / l + z / l ^ 2

noncomputable def zetaExcept (L : PeriodPair) (l₀ : ℂ) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l.1 = l₀ then 0 else zetaTerm z l.1

noncomputable def zetaFull (L : PeriodPair) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, zetaTerm z l.1

lemma zeta_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖zetaTerm s l‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl_pos : 0 < ‖l‖ := by linarith
  have hl_ne : l ≠ 0 := norm_ne_zero_iff.mp hl_pos.ne'
  have hsl_ne : s - l ≠ 0 := by
    intro h0
    have hs_eq : s = l := sub_eq_zero.mp h0
    subst hs_eq
    linarith
  have halg : zetaTerm s l = s ^ 2 / (l ^ 2 * (s - l)) := by
    unfold zetaTerm
    field_simp [hl_ne, hsl_ne]
    ring
  rw [halg, norm_div, norm_mul, norm_pow, norm_pow]
  have hsub : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le l s]
  calc
    ‖s‖ ^ 2 / (‖l‖ ^ 2 * ‖s - l‖)
        ≤ r ^ 2 / (‖l‖ ^ 2 * (‖l‖ / 2)) := by gcongr
    _ = 2 * r ^ 2 / ‖l‖ ^ 3 := by field_simp [hl_pos.ne']
    _ = 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv]
      norm_cast

lemma hasSumLocallyUniformly_zetaExcept (L : PeriodPair) (l₀ : ℂ) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) (z : ℂ) => if l.1 = l₀ then 0 else zetaTerm z l.1)
      (zetaExcept L l₀) := by
  refine L.hasSumLocallyUniformly_aux (u := fun r l => 2 * r ^ 2 * ‖l.1‖ ^ (-3 : ℝ)) _
    (fun r _ => (ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)).mul_left _)
    fun r hr => Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · rw [norm_zero]; positivity
  · exact zeta_bound r hr s hs l.1 h

lemma hasSum_zetaExcept (L : PeriodPair) (l₀ : ℂ) (z : ℂ) :
    HasSum (fun l : L.lattice => if l.1 = l₀ then 0 else zetaTerm z l.1) (zetaExcept L l₀ z) :=
  (hasSumLocallyUniformly_zetaExcept L l₀).hasSum

lemma zetaFull_eq_zeta (L : PeriodPair) (z : ℂ) : zetaFull L z = zeta L z := by
  have h0 : (1 / (z - 0) + 1 / (0 : ℂ) + z / 0 ^ 2) = 1 / z := by simp
  have hadd : zetaExcept L 0 z + zetaTerm z 0 = zetaFull L z := by
    trans zetaExcept L 0 z + ∑' i : L.lattice, if i = 0 then zetaTerm z 0 else 0
    · rw [tsum_ite_eq]
    · rw [zetaExcept, ← Summable.tsum_add]
      · unfold zetaFull
        congr 1 with w
        by_cases hw : w = 0
        · subst hw; simp
        · have hw1 : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
          simp [hw, hw1]
      · exact ⟨_, hasSum_zetaExcept L 0 z⟩
      · exact summable_of_hasFiniteSupport ((Set.finite_singleton (0 : L.lattice)).subset (by simp))
  rw [← hadd, zetaTerm, h0, add_comm]
  rfl

lemma zeta_eq_zetaExcept_of_notMem (L : PeriodPair) (l₀ : ℂ) (hl : l₀ ∉ L.lattice) :
    zeta L = zetaExcept L l₀ := by
  ext z
  rw [← zetaFull_eq_zeta]
  unfold zetaFull zetaExcept
  congr 1 with l
  have hne : l.1 ≠ l₀ := fun h => hl (h ▸ l.2)
  simp [hne]

lemma hasSumLocallyUniformly_zeta (L : PeriodPair) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) => zetaTerm z l.1) (zeta L) := by
  have h := hasSumLocallyUniformly_zetaExcept L (L.ω₁ / 2)
  rw [← zeta_eq_zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice] at h
  convert h using 3 with l z
  have hne : l.1 ≠ L.ω₁ / 2 := fun he => L.ω₁_div_two_notMem_lattice (he ▸ l.2)
  simp [hne]

lemma differentiableOn_zetaExcept (L : PeriodPair) (l₀ : ℂ) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {l₀})ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s => .fun_sum fun i _ => ?_) L.isOpen_compl_lattice_sdiff
  split_ifs with hi
  · simp
  · refine ((DifferentiableOn.div (differentiableOn_const 1)
      (differentiableOn_id.sub (differentiableOn_const i.1)) ?_).add
      (differentiableOn_const _)).add
      (differentiableOn_id.div_const _)
    intro x hx hsub
    have hxe : x = i.1 := sub_eq_zero.mp hsub
    exact hx ⟨hxe ▸ i.2, hxe ▸ hi⟩

lemma differentiableOn_zeta (L : PeriodPair) :
    DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  rw [zeta_eq_zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice]
  have h := differentiableOn_zetaExcept L (L.ω₁ / 2)
  have hset : ((L.lattice : Set ℂ) \ {L.ω₁ / 2})ᶜ = (L.lattice : Set ℂ)ᶜ := by
    ext x; simp [L.ω₁_div_two_notMem_lattice]
  rwa [hset] at h

lemma eqOn_deriv_zeta (L : PeriodPair) :
    Set.EqOn (deriv (zeta L)) (fun z => -℘[L] z) L.latticeᶜ := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hderiv_lim := (hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s => .fun_sum fun i _ => by
      refine ((DifferentiableOn.div (differentiableOn_const 1)
        (differentiableOn_id.sub (differentiableOn_const i.1)) ?_).add
        (differentiableOn_const _)).add
        (differentiableOn_id.div_const _)
      intro x hx hsub
      have hxe : x = i.1 := sub_eq_zero.mp hsub
      exact hx (hxe ▸ i.2)) hopen
  have hneg_P :
      TendstoLocallyUniformlyOn
        (fun (s : Finset L.lattice) (z : ℂ) => -(∑ i ∈ s, (1 / (z - i.1) ^ 2 - 1 / i.1 ^ 2)))
        (fun z => -℘[L] z) atTop (L.lattice : Set ℂ)ᶜ := by
    have hP := L.hasSumLocallyUniformly_weierstrassP.tendstoLocallyUniformlyOn.mono
      (Set.subset_univ (L.lattice : Set ℂ)ᶜ)
    exact uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hP
  refine hderiv_lim.unique (hneg_P.congr ?_)
  intro s z hz
  simp only [Function.comp_apply, ← Finset.sum_neg_distrib]
  rw [deriv_fun_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    have hne : z - l.1 ≠ 0 := sub_ne_zero.mpr fun h => hz (h ▸ l.2)
    have h1 : HasDerivAt (fun w : ℂ => 1 / (w - l.1)) (-1 / (z - l.1) ^ 2) z := by
      have ha := (hasDerivAt_const z (1 : ℂ)).fun_div ((hasDerivAt_id z).sub_const l.1) hne
      refine ha.congr_deriv ?_
      simp only [id_eq]; ring
    have h2 : HasDerivAt (fun _ : ℂ => 1 / l.1) 0 z := hasDerivAt_const z _
    have h3 : HasDerivAt (fun w : ℂ => w / l.1 ^ 2) (1 / l.1 ^ 2) z :=
      (hasDerivAt_id z).div_const (l.1 ^ 2)
    have htot : HasDerivAt (fun w : ℂ => zetaTerm w l.1) (-1 / (z - l.1) ^ 2 + 0 + 1 / l.1 ^ 2) z :=
      (h1.fun_add h2).fun_add h3
    rw [htot.deriv]
    ring
  · intro l _
    have hne : z - l.1 ≠ 0 := sub_ne_zero.mpr fun h => hz (h ▸ l.2)
    exact (((differentiableAt_const (1 : ℂ)).div
      (differentiableAt_id.sub (differentiableAt_const l.1)) hne).add
      (differentiableAt_const _)).add (differentiableAt_id.div_const _)

lemma hasDerivAt_zeta (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L).differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [eqOn_deriv_zeta L hz] using hd.hasDerivAt

lemma zeta_neg (L : PeriodPair) (z : ℂ) : zeta L (-z) = -zeta L z := by
  simp_rw [← zetaFull_eq_zeta]
  unfold zetaFull zetaTerm
  rw [← tsum_neg, ← (Equiv.neg L.lattice).tsum_eq]
  congr 1 with l
  simp only [Equiv.neg_apply, NegMemClass.coe_neg]
  have h1 : -z - -l.1 = -(z - l.1) := by ring
  rw [h1, div_neg, div_neg]
  ring

lemma zeta_add_coe (L : PeriodPair) (l : L.lattice) (hl : l.1 / 2 ∉ L.lattice) :
    Set.EqOn (fun z => zeta L (z + l.1))
      (fun z => zeta L z + 2 * zeta L (l.1 / 2)) L.latticeᶜ := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := L.lattice))).2
  refine hopen.eqOn_of_deriv_eq hconn ?_ ?_ ?_ (x := -(l.1 / 2)) ?_ ?_
  · refine (differentiableOn_zeta L).comp (differentiableOn_id.add (differentiableOn_const l.1)) ?_
    intro x hx hmem
    exact hx (by simpa using sub_mem hmem l.2)
  · exact (differentiableOn_zeta L).add (differentiableOn_const _)
  · intro x hx
    have hxl : x + l.1 ∉ L.lattice := fun hmem => hx (by simpa using sub_mem hmem l.2)
    rw [deriv_comp_add_const, deriv_add_const',
      eqOn_deriv_zeta L hxl, eqOn_deriv_zeta L hx]
    dsimp only
    rw [L.weierstrassP_add_coe]
  · intro hmem
    exact hl (by simpa using neg_mem hmem)
  · have hhalf : -(l.1 / 2) + l.1 = l.1 / 2 := by ring
    rw [hhalf, zeta_neg]
    ring

end Zeta

section Sigma

noncomputable def sigmaTerm (l z : ℂ) : ℂ :=
  if l = 0 then 1 else (1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2))

noncomputable def sigmaProd (L : PeriodPair) (z : ℂ) : ℂ :=
  ∏' l : L.lattice, sigmaTerm l.1 z

lemma sigma_eq_mul_sigmaProd (L : PeriodPair) (z : ℂ) :
    sigma L z = z * sigmaProd L z := rfl

lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 - u) * Complex.exp (u + u ^ 2 / 2) - 1‖ ≤ 3 * ‖u‖ ^ 3 := by
  let w : ℂ := u + u ^ 2 / 2
  have hw_norm : ‖w‖ ≤ 5 / 4 * ‖u‖ := by
    have h1 : ‖u ^ 2 / 2‖ ≤ 1 / 4 * ‖u‖ := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      nlinarith [norm_nonneg u]
    calc
      ‖w‖ ≤ ‖u‖ + ‖u ^ 2 / 2‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 1 / 4 * ‖u‖ := by linarith
      _ = 5 / 4 * ‖u‖ := by ring
  have hw1 : ‖w‖ ≤ 1 := by linarith [norm_nonneg u]
  have hexp := Complex.exp_bound hw1 (n := 3) (by decide)
  have hsum : ∑ k ∈ Finset.range 3, w ^ k / (k.factorial : ℂ) = 1 + w + w ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hexp
  have hpoly : (1 - u) * (1 + w + w ^ 2 / 2) - 1 = -u ^ 3 / 2 - 3 * u ^ 4 / 8 - u ^ 5 / 8 := by
    dsimp [w]; ring
  have hpoly_norm : ‖(1 - u) * (1 + w + w ^ 2 / 2) - 1‖ ≤ ‖u‖ ^ 3 := by
    rw [hpoly]
    have h0 : 0 ≤ ‖u‖ := norm_nonneg u
    calc
      ‖-u ^ 3 / 2 - 3 * u ^ 4 / 8 - u ^ 5 / 8‖
          ≤ ‖-u ^ 3 / 2 - 3 * u ^ 4 / 8‖ + ‖u ^ 5 / 8‖ := norm_sub_le _ _
      _ ≤ (‖-u ^ 3 / 2‖ + ‖3 * u ^ 4 / 8‖) + ‖u ^ 5 / 8‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖u‖ ^ 3 / 2 + 3 * ‖u‖ ^ 4 / 8 + ‖u‖ ^ 5 / 8 := by
        simp [norm_div, norm_pow, norm_neg, Complex.norm_ofNat]
      _ ≤ ‖u‖ ^ 3 / 2 + 3 * (‖u‖ ^ 3 * (1 / 2)) / 8 + ‖u‖ ^ 3 * (1 / 2) ^ 2 / 8 := by
        have h4 : ‖u‖ ^ 4 ≤ ‖u‖ ^ 3 * (1 / 2) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left hu (pow_nonneg h0 3)
        have h5 : ‖u‖ ^ 5 ≤ ‖u‖ ^ 3 * (1 / 2) ^ 2 := by
          have : ‖u‖ ^ 5 = ‖u‖ ^ 3 * ‖u‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hu 2) (pow_nonneg h0 3)
        linarith
      _ ≤ ‖u‖ ^ 3 := by linarith [pow_nonneg h0 3]
  have h1u : ‖1 - u‖ ≤ 3 / 2 := by
    calc
      ‖1 - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
      _ = 1 + ‖u‖ := by simp
      _ ≤ 3 / 2 := by linarith
  have hsplit : (1 - u) * Complex.exp w - 1 =
      (1 - u) * (Complex.exp w - (1 + w + w ^ 2 / 2)) + ((1 - u) * (1 + w + w ^ 2 / 2) - 1) := by
    ring
  have hexp2 : ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 * (2 / 9) := by
    refine hexp.trans_eq ?_
    norm_num [Nat.factorial]
  calc
    ‖(1 - u) * Complex.exp w - 1‖
        ≤ ‖1 - u‖ * ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ + ‖(1 - u) * (1 + w + w ^ 2 / 2) - 1‖ := by
          rw [hsplit]; exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ (3 / 2) * (‖w‖ ^ 3 * (2 / 9)) + ‖u‖ ^ 3 := by
      gcongr
    _ ≤ (3 / 2) * ((5 / 4 * ‖u‖) ^ 3 * (2 / 9)) + ‖u‖ ^ 3 := by
      have hw3 : ‖w‖ ^ 3 ≤ (5 / 4 * ‖u‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 3
      gcongr
    _ ≤ 3 * ‖u‖ ^ 3 := by linarith [pow_nonneg (norm_nonneg u) 3]

lemma sigmaTerm_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ) (hl : 2 * r ≤ ‖l‖) :
    ‖sigmaTerm l z - 1‖ ≤ 3 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl_pos : 0 < ‖l‖ := by linarith
  have hl_ne : l ≠ 0 := norm_ne_zero_iff.mp hl_pos.ne'
  simp only [sigmaTerm, if_neg hl_ne]
  have hu : ‖z / l‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hl_pos]
    linarith
  have h1 : ‖(1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2)) - 1‖ ≤ 3 * ‖z / l‖ ^ 3 := by
    have heq : z / l + (z / l) ^ 2 / 2 = z / l + z ^ 2 / (2 * l ^ 2) := by ring
    rw [← heq]
    exact norm_weierstrassFactor_sub_one_le hu
  refine h1.trans ?_
  rw [norm_div, div_pow, mul_div_assoc', Real.rpow_neg hl_pos.le, ← div_eq_mul_inv]
  norm_cast
  gcongr

lemma hasProdLocallyUniformlyOn_sigmaProd (L : PeriodPair) :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) => sigmaTerm l.1 z)
      (sigmaProd L) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
  obtain ⟨r, hr, hrK⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, ‖z‖ < r := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    refine ⟨max R 1, by positivity, fun z hz => ?_⟩
    have hzR : ‖z‖ < R := by simpa [Complex.dist_eq] using hR hz
    exact lt_of_lt_of_le hzR (le_max_left _ _)
  have hsum : Summable (fun l : L.lattice => 3 * r ^ 3 * ‖l.1‖ ^ (-3 : ℝ)) :=
    (ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)).mul_left _
  have hev : ∀ᶠ l : L.lattice in cofinite,
      ∀ z ∈ K, ‖sigmaTerm l.1 z - 1‖ ≤ 3 * r ^ 3 * ‖l.1‖ ^ (-3 : ℝ) := by
    refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) (2 * r))).subset ?_
    intro l hl
    change ¬ ∀ z ∈ K, ‖sigmaTerm l.1 z - 1‖ ≤ 3 * r ^ 3 * ‖l.1‖ ^ (-3 : ℝ) at hl
    push_neg at hl
    obtain ⟨z, hzK, hz⟩ := hl
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra! hlt
    exact (hz.trans_le (sigmaTerm_bound r hr z (hrK z hzK) l.1 hlt.le)).false
  have hcts : ∀ l : L.lattice, ContinuousOn (fun z => sigmaTerm l.1 z - 1) K := by
    intro l
    by_cases hl : l.1 = 0
    · simp [sigmaTerm, hl]; exact continuousOn_const
    · simp only [sigmaTerm, if_neg hl]
      fun_prop
  have hp := (Summable.hasProdUniformlyOn_one_add hK hsum hev hcts).tendstoUniformlyOn
  have hfin : ∀ (s : Finset L.lattice) (x : ℂ),
      (@Finset.prod _ ℂ _ s fun i => 1 + (sigmaTerm i.1 x - 1)) = ∏ i ∈ s, sigmaTerm i.1 x := by
    intro s x
    induction s using Finset.induction with
    | empty => simp only [Finset.prod_empty]
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      rw [ih, add_sub_cancel]
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
  refine (hp.congr (Eventually.of_forall fun s x _ => hfin s x)).congr_right fun x hx => ?_
  have hpx : HasProd (fun l : L.lattice => sigmaTerm l.1 x) _ :=
    (hp.tendsto_at hx).congr (fun s => hfin s x)
  exact hpx.tprod_eq.symm

lemma multipliable_sigmaTerm (L : PeriodPair) (z : ℂ) :
    Multipliable (fun l : L.lattice => sigmaTerm l.1 z) :=
  ⟨sigmaProd L z, (hasProdLocallyUniformlyOn_sigmaProd L).hasProd (Set.mem_univ z)⟩

lemma differentiable_sigmaProd (L : PeriodPair) : Differentiable ℂ (sigmaProd L) := by
  rw [← differentiableOn_univ]
  refine (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s => DifferentiableOn.fun_finset_prod fun l _ => ?_) isOpen_univ
  by_cases hl : l.1 = 0
  · simp [sigmaTerm, hl]
  · simp only [sigmaTerm, if_neg hl]; fun_prop

lemma differentiable_sigma (L : PeriodPair) : Differentiable ℂ (sigma L) := by
  change Differentiable ℂ (fun z => z * sigmaProd L z)
  exact differentiable_id.fun_mul (differentiable_sigmaProd L)

lemma sigmaProd_zero (L : PeriodPair) : sigmaProd L 0 = 1 := by
  have h1 : ∀ l : L.lattice, sigmaTerm l.1 0 = 1 := by
    intro l
    by_cases hl : l.1 = 0 <;> simp [sigmaTerm, hl]
  simp [sigmaProd, h1]

lemma sigma_neg (L : PeriodPair) (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp only [sigma_eq_mul_sigmaProd]
  have hp : sigmaProd L (-z) = sigmaProd L z := by
    unfold sigmaProd
    rw [← (Equiv.neg L.lattice).tprod_eq]
    congr 1 with l
    simp only [Equiv.neg_apply, NegMemClass.coe_neg, sigmaTerm]
    by_cases hl : l.1 = 0
    · simp [hl]
    · have hnl : -l.1 ≠ 0 := neg_ne_zero.mpr hl
      simp only [if_neg hnl, if_neg hl]
      have hdiv : -z / -l.1 = z / l.1 := neg_div_neg_eq z l.1
      have hsq : (-z) ^ 2 / (2 * (-l.1) ^ 2) = z ^ 2 / (2 * l.1 ^ 2) := by ring
      rw [hdiv, hsq]
  rw [hp]; ring

lemma sigma_eq_zero_of_mem (L : PeriodPair) {z : ℂ} (hz : z ∈ L.lattice) : sigma L z = 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [sigma_eq_mul_sigmaProd]
  · rw [sigma_eq_mul_sigmaProd, sigmaProd, tprod_of_exists_eq_zero]
    · simp
    · refine ⟨⟨z, hz⟩, ?_⟩
      simp [sigmaTerm, hz0]

lemma sigma_ne_zero_of_notMem (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 := by
  rw [sigma_eq_mul_sigmaProd]
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  refine mul_ne_zero hz0 ?_
  have heq : sigmaProd L z = ∏' l : L.lattice, (1 + (sigmaTerm l.1 z - 1)) := by
    simp [sigmaProd]
  rw [heq]
  refine tprod_one_add_ne_zero_of_summable (fun l => ?_) ?_
  · rw [add_sub_cancel]
    by_cases hl : l.1 = 0
    · simp [sigmaTerm, hl]
    · simp only [sigmaTerm, if_neg hl]
      refine mul_ne_zero (sub_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
      intro h1
      have hzl : z = l.1 := by
        have := congrArg (· * l.1) h1.symm
        simpa [div_mul_cancel₀ _ hl] using this
      exact hz (hzl ▸ l.2)
  · let r : ℝ := ‖z‖ + 1
    have hr : 0 < r := by positivity
    have hzr : ‖z‖ < r := lt_add_one _
    have hsum : Summable (fun l : L.lattice => 3 * r ^ 3 * ‖l.1‖ ^ (-3 : ℝ)) :=
      (ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)).mul_left _
    refine hsum.of_norm_bounded_eventually ?_
    rw [Filter.eventually_cofinite]
    refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) (2 * r))).subset ?_
    intro l hl
    simp only [Set.mem_setOf_eq, not_le] at hl
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra! hlt
    exact (hl.trans_le (by simpa using sigmaTerm_bound r hr z hzr l.1 hlt.le)).false

lemma hasDerivAt_sigma (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (sigma L) (zeta L z * sigma L z) z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  have hsp_ne : sigmaProd L z ≠ 0 := by
    have hs := sigma_ne_zero_of_notMem L hz
    rw [sigma_eq_mul_sigmaProd] at hs
    exact right_ne_zero_of_mul hs
  have hfac_ne : ∀ l : L.lattice, sigmaTerm l.1 z ≠ 0 := by
    intro l
    by_cases hl : l.1 = 0
    · simp [sigmaTerm, hl]
    · simp only [sigmaTerm, if_neg hl]
      refine mul_ne_zero (sub_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
      intro h1
      have hzl : z = l.1 := by
        have := congrArg (· * l.1) h1.symm
        simpa [div_mul_cancel₀ _ hl] using this
      exact hz (hzl ▸ l.2)
  have hfac_diff : ∀ l : L.lattice, DifferentiableOn ℂ (fun w => sigmaTerm l.1 w) Set.univ := by
    intro l
    by_cases hl : l.1 = 0
    · simp [sigmaTerm, hl]
    · simp only [sigmaTerm, if_neg hl]; fun_prop
  have hlog_eq : ∀ l : L.lattice,
      logDeriv (sigmaTerm l.1) z = if l.1 = 0 then 0 else zetaTerm z l.1 := by
    intro l
    by_cases hl : l.1 = 0
    · have h0 : sigmaTerm l.1 = fun _ => 1 := by ext w; simp [sigmaTerm, hl]
      change logDeriv (sigmaTerm l.1) z = if l.1 = 0 then 0 else zetaTerm z l.1
      rw [h0, if_pos hl, logDeriv_apply, deriv_const, zero_div]
    · have hzl : z - l.1 ≠ 0 := sub_ne_zero.mpr fun h => hz (h ▸ l.2)
      have hsub : 1 - z / l.1 ≠ 0 := by
        intro h1
        have h := congrArg (· * l.1) h1
        rw [sub_mul, one_mul, div_mul_cancel₀ z hl, zero_mul] at h
        exact hzl (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
      have hfun : (fun w => sigmaTerm l.1 w) =
          fun w => (1 - w / l.1) * Complex.exp (w / l.1 + w ^ 2 / (2 * l.1 ^ 2)) := by
        ext w; simp [sigmaTerm, hl]
      change logDeriv (fun w => sigmaTerm l.1 w) z = if l.1 = 0 then 0 else zetaTerm z l.1
      rw [hfun, logDeriv_mul (f := fun w => 1 - w / l.1)
        (g := fun w => Complex.exp (w / l.1 + w ^ 2 / (2 * l.1 ^ 2)))
        z hsub (Complex.exp_ne_zero _) (by fun_prop) (by fun_prop)]
      have hd1 : HasDerivAt (fun w : ℂ => 1 - w / l.1) (-1 / l.1) z := by
        exact ((hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).div_const l.1)).congr_deriv
          (by ring)
      have hd2 : HasDerivAt (fun w : ℂ => w / l.1 + w ^ 2 / (2 * l.1 ^ 2))
          (1 / l.1 + z / l.1 ^ 2) z := by
        have hsq : HasDerivAt (fun w : ℂ => w ^ 2 / (2 * l.1 ^ 2)) (2 * z / (2 * l.1 ^ 2)) z := by
          simpa using ((hasDerivAt_pow 2 z).div_const (2 * l.1 ^ 2))
        simpa [show 2 * z / (2 * l.1 ^ 2) = z / l.1 ^ 2 by field_simp [hl]] using
          ((hasDerivAt_id z).div_const l.1).fun_add hsq
      have hld1 : logDeriv (fun w : ℂ => 1 - w / l.1) z = (-1 / l.1) / (1 - z / l.1) := by
        rw [logDeriv_apply, hd1.deriv]
      have hld2 : logDeriv (fun w : ℂ => Complex.exp (w / l.1 + w ^ 2 / (2 * l.1 ^ 2))) z =
          1 / l.1 + z / l.1 ^ 2 := by
        rw [logDeriv_apply]
        change deriv (Complex.exp ∘ fun w : ℂ => w / l.1 + w ^ 2 / (2 * l.1 ^ 2)) z / _ = _
        rw [((Complex.hasDerivAt_exp _).comp z hd2).deriv]
        field_simp [Complex.exp_ne_zero]
      rw [hld1, hld2, if_neg hl]
      unfold zetaTerm
      have hlz : l.1 - z ≠ 0 := fun h => hzl (by linear_combination -h)
      field_simp [hl, hzl, hlz, hsub]
      try ring
  have hsum_ld : Summable (fun l : L.lattice => logDeriv (sigmaTerm l.1) z) := by
    simp_rw [hlog_eq]
    exact ⟨_, hasSum_zetaExcept L 0 z⟩
  have hld := logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ z) hfac_ne hfac_diff hsum_ld
    ⟨sigmaProd L, hasProdLocallyUniformlyOn_sigmaProd L⟩ hsp_ne
  change logDeriv (sigmaProd L) z = ∑' l : L.lattice, logDeriv (sigmaTerm l.1) z at hld
  simp_rw [hlog_eq] at hld
  have hld_val : logDeriv (sigmaProd L) z = zetaExcept L 0 z := by
    rw [hld]; rfl
  have hderiv_sp : HasDerivAt (sigmaProd L) (zetaExcept L 0 z * sigmaProd L z) z := by
    have hd := (differentiable_sigmaProd L z).hasDerivAt
    have heq : deriv (sigmaProd L) z = zetaExcept L 0 z * sigmaProd L z := by
      rw [logDeriv_apply, div_eq_iff hsp_ne] at hld_val
      exact hld_val
    rwa [heq] at hd
  have hmul := (hasDerivAt_id z).fun_mul hderiv_sp
  refine hmul.congr_deriv ?_
  have hzeta : zeta L z = 1 / z + zetaExcept L 0 z := rfl
  rw [sigma_eq_mul_sigmaProd, hzeta]
  dsimp
  field_simp [hz0]

end Sigma

section Addition

lemma sigma_add_period (L : PeriodPair) (l : L.lattice) (hl : l.1 / 2 ∉ L.lattice) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z : ℂ,
      sigma L (z + l.1) = C * Complex.exp (2 * zeta L (l.1 / 2) * z) * sigma L z := by
  let η : ℂ := 2 * zeta L (l.1 / 2)
  let q : ℂ → ℂ := fun z => sigma L (z + l.1) * Complex.exp (-η * z) / sigma L z
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := L.lattice))).2
  let x₀ : ℂ := l.1 / 2
  have hx₀ : x₀ ∈ (L.lattice : Set ℂ)ᶜ := hl
  have hconst : Set.EqOn q (fun _ => q x₀) L.latticeᶜ := by
    refine hopen.eqOn_of_deriv_eq hconn ?_ (differentiableOn_const (q x₀)) ?_ hx₀ rfl
    · intro z hz
      have hzl : z + l.1 ∉ L.lattice := fun hm => hz (by simpa using sub_mem hm l.2)
      have h1 : DifferentiableAt ℂ (fun w => sigma L (w + l.1)) z :=
        ((differentiable_sigma L (z + l.1)).comp z (differentiableAt_id.add (differentiableAt_const _)))
      have h2 : DifferentiableAt ℂ (fun w => Complex.exp (-η * w)) z := by fun_prop
      have h3 : DifferentiableAt ℂ (sigma L) z := differentiable_sigma L z
      exact ((h1.mul h2).div h3 (sigma_ne_zero_of_notMem L hz)).differentiableWithinAt
    · intro z hz
      have hzl : z + l.1 ∉ L.lattice := fun hm => hz (by simpa using sub_mem hm l.2)
      have hd_sig1 : HasDerivAt (fun w => sigma L (w + l.1))
          (zeta L (z + l.1) * sigma L (z + l.1)) z := by
        change HasDerivAt (sigma L ∘ fun w => w + l.1) (zeta L (z + l.1) * sigma L (z + l.1)) z
        simpa using (hasDerivAt_sigma L hzl).comp z ((hasDerivAt_id z).add_const l.1)
      have hd_exp : HasDerivAt (fun w => Complex.exp (-η * w)) (-η * Complex.exp (-η * z)) z := by
        have hlin : HasDerivAt (fun w : ℂ => -η * w) (-η) z := by
          simpa using (hasDerivAt_id z).const_mul (-η)
        have hc := (Complex.hasDerivAt_exp (-η * z)).comp z hlin
        refine hc.congr_deriv ?_
        ring
      have hd_num := hd_sig1.fun_mul hd_exp
      have hd_den := hasDerivAt_sigma L hz
      have hd_q := hd_num.fun_div hd_den (sigma_ne_zero_of_notMem L hz)
      change HasDerivAt q _ z at hd_q
      rw [hd_q.deriv, deriv_const]
      have hzeta := zeta_add_coe L l hl hz
      dsimp only at hzeta
      rw [hzeta]
      ring
  have hx₀l : x₀ + l.1 ∉ L.lattice := by
    intro hm
    have : 3 * (l.1 / 2) ∈ L.lattice := by
      simpa [show x₀ + l.1 = 3 * (l.1 / 2) by ring] using hm
    have h2 : 2 * (l.1 / 2) ∈ L.lattice := by
      rw [mul_div_cancel₀ _ (by norm_num)]; exact l.2
    exact hl (by convert sub_mem this h2 using 1; ring)
  refine ⟨q x₀, ?_, ?_⟩
  · refine div_ne_zero (mul_ne_zero (sigma_ne_zero_of_notMem L hx₀l) (Complex.exp_ne_zero _))
      (sigma_ne_zero_of_notMem L hx₀)
  · have hcount : Set.Countable (L.lattice : Set ℂ) := by
      have hc : Countable L.lattice := countable_of_Lindelof_of_discrete (X := L.lattice)
      simpa using Set.countable_range (Subtype.val : L.lattice → ℂ)
    have hdense : Dense (L.lattice : Set ℂ)ᶜ := hcount.dense_compl ℝ
    have h_eq_on : Set.EqOn (fun z => sigma L (z + l.1))
        (fun z => q x₀ * Complex.exp (η * z) * sigma L z) L.latticeᶜ := by
      intro z hz
      have hqz := hconst hz
      dsimp only [q] at hqz
      have hsne := sigma_ne_zero_of_notMem L hz
      have he1 : sigma L (z + l.1) * Complex.exp (-η * z) = q x₀ * sigma L z :=
        (div_eq_iff hsne).mp hqz
      calc
        sigma L (z + l.1)
            = sigma L (z + l.1) * Complex.exp (-η * z) * Complex.exp (η * z) := by
              rw [mul_assoc, ← Complex.exp_add]; simp
        _ = q x₀ * sigma L z * Complex.exp (η * z) := by rw [he1]
        _ = q x₀ * Complex.exp (η * z) * sigma L z := by ring
    have hcts1 : Continuous (fun z => sigma L (z + l.1)) :=
      (differentiable_sigma L).continuous.comp (continuous_id.add continuous_const)
    have hcts2 : Continuous (fun z => q x₀ * Complex.exp (η * z) * sigma L z) :=
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (differentiable_sigma L).continuous
    intro z
    exact congrFun (Continuous.ext_on hdense hcts1 hcts2 h_eq_on) z

lemma weierstrassP_sub_eq_sigma_of_two_mul_notMem (L : PeriodPair) (a : ℂ)
    (ha : a ∉ L.lattice) (ha2 : 2 * a ∉ L.lattice) :
    ∀ z : ℂ, z ∉ L.lattice →
      (℘[L] z - ℘[L] a) * sigma L z ^ 2 * sigma L a ^ 2 = -(sigma L (z - a) * sigma L (z + a)) := by
  classical
  have h2a_neg : -a - a ∉ L.lattice := by
    intro hm; exact ha2 (by simpa [show 2 * a = -(-a - a) by ring] using neg_mem hm)
  let Ha : ℂ := ℘'[L] a * sigma L a ^ 4 / sigma L (2 * a)
  let H : ℂ → ℂ := fun w =>
    if w ∈ L.lattice then -1
    else if w - a ∈ L.lattice then Ha
    else if w + a ∈ L.lattice then Ha
    else (℘[L] w - ℘[L] a) * sigma L w ^ 2 * sigma L a ^ 2 / (sigma L (w - a) * sigma L (w + a))
  have hH_per_gen : ∀ (l : L.lattice) (hl : l.1 / 2 ∉ L.lattice),
      ∀ w : ℂ, H (w + l.1) = H w := by
    intro l hl w
    obtain ⟨C, hC0, hC⟩ := sigma_add_period L l hl
    have hm0 : w + l.1 ∈ L.lattice ↔ w ∈ L.lattice :=
      ⟨fun h => by simpa using sub_mem h l.2, fun h => add_mem h l.2⟩
    have hm1 : (w + l.1) - a ∈ L.lattice ↔ w - a ∈ L.lattice :=
      ⟨fun h => by simpa [add_sub_right_comm] using sub_mem h l.2,
       fun h => by simpa [add_sub_right_comm] using add_mem h l.2⟩
    have hm2 : (w + l.1) + a ∈ L.lattice ↔ w + a ∈ L.lattice :=
      ⟨fun h => by simpa [add_right_comm] using sub_mem h l.2,
       fun h => by simpa [add_right_comm] using add_mem h l.2⟩
    simp only [H, hm0, hm1, hm2]
    split_ifs with h0 h1 h2
    · rfl
    · rfl
    · rfl
    · rw [L.weierstrassP_add_coe]
      have hs0 := hC w
      have hs1 : sigma L (w + l.1 - a) = C * Complex.exp (2 * zeta L (l.1 / 2) * (w - a)) * sigma L (w - a) := by
        simpa [add_sub_right_comm] using hC (w - a)
      have hs2 : sigma L (w + l.1 + a) = C * Complex.exp (2 * zeta L (l.1 / 2) * (w + a)) * sigma L (w + a) := by
        simpa [add_right_comm] using hC (w + a)
      rw [hs0, hs1, hs2]
      have hexp : Complex.exp (2 * zeta L (l.1 / 2) * (w - a)) *
          Complex.exp (2 * zeta L (l.1 / 2) * (w + a)) =
          Complex.exp (2 * zeta L (l.1 / 2) * w) ^ 2 := by
        rw [← Complex.exp_add, sq, ← Complex.exp_add]
        congr 1; ring
      have hne_c : C ≠ 0 := hC0
      have hne_e : Complex.exp (2 * zeta L (l.1 / 2) * w) ≠ 0 := Complex.exp_ne_zero _
      have hne_s1 : sigma L (w - a) ≠ 0 := sigma_ne_zero_of_notMem L h1
      have hne_s2 : sigma L (w + a) ≠ 0 := sigma_ne_zero_of_notMem L h2
      calc
        (℘[L] w - ℘[L] a) * (C * Complex.exp (2 * zeta L (l.1 / 2) * w) * sigma L w) ^ 2 * sigma L a ^ 2 /
            (C * Complex.exp (2 * zeta L (l.1 / 2) * (w - a)) * sigma L (w - a) *
              (C * Complex.exp (2 * zeta L (l.1 / 2) * (w + a)) * sigma L (w + a)))
            = (℘[L] w - ℘[L] a) * (C ^ 2 * Complex.exp (2 * zeta L (l.1 / 2) * w) ^ 2 * sigma L w ^ 2) *
                sigma L a ^ 2 /
              (C ^ 2 * (Complex.exp (2 * zeta L (l.1 / 2) * (w - a)) *
                Complex.exp (2 * zeta L (l.1 / 2) * (w + a))) * (sigma L (w - a) * sigma L (w + a))) := by ring
        _ = (℘[L] w - ℘[L] a) * sigma L w ^ 2 * sigma L a ^ 2 / (sigma L (w - a) * sigma L (w + a)) := by
              rw [hexp]; field_simp [hne_c, hne_e, hne_s1, hne_s2]
  have hH_per : ∀ (l : L.lattice) (w : ℂ), H (w + l.1) = H w := by
    let G : AddSubgroup ℂ :=
      { carrier := { x | ∀ w : ℂ, H (w + x) = H w }
        add_mem' := fun {x y} hx hy w => by rw [← add_assoc, hy, hx]
        zero_mem' := fun w => by simp
        neg_mem' := fun {x} hx w => by
          have h := hx (w - x)
          rw [sub_add_cancel] at h
          rw [← sub_eq_add_neg]
          exact h.symm }
    have hle : L.lattice ≤ G.toIntSubmodule := by
      rw [PeriodPair.lattice, Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact hH_per_gen ⟨_, L.ω₁_mem_lattice⟩ L.ω₁_div_two_notMem_lattice
      · exact hH_per_gen ⟨_, L.ω₂_mem_lattice⟩ L.ω₂_div_two_notMem_lattice
    intro l w
    exact hle l.2 w
  have hH_neg : ∀ w : ℂ, H (-w) = H w := by
    intro w
    have hm0 : -w ∈ L.lattice ↔ w ∈ L.lattice :=
      ⟨fun h => by simpa using neg_mem h, fun h => neg_mem h⟩
    have hm1 : -w - a ∈ L.lattice ↔ w + a ∈ L.lattice :=
      ⟨fun h => by simpa [sub_eq_add_neg, add_comm] using neg_mem h,
       fun h => by simpa [sub_eq_add_neg, add_comm] using neg_mem h⟩
    have hm2 : -w + a ∈ L.lattice ↔ w - a ∈ L.lattice :=
      ⟨fun h => by simpa [sub_eq_add_neg, add_comm] using neg_mem h,
       fun h => by simpa [sub_eq_add_neg, add_comm] using neg_mem h⟩
    simp only [H, hm0, hm1, hm2]
    split_ifs
    all_goals try rfl
    simp only [L.weierstrassP_neg, sigma_neg]
    have hneg1 : -w - a = -(w + a) := by ring
    have hneg2 : -w + a = -(w - a) := by ring
    rw [hneg1, hneg2, sigma_neg, sigma_neg]
    ring
  have hH_diff_zero : DifferentiableAt ℂ H 0 := by
    let φ : ℂ → ℂ := fun w =>
      (1 + w ^ 2 * (℘[L - (0 : ℂ)] w - ℘[L] a)) * sigmaProd L w ^ 2 * sigma L a ^ 2 /
        (sigma L (w - a) * sigma L (w + a))
    have hP0 : DifferentiableAt ℂ ℘[L - (0 : ℂ)] 0 :=
      (L.differentiableOn_weierstrassPExcept 0).differentiableAt
        (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    have hden0 : sigma L (0 - a) * sigma L (0 + a) ≠ 0 := by
      have ha_neg : -a ∉ L.lattice := fun hm => ha (by simpa using neg_mem hm)
      exact mul_ne_zero (sigma_ne_zero_of_notMem L (by simpa using ha_neg))
        (sigma_ne_zero_of_notMem L (by simpa using ha))
    have hφ_diff : DifferentiableAt ℂ φ 0 := by
      refine .div ?_ ?_ hden0
      · exact ((differentiableAt_const 1).add ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) 0).mul
          (hP0.sub (differentiableAt_const _)))).mul
          ((differentiable_sigmaProd L 0).pow 2) |>.mul (differentiableAt_const _)
      · exact (DifferentiableAt.comp (g := sigma L) (f := fun w => w - a) 0
          (differentiable_sigma L _) (differentiableAt_id.sub_const a)).mul
          (DifferentiableAt.comp (g := sigma L) (f := fun w => w + a) 0
          (differentiable_sigma L _) (differentiableAt_id.add_const a))
    refine hφ_diff.congr_of_eventuallyEq ?_
    have hmem1 : ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
    have hmem2 : (fun w => w - a) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (0 : ℂ) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using fun hm => ha (by simpa using neg_mem hm)))
    have hmem3 : (fun w => w + a) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (0 : ℂ) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using ha))
    filter_upwards [hmem1, hmem2, hmem3] with w hw0 hw1 hw2
    by_cases hw_zero : w = 0
    · subst hw_zero
      simp [φ, H, sigmaProd_zero, sigma_neg, mul_comm]
      have hne : sigma L a ≠ 0 := sigma_ne_zero_of_notMem L ha
      field_simp [hne]
    · have hwn : w ∉ L.lattice := fun hm => hw0 ⟨hm, hw_zero⟩
      have hw1' : w - a ∉ L.lattice := hw1
      have hw2' : w + a ∉ L.lattice := hw2
      have hP : ℘[L - (0 : ℂ)] w = ℘[L] w - 1 / w ^ 2 := by
        simpa [sub_eq_add_neg] using L.weierstrassPExcept_def 0 w
      simp only [H, if_neg hwn, if_neg hw1', if_neg hw2', φ, sigma_eq_mul_sigmaProd]
      rw [hP]
      have heq : (1 + w ^ 2 * (℘[L] w - 1 / w ^ 2 - ℘[L] a)) * sigmaProd L w ^ 2 =
          (℘[L] w - ℘[L] a) * (w * sigmaProd L w) ^ 2 := by
        field_simp [hw_zero]; ring
      rw [heq]
  have hH_diff_a : DifferentiableAt ℂ H a := by
    let ds := dslope ℘[L] a
    have hPa : AnalyticAt ℂ ℘[L] a := L.analyticOnNhd_weierstrassP a ha
    have hds_ana : AnalyticAt ℂ ds a := by
      obtain ⟨p, hp⟩ := hPa
      exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
    let φ : ℂ → ℂ := fun w =>
      ds w * sigma L w ^ 2 * sigma L a ^ 2 / (sigmaProd L (w - a) * sigma L (w + a))
    have hden_a : sigmaProd L (a - a) * sigma L (a + a) ≠ 0 := by
      rw [sub_self, sigmaProd_zero, one_mul, ← two_mul]
      exact sigma_ne_zero_of_notMem L ha2
    have hφ_diff : DifferentiableAt ℂ φ a := by
      refine .div ?_ ?_ hden_a
      · exact ((hds_ana.differentiableAt.mul ((differentiable_sigma L a).pow 2)).mul
          (differentiableAt_const _))
      · exact (DifferentiableAt.comp (g := sigmaProd L) (f := fun w => w - a) a
          (differentiable_sigmaProd L _) (differentiableAt_id.sub_const a)).mul
          (DifferentiableAt.comp (g := sigma L) (f := fun w => w + a) a
          (differentiable_sigma L _) (differentiableAt_id.add_const a))
    refine hφ_diff.congr_of_eventuallyEq ?_
    have hmem0 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 a := L.isClosed_lattice.isOpen_compl.mem_nhds ha
    have hmem1 : (fun w => w - a) ⁻¹' ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ ∈ 𝓝 a := by
      have hc : ContinuousAt (fun w => w - a) a := (continuous_id.sub continuous_const).continuousAt
      refine hc.preimage_mem_nhds ?_
      simpa [sub_self] using L.compl_lattice_sdiff_singleton_mem_nhds 0
    have hmem2 : (fun w => w + a) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 a :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa [two_mul] using ha2))
    filter_upwards [hmem0, hmem1, hmem2] with w hw0 hw1 hw2
    by_cases hwa : w = a
    · subst hwa
      simp only [H, if_neg ha, sub_self, zero_mem, ↓reduceIte, Ha, φ, ds, dslope_same,
        L.deriv_weierstrassP, sigmaProd_zero, one_mul, ← two_mul]
      ring
    · have hw0' : w ∉ L.lattice := hw0
      have hw1' : w - a ∉ L.lattice := fun hm => hw1 ⟨hm, sub_ne_zero.mpr hwa⟩
      have hw2' : w + a ∉ L.lattice := hw2
      simp only [H, if_neg hw0', if_neg hw1', if_neg hw2', φ]
      have hds_eq : ℘[L] w - ℘[L] a = (w - a) * ds w := by
        simpa [ds, dslope_of_ne _ hwa, slope_def_field] using
          (mul_div_cancel₀ (℘[L] w - ℘[L] a) (sub_ne_zero.mpr hwa)).symm
      have hsig_eq : sigma L (w - a) = (w - a) * sigmaProd L (w - a) := rfl
      rw [hds_eq, hsig_eq]
      have hwa0 : w - a ≠ 0 := sub_ne_zero.mpr hwa
      have hsp_ne : sigmaProd L (w - a) ≠ 0 := by
        have := sigma_ne_zero_of_notMem L hw1'
        rw [sigma_eq_mul_sigmaProd] at this
        exact right_ne_zero_of_mul this
      have hsa_ne : sigma L (w + a) ≠ 0 := sigma_ne_zero_of_notMem L hw2'
      field_simp [hwa0, hsp_ne, hsa_ne]
  have hH_diff_neg_a : DifferentiableAt ℂ H (-a) := by
    have hda' : DifferentiableAt ℂ H (-(-a)) := by simpa using hH_diff_a
    have heq : H =ᶠ[𝓝 (-a)] fun y => H (-y) := Eventually.of_forall fun y => (hH_neg y).symm
    exact (hda'.comp (-a) differentiableAt_id.neg).congr_of_eventuallyEq heq
  have hH_diff : Differentiable ℂ H := by
    intro w
    by_cases hw0 : w ∈ L.lattice
    · have hd0 : DifferentiableAt ℂ H ((fun y => y - w) w) := by simpa using hH_diff_zero
      have heq : H =ᶠ[𝓝 w] fun y => H (y - w) :=
        Eventually.of_forall fun y => by simpa using (hH_per ⟨w, hw0⟩ (y - w))
      exact (DifferentiableAt.comp (g := H) (f := fun y => y - w) w hd0
        (differentiableAt_id.sub_const w)).congr_of_eventuallyEq heq
    · by_cases hw1 : w - a ∈ L.lattice
      · have hda : DifferentiableAt ℂ H ((fun y => y - (w - a)) w) := by
          simpa [sub_sub_cancel] using hH_diff_a
        have heq : H =ᶠ[𝓝 w] fun y => H (y - (w - a)) :=
          Eventually.of_forall fun y => by simpa using (hH_per ⟨w - a, hw1⟩ (y - (w - a)))
        exact (DifferentiableAt.comp (g := H) (f := fun y => y - (w - a)) w hda
          (differentiableAt_id.sub_const (w - a))).congr_of_eventuallyEq heq
      · by_cases hw2 : w + a ∈ L.lattice
        · have hdna : DifferentiableAt ℂ H ((fun y => y - (w + a)) w) := by
            simpa [show w - (w + a) = -a by ring] using hH_diff_neg_a
          have heq : H =ᶠ[𝓝 w] fun y => H (y - (w + a)) :=
            Eventually.of_forall fun y => by simpa using (hH_per ⟨w + a, hw2⟩ (y - (w + a)))
          exact (DifferentiableAt.comp (g := H) (f := fun y => y - (w + a)) w hdna
            (differentiableAt_id.sub_const (w + a))).congr_of_eventuallyEq heq
        · have hmem0 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 w := L.isClosed_lattice.isOpen_compl.mem_nhds hw0
          have hmem1 : (fun y => y - a) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 w :=
            (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
              (L.isClosed_lattice.isOpen_compl.mem_nhds hw1)
          have hmem2 : (fun y => y + a) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 w :=
            (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
              (L.isClosed_lattice.isOpen_compl.mem_nhds hw2)
          have hPw : DifferentiableAt ℂ ℘[L] w :=
            L.differentiableOn_weierstrassP.differentiableAt hmem0
          have hnum : DifferentiableAt ℂ
              (fun y => (℘[L] y - ℘[L] a) * sigma L y ^ 2 * sigma L a ^ 2) w :=
            (((hPw.sub (differentiableAt_const _)).mul ((differentiable_sigma L w).pow 2)).mul
              (differentiableAt_const _))
          have hden : DifferentiableAt ℂ (fun y => sigma L (y - a) * sigma L (y + a)) w :=
            ((differentiable_sigma L (w - a)).comp w (differentiableAt_id.sub (differentiableAt_const a))).mul
              ((differentiable_sigma L (w + a)).comp w (differentiableAt_id.add (differentiableAt_const a)))
          have hdiv := hnum.div hden (mul_ne_zero (sigma_ne_zero_of_notMem L hw1) (sigma_ne_zero_of_notMem L hw2))
          refine hdiv.congr_of_eventuallyEq ?_
          filter_upwards [hmem0, hmem1, hmem2] with y hy0 hy1 hy2
          have hy0' : y ∉ L.lattice := hy0
          have hy1' : y - a ∉ L.lattice := hy1
          have hy2' : y + a ∉ L.lattice := hy2
          simp [H, hy0', hy1', hy2']
  have hbd : Bornology.IsBounded (Set.range H) :=
    (IsZLattice.isCompact_range_of_periodic L.lattice H hH_diff.continuous
      fun z w hw => hH_per ⟨w, hw⟩ z).isBounded
  intro z hz
  have hHz := hH_diff.apply_eq_apply_of_bounded hbd z 0
  have hH0 : H 0 = -1 := if_pos (zero_mem _)
  rw [hH0] at hHz
  by_cases hz1 : z - a ∈ L.lattice
  · have hPz : ℘[L] z = ℘[L] a := by
      have : z = a + (z - a) := by ring
      rw [this, L.weierstrassP_add_coe a ⟨z - a, hz1⟩]
    rw [hPz, sub_self, zero_mul, zero_mul, sigma_eq_zero_of_mem L hz1, zero_mul, neg_zero]
  · by_cases hz2 : z + a ∈ L.lattice
    · have hPz : ℘[L] z = ℘[L] a := by
        have : z = -a + (z + a) := by ring
        rw [this, L.weierstrassP_add_coe (-a) ⟨z + a, hz2⟩, L.weierstrassP_neg]
      rw [hPz, sub_self, zero_mul, zero_mul, sigma_eq_zero_of_mem L hz2, mul_zero, neg_zero]
    · simp only [H, if_neg hz, if_neg hz1, if_neg hz2] at hHz
      have hden_ne : sigma L (z - a) * sigma L (z + a) ≠ 0 :=
        mul_ne_zero (sigma_ne_zero_of_notMem L hz1) (sigma_ne_zero_of_notMem L hz2)
      rw [div_eq_iff hden_ne] at hHz
      simpa using hHz

lemma weierstrassP_sub_eq_sigma (L : PeriodPair) (a z : ℂ) (ha : a ∉ L.lattice) (hz : z ∉ L.lattice) :
    (℘[L] z - ℘[L] a) * sigma L z ^ 2 * sigma L a ^ 2 = -(sigma L (z - a) * sigma L (z + a)) := by
  by_cases ha2 : 2 * a ∉ L.lattice
  · exact weierstrassP_sub_eq_sigma_of_two_mul_notMem L a ha ha2 z hz
  · let seq : ℕ → ℂ := fun n => a + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝 a) := by
      have ht_real : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht_c : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_real)
      simpa [seq] using tendsto_const_nhds.add ht_c
    have hev1 : ∀ᶠ n in atTop, seq n ∉ L.lattice :=
      htend (L.isClosed_lattice.isOpen_compl.mem_nhds ha)
    have hev2 : ∀ᶠ n in atTop, 2 * seq n ∉ L.lattice := by
      have ht2 : Tendsto (fun n => 2 * seq n) atTop (𝓝 (2 * a)) := tendsto_const_nhds.mul htend
      have hmem : ∀ᶠ n in atTop, 2 * seq n ∈ ((L.lattice : Set ℂ) \ {2 * a})ᶜ :=
        ht2 (L.compl_lattice_sdiff_singleton_mem_nhds (2 * a))
      filter_upwards [hmem] with n hn hm
      refine hn ⟨hm, ?_⟩
      simp only [seq, mul_add]
      intro heq
      have h0 : 2 * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 0 := by
        linear_combination Set.mem_singleton_iff.mp heq
      have h0' : (((n : ℝ) + 1)⁻¹ : ℝ) = 0 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_zero]
        linear_combination h0 / 2
      exact (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)) h0'
    have h_eq : ∀ᶠ n in atTop,
        (℘[L] z - ℘[L] (seq n)) * sigma L z ^ 2 * sigma L (seq n) ^ 2 =
          -(sigma L (z - seq n) * sigma L (z + seq n)) := by
      filter_upwards [hev1, hev2] with n hn1 hn2
      exact weierstrassP_sub_eq_sigma_of_two_mul_notMem L (seq n) hn1 hn2 z hz
    have hP_cont : ContinuousAt ℘[L] a :=
      (L.differentiableOn_weierstrassP.continuousOn.continuousAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds ha))
    have hsig_cont : Continuous (sigma L) := (differentiable_sigma L).continuous
    have hlhs : Tendsto (fun n => (℘[L] z - ℘[L] (seq n)) * sigma L z ^ 2 * sigma L (seq n) ^ 2)
        atTop (𝓝 ((℘[L] z - ℘[L] a) * sigma L z ^ 2 * sigma L a ^ 2)) :=
      (((tendsto_const_nhds.sub (hP_cont.tendsto.comp htend)).mul tendsto_const_nhds).mul
        ((hsig_cont.continuousAt.tendsto.comp htend).pow 2))
    have hrhs : Tendsto (fun n => -(sigma L (z - seq n) * sigma L (z + seq n)))
        atTop (𝓝 (-(sigma L (z - a) * sigma L (z + a)))) :=
      ((hsig_cont.continuousAt.tendsto.comp (tendsto_const_nhds.sub htend)).mul
        (hsig_cont.continuousAt.tendsto.comp (tendsto_const_nhds.add htend))).neg
    exact tendsto_nhds_unique (hlhs.congr' h_eq) hrhs

lemma weierstrassP_ne_of_notMem (L : PeriodPair) {a t : ℂ} (ha : a ∉ L.lattice)
    (ht : t ∉ L.lattice) (hsub : t - a ∉ L.lattice) (hadd : t + a ∉ L.lattice) :
    ℘[L] t - ℘[L] a ≠ 0 := by
  intro h0
  have heq := weierstrassP_sub_eq_sigma L a t ha ht
  rw [h0, zero_mul, zero_mul] at heq
  exact mul_ne_zero (sigma_ne_zero_of_notMem L hsub) (sigma_ne_zero_of_notMem L hadd)
    (neg_eq_zero.mp heq.symm)

lemma zeta_sub_sub_add (L : PeriodPair) {a t : ℂ} (ha : a ∉ L.lattice) (ht : t ∉ L.lattice)
    (hsub : t - a ∉ L.lattice) (hadd : t + a ∉ L.lattice) :
    zeta L (t - a) - zeta L (t + a) + 2 * zeta L a = ℘'[L] a / (℘[L] t - ℘[L] a) := by
  have hdiff_eq : (fun z => (℘[L] z - ℘[L] t) * sigma L z ^ 2 * sigma L t ^ 2) =ᶠ[𝓝 a]
      fun z => -(sigma L (z - t) * sigma L (z + t)) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ha] with z hz
    exact weierstrassP_sub_eq_sigma L t z ht hz
  have hPa : HasDerivAt ℘[L] (℘'[L] a) a := by
    have hd := L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds ha)
    simpa [L.deriv_weierstrassP] using hd.hasDerivAt
  have hsig_a := hasDerivAt_sigma L ha
  have hlhs : HasDerivAt (fun z => (℘[L] z - ℘[L] t) * sigma L z ^ 2 * sigma L t ^ 2)
      ((℘'[L] a * sigma L a ^ 2 + (℘[L] a - ℘[L] t) * (2 * sigma L a * (zeta L a * sigma L a))) *
        sigma L t ^ 2) a := by
    have h1 := ((hPa.sub_const (℘[L] t)).mul (hsig_a.pow 2)).mul_const (sigma L t ^ 2)
    refine h1.congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have hneg_sub : a - t ∉ L.lattice := fun hm => hsub (by simpa using neg_mem hm)
  have hadd' : a + t ∉ L.lattice := by simpa [add_comm] using hadd
  have hsig_sub : HasDerivAt (fun z => sigma L (z - t)) (zeta L (a - t) * sigma L (a - t)) a := by
    change HasDerivAt (sigma L ∘ fun z => z - t) (zeta L (a - t) * sigma L (a - t)) a
    simpa using (hasDerivAt_sigma L hneg_sub).comp a ((hasDerivAt_id a).sub_const t)
  have hsig_add : HasDerivAt (fun z => sigma L (z + t)) (zeta L (a + t) * sigma L (a + t)) a := by
    change HasDerivAt (sigma L ∘ fun z => z + t) (zeta L (a + t) * sigma L (a + t)) a
    simpa using (hasDerivAt_sigma L hadd').comp a ((hasDerivAt_id a).add_const t)
  have hrhs : HasDerivAt (fun z => -(sigma L (z - t) * sigma L (z + t)))
      (-(zeta L (a - t) * sigma L (a - t) * sigma L (a + t) +
        sigma L (a - t) * (zeta L (a + t) * sigma L (a + t)))) a :=
    (hsig_sub.mul hsig_add).neg
  have heq_deriv := (hlhs.congr_of_eventuallyEq hdiff_eq.symm).unique hrhs
  have hsig_prod_eq : -(sigma L (a - t) * sigma L (a + t)) =
      (℘[L] a - ℘[L] t) * sigma L a ^ 2 * sigma L t ^ 2 :=
    (weierstrassP_sub_eq_sigma L t a ht ha).symm
  have hne_pt : ℘[L] t - ℘[L] a ≠ 0 := weierstrassP_ne_of_notMem L ha ht hsub hadd
  have hne_tp : ℘[L] a - ℘[L] t ≠ 0 := by
    intro h; exact hne_pt (by linear_combination -h)
  have hne_sa : sigma L a ≠ 0 := sigma_ne_zero_of_notMem L ha
  have hne_st : sigma L t ≠ 0 := sigma_ne_zero_of_notMem L ht
  have hzeta_sub : zeta L (a - t) = -zeta L (t - a) := by
    rw [show a - t = -(t - a) by ring, zeta_neg]
  have hzeta_add : zeta L (a + t) = zeta L (t + a) := by rw [add_comm]
  rw [hzeta_sub, hzeta_add] at heq_deriv
  have hrhs_fact : -( (-zeta L (t - a)) * sigma L (a - t) * sigma L (a + t) +
      sigma L (a - t) * (zeta L (t + a) * sigma L (a + t)) ) =
      -(zeta L (t - a) - zeta L (t + a)) * ((℘[L] a - ℘[L] t) * sigma L a ^ 2 * sigma L t ^ 2) := by
    rw [← hsig_prod_eq]; ring
  rw [hrhs_fact] at heq_deriv
  have hden_ne : (℘[L] a - ℘[L] t) * sigma L a ^ 2 * sigma L t ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hne_tp (pow_ne_zero 2 hne_sa)) (pow_ne_zero 2 hne_st)
  have hdiv : ℘'[L] a / (℘[L] a - ℘[L] t) + 2 * zeta L a = -(zeta L (t - a) - zeta L (t + a)) := by
    have hcalc : (℘'[L] a * sigma L a ^ 2 + (℘[L] a - ℘[L] t) * (2 * sigma L a * (zeta L a * sigma L a))) *
        sigma L t ^ 2 =
        (℘'[L] a / (℘[L] a - ℘[L] t) + 2 * zeta L a) *
        ((℘[L] a - ℘[L] t) * sigma L a ^ 2 * sigma L t ^ 2) := by
      field_simp [hne_tp]
    rw [hcalc] at heq_deriv
    exact mul_right_cancel₀ hden_ne heq_deriv
  have hflip : ℘'[L] a / (℘[L] a - ℘[L] t) = -(℘'[L] a / (℘[L] t - ℘[L] a)) := by
    rw [show ℘[L] a - ℘[L] t = -(℘[L] t - ℘[L] a) by ring, div_neg]
  linear_combination hdiv - hflip

end Addition

section HalfPeriod

lemma half_periods_props (L : PeriodPair) :
    L.ω₁ / 2 ∉ L.lattice ∧ L.ω₂ / 2 ∉ L.lattice ∧ (L.ω₁ + L.ω₂) / 2 ∉ L.lattice ∧
    (L.ω₁ / 2 - L.ω₂ / 2 ∉ L.lattice) ∧ (L.ω₁ / 2 - (L.ω₁ + L.ω₂) / 2 ∉ L.lattice) ∧
    (L.ω₂ / 2 - (L.ω₁ + L.ω₂) / 2 ∉ L.lattice) := by
  refine ⟨L.ω₁_div_two_notMem_lattice, L.ω₂_div_two_notMem_lattice, ?_, ?_, ?_, ?_⟩
  · simpa [add_div, inv_mul_eq_div] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  · simpa [sub_eq_add_neg, inv_mul_eq_div] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -(1 / 2))).not.mpr (by norm_num)
  · have h : L.ω₁ / 2 - (L.ω₁ + L.ω₂) / 2 = (-1 / 2 : ℚ) * L.ω₂ := by push_cast; ring
    rw [h]
    simpa using (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 0) (β := -1 / 2)).not.mpr (by norm_num)
  · have h : L.ω₂ / 2 - (L.ω₁ + L.ω₂) / 2 = (-1 / 2 : ℚ) * L.ω₁ := by push_cast; ring
    rw [h]
    simpa using (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := -1 / 2) (β := 0)).not.mpr (by norm_num)

lemma derivWeierstrassP_eq_zero_of_two_mul_mem (L : PeriodPair) {h : ℂ} (hh : 2 * h ∈ L.lattice) :
    ℘'[L] h = 0 := by
  have heq : ℘'[L] h = ℘'[L] (-h) := by
    have : h = -h + 2 * h := by ring
    conv_lhs => rw [this, L.derivWeierstrassP_add_coe (-h) ⟨2 * h, hh⟩]
  rw [L.derivWeierstrassP_neg] at heq
  exact CharZero.eq_neg_self_iff.mp heq

lemma half_period_dichotomy (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) (hda : ℘'[L] a = 0) :
    2 * a ∈ L.lattice ∧ 3 * ℘[L] a ^ 2 - L.g₂ / 4 ≠ 0 := by
  let h₁ : ℂ := L.ω₁ / 2
  let h₂ : ℂ := L.ω₂ / 2
  let h₃ : ℂ := (L.ω₁ + L.ω₂) / 2
  obtain ⟨nh1, nh2, nh3, d12, d13, d23⟩ := half_periods_props L
  have m1 : 2 * h₁ ∈ L.lattice := by
    rw [show 2 * h₁ = L.ω₁ by dsimp [h₁]; ring]; exact L.ω₁_mem_lattice
  have m2 : 2 * h₂ ∈ L.lattice := by
    rw [show 2 * h₂ = L.ω₂ by dsimp [h₂]; ring]; exact L.ω₂_mem_lattice
  have m3 : 2 * h₃ ∈ L.lattice := by
    rw [show 2 * h₃ = L.ω₁ + L.ω₂ by dsimp [h₃]; ring]
    exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  have hd1 : ℘'[L] h₁ = 0 := derivWeierstrassP_eq_zero_of_two_mul_mem L m1
  have hd2 : ℘'[L] h₂ = 0 := derivWeierstrassP_eq_zero_of_two_mul_mem L m2
  have hd3 : ℘'[L] h₃ = 0 := derivWeierstrassP_eq_zero_of_two_mul_mem L m3
  let e₁ := ℘[L] h₁
  let e₂ := ℘[L] h₂
  let e₃ := ℘[L] h₃
  have r1 : 4 * e₁ ^ 3 - L.g₂ * e₁ - L.g₃ = 0 := by
    have := L.derivWeierstrassP_sq h₁ nh1; rw [hd1] at this; linear_combination -this
  have r2 : 4 * e₂ ^ 3 - L.g₂ * e₂ - L.g₃ = 0 := by
    have := L.derivWeierstrassP_sq h₂ nh2; rw [hd2] at this; linear_combination -this
  have r3 : 4 * e₃ ^ 3 - L.g₂ * e₃ - L.g₃ = 0 := by
    have := L.derivWeierstrassP_sq h₃ nh3; rw [hd3] at this; linear_combination -this
  have ra : 4 * ℘[L] a ^ 3 - L.g₂ * ℘[L] a - L.g₃ = 0 := by
    have := L.derivWeierstrassP_sq a ha; rw [hda] at this; linear_combination -this
  have ne12 : e₁ - e₂ ≠ 0 := by
    refine weierstrassP_ne_of_notMem L nh2 nh1 d12 ?_
    intro hm
    exact d12 (by convert sub_mem hm m2 using 1; dsimp [h₁, h₂]; ring)
  have ne13 : e₁ - e₃ ≠ 0 := by
    refine weierstrassP_ne_of_notMem L nh3 nh1 d13 ?_
    intro hm
    exact d13 (by convert sub_mem hm m3 using 1; dsimp [h₁, h₃]; ring)
  have ne23 : e₂ - e₃ ≠ 0 := by
    refine weierstrassP_ne_of_notMem L nh3 nh2 d23 ?_
    intro hm
    exact d23 (by convert sub_mem hm m3 using 1; dsimp [h₂, h₃]; ring)
  have hg₂_12 : 4 * (e₂ ^ 2 + e₂ * e₁ + e₁ ^ 2) - L.g₂ = 0 := by
    have hsub : (e₂ - e₁) * (4 * (e₂ ^ 2 + e₂ * e₁ + e₁ ^ 2) - L.g₂) = 0 := by
      linear_combination r2 - r1
    exact (mul_eq_zero.mp hsub).resolve_left (fun h => ne12 (by linear_combination -h))
  have hg₂_13 : 4 * (e₃ ^ 2 + e₃ * e₁ + e₁ ^ 2) - L.g₂ = 0 := by
    have hsub : (e₃ - e₁) * (4 * (e₃ ^ 2 + e₃ * e₁ + e₁ ^ 2) - L.g₂) = 0 := by
      linear_combination r3 - r1
    exact (mul_eq_zero.mp hsub).resolve_left (fun h => ne13 (by linear_combination -h))
  have hsum_e : e₁ + e₂ + e₃ = 0 := by
    have hsub : 4 * (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by
      linear_combination hg₂_12 - hg₂_13
    have hne : 4 * (e₂ - e₃) ≠ 0 := mul_ne_zero (by norm_num) ne23
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hcubic : 4 * (℘[L] a - e₁) * (℘[L] a - e₂) * (℘[L] a - e₃) = 0 := by
    linear_combination ra - 4 * (℘[L] a - e₁) * (℘[L] a - e₂) * hsum_e - (℘[L] a - e₁) * hg₂_12 - r1
  have ha_cases : ℘[L] a = e₁ ∨ ℘[L] a = e₂ ∨ ℘[L] a = e₃ := by
    rcases mul_eq_zero.mp hcubic with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num)))
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  have htwo_of_eq : ∀ {h : ℂ}, h ∉ L.lattice → 2 * h ∈ L.lattice → ℘[L] a = ℘[L] h → 2 * a ∈ L.lattice := by
    intro h hh hh2 hP
    have hsig := weierstrassP_sub_eq_sigma L h a hh ha
    rw [hP, sub_self, zero_mul, zero_mul] at hsig
    have hprod0 : sigma L (a - h) * sigma L (a + h) = 0 := neg_eq_zero.mp hsig.symm
    rcases mul_eq_zero.mp hprod0 with hs | hs
    · have hm : a - h ∈ L.lattice := by
        by_contra hnm; exact sigma_ne_zero_of_notMem L hnm hs
      have : 2 * a = ((a - h) + (a - h)) + 2 * h := by ring
      rw [this]; exact add_mem (add_mem hm hm) hh2
    · have hm : a + h ∈ L.lattice := by
        by_contra hnm; exact sigma_ne_zero_of_notMem L hnm hs
      have : 2 * a = ((a + h) + (a + h)) - 2 * h := by ring
      rw [this]; exact sub_mem (add_mem hm hm) hh2
  have hg2_val : L.g₂ = 4 * (e₂ ^ 2 + e₂ * e₁ + e₁ ^ 2) := by linear_combination -hg₂_12
  have he3_val : e₃ = -(e₁ + e₂) := by linear_combination hsum_e
  rcases ha_cases with h | h | h
  · refine ⟨htwo_of_eq nh1 m1 h, ?_⟩
    rw [h, hg2_val]
    have hfact : 3 * e₁ ^ 2 - 4 * (e₂ ^ 2 + e₂ * e₁ + e₁ ^ 2) / 4 = (e₁ - e₂) * (e₁ - e₃) := by
      rw [he3_val]; ring
    rw [hfact]
    exact mul_ne_zero ne12 ne13
  · refine ⟨htwo_of_eq nh2 m2 h, ?_⟩
    rw [h, hg2_val]
    have hfact : 3 * e₂ ^ 2 - 4 * (e₂ ^ 2 + e₂ * e₁ + e₁ ^ 2) / 4 = (e₂ - e₁) * (e₂ - e₃) := by
      rw [he3_val]; ring
    rw [hfact]
    exact mul_ne_zero (fun hd => ne12 (by linear_combination -hd)) ne23
  · refine ⟨htwo_of_eq nh3 m3 h, ?_⟩
    rw [h, hg2_val]
    have hfact : 3 * e₃ ^ 2 - 4 * (e₂ ^ 2 + e₂ * e₁ + e₁ ^ 2) / 4 = (e₃ - e₁) * (e₃ - e₂) := by
      rw [he3_val]; ring
    rw [hfact]
    exact mul_ne_zero (fun hd => ne13 (by linear_combination -hd))
      (fun hd => ne23 (by linear_combination -hd))

lemma second_deriv_weierstrassP (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) :
    deriv ℘'[L] a = 6 * ℘[L] a ^ 2 - L.g₂ / 2 := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := L.lattice))).2
  have hnot_ev_zero : ¬ (℘'[L] =ᶠ[𝓝 a] 0) := by
    intro hev
    have h0 : Set.EqOn ℘'[L] 0 (L.lattice : Set ℂ)ᶜ :=
      L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn ha hev
    have hc : Set.EqOn ℘[L] (fun _ => ℘[L] a) (L.lattice : Set ℂ)ᶜ := by
      refine hopen.eqOn_of_deriv_eq hconn L.differentiableOn_weierstrassP (differentiableOn_const _) ?_ ha rfl
      intro z hz
      rw [L.deriv_weierstrassP, h0 hz, deriv_const]
      rfl
    obtain ⟨b, hb, hPb⟩ := weierstrassP_surjective L (℘[L] a + 1)
    have hEq := hc hb
    dsimp only at hEq
    rw [hEq] at hPb
    have : (1 : ℂ) = 0 := by linear_combination -hPb
    norm_num at this
  have hrel : ∀ z ∈ (L.lattice : Set ℂ)ᶜ,
      2 * ℘'[L] z * deriv ℘'[L] z = (12 * ℘[L] z ^ 2 - L.g₂) * ℘'[L] z := by
    intro z hz
    have hsq_eq : (fun w => ℘'[L] w ^ 2) =ᶠ[𝓝 z] (fun w => 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact L.derivWeierstrassP_sq w hw
    have hdP : HasDerivAt ℘[L] (℘'[L] z) z := by
      simpa [L.deriv_weierstrassP] using (L.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hdP' : HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
      (L.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hl := hdP'.pow 2
    have hr := (((hdP.pow 3).const_mul 4).sub (hdP.const_mul L.g₂)).sub_const L.g₃
    have heq := (hl.congr_of_eventuallyEq hsq_eq.symm).unique hr
    linear_combination heq
  have hP'_ne_nhds : ∀ᶠ z in 𝓝[≠] a, ℘'[L] z ≠ 0 :=
    (L.analyticOnNhd_derivWeierstrassP a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      hnot_ev_zero
  have heq_nhdsNE : ∀ᶠ z in 𝓝[≠] a, deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
    have hmem : ∀ᶠ z in 𝓝[≠] a, z ∈ (L.lattice : Set ℂ)ᶜ :=
      nhdsWithin_le_nhds (hopen.mem_nhds ha)
    filter_upwards [hP'_ne_nhds, hmem] with z hne hz
    have h2 : ℘'[L] z * (2 * deriv ℘'[L] z - (12 * ℘[L] z ^ 2 - L.g₂)) = 0 := by
      linear_combination hrel z hz
    have h3 := (mul_eq_zero.mp h2).resolve_left hne
    linear_combination h3 / 2
  have hana_lhs : ContinuousAt (deriv ℘'[L]) a :=
    (L.analyticOnNhd_derivWeierstrassP a ha).deriv.continuousAt
  have hana_rhs : ContinuousAt (fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2) a :=
    (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP a ha).pow 2)).sub analyticAt_const |>.continuousAt
  exact tendsto_nhds_unique (hana_lhs.tendsto.mono_left nhdsWithin_le_nhds |>.congr' heq_nhdsNE)
    (hana_rhs.tendsto.mono_left nhdsWithin_le_nhds)

lemma weierstrassP_half_period_prod (L : PeriodPair) {a t : ℂ} (ha : a ∉ L.lattice)
    (hda : ℘'[L] a = 0) (ht : t ∉ L.lattice) (hta : t + a ∉ L.lattice) :
    (℘[L] (t + a) - ℘[L] a) * (℘[L] t - ℘[L] a) = 3 * ℘[L] a ^ 2 - L.g₂ / 4 := by
  classical
  obtain ⟨ha2, _⟩ := half_period_dichotomy L ha hda
  let C : ℂ := 3 * ℘[L] a ^ 2 - L.g₂ / 4
  let K : ℂ → ℂ := fun w =>
    if w ∈ L.lattice ∨ w + a ∈ L.lattice then C
    else (℘[L] (w + a) - ℘[L] a) * (℘[L] w - ℘[L] a)
  have hK_per : ∀ (l : L.lattice) (w : ℂ), K (w + l.1) = K w := by
    intro l w
    have hm0 : w + l.1 ∈ L.lattice ↔ w ∈ L.lattice :=
      ⟨fun h => by simpa using sub_mem h l.2, fun h => add_mem h l.2⟩
    have hm1 : (w + l.1) + a ∈ L.lattice ↔ w + a ∈ L.lattice :=
      ⟨fun h => by simpa [add_right_comm] using sub_mem h l.2,
       fun h => by simpa [add_right_comm] using add_mem h l.2⟩
    simp only [K, hm0, hm1]
    split_ifs
    · rfl
    · rw [add_right_comm, L.weierstrassP_add_coe, L.weierstrassP_add_coe]
  have hK_shift : ∀ w : ℂ, K (w - a) = K w := by
    intro w
    have hm0 : w - a ∈ L.lattice ↔ w + a ∈ L.lattice :=
      ⟨fun h => by
        rw [show w + a = (w - a) + 2 * a by ring]
        exact add_mem h ha2,
       fun h => by
        rw [show w - a = (w + a) - 2 * a by ring]
        exact sub_mem h ha2⟩
    have hm1 : (w - a) + a ∈ L.lattice ↔ w ∈ L.lattice := by simp
    simp only [K, hm0, hm1, or_comm]
    split_ifs
    · rfl
    · rw [sub_add_cancel, show w - a = w + a - 2 * a by ring,
        L.weierstrassP_sub_coe (w + a) ⟨2 * a, ha2⟩, mul_comm]
  have hK_diff_zero : DifferentiableAt ℂ K 0 := by
    let f : ℂ → ℂ := fun w => ℘[L] (w + a) - ℘[L] a
    have hf_ana : AnalyticAt ℂ f 0 := by
      have haP : AnalyticAt ℂ ℘[L] (0 + a) := by simpa using L.analyticOnNhd_weierstrassP a ha
      have h1 : AnalyticAt ℂ (fun w => ℘[L] (w + a)) 0 :=
        AnalyticAt.comp (g := ℘[L]) (f := fun w => w + a) haP (analyticAt_id.add analyticAt_const)
      exact h1.sub analyticAt_const
    let ds1 := dslope f 0
    let ds2 := dslope ds1 0
    obtain ⟨p, hp⟩ := hf_ana
    have hp1 : HasFPowerSeriesAt ds1 p.fslope 0 := hp.has_fpower_series_dslope_fslope
    have hp2 : HasFPowerSeriesAt ds2 p.fslope.fslope 0 := hp1.has_fpower_series_dslope_fslope
    have hds2_ana : AnalyticAt ℂ ds2 0 := ⟨p.fslope.fslope, hp2⟩
    have hf0 : f 0 = 0 := by simp [f]
    have hdf0 : deriv f 0 = 0 := by
      have hfd : HasDerivAt f (℘'[L] a) 0 := by
        have hP : HasDerivAt ℘[L] (℘'[L] a) (0 + a) := by
          simpa [L.deriv_weierstrassP] using
            (L.differentiableOn_weierstrassP.differentiableAt
              (L.isClosed_lattice.isOpen_compl.mem_nhds ha)).hasDerivAt
        simpa [f] using (hP.comp 0 ((hasDerivAt_id 0).add_const a)).sub_const (℘[L] a)
      rw [hfd.deriv, hda]
    have hds1_0 : ds1 0 = 0 := by dsimp [ds1]; rw [dslope_same, hdf0]
    have hds2_0 : ds2 0 = C := by
      have hfw_all : ∀ w : ℂ, f w = w ^ 2 * ds2 w := by
        intro w
        by_cases hw0 : w = 0
        · subst hw0; simp [hf0]
        · have h1 : f w - f 0 = w * ds1 w := by
            simpa [ds1, dslope_of_ne _ hw0, slope_def_field] using
              (mul_div_cancel₀ (f w - f 0) hw0).symm
          have h2 : ds1 w - ds1 0 = w * ds2 w := by
            simpa [ds2, dslope_of_ne _ hw0, slope_def_field] using
              (mul_div_cancel₀ (ds1 w - ds1 0) hw0).symm
          rw [hf0, sub_zero] at h1
          rw [hds1_0, sub_zero] at h2
          rw [h1, h2]; ring
      have hds2_deriv_ana : AnalyticAt ℂ (deriv ds2) 0 := hds2_ana.deriv
      have hev_df : deriv f =ᶠ[𝓝 0] fun w => 2 * w * ds2 w + w ^ 2 * deriv ds2 w := by
        filter_upwards [hds2_ana.eventually_analyticAt] with w hw_ana
        have hd_w2 : HasDerivAt (fun x : ℂ => x ^ 2) (2 * w) w := by
          simpa using hasDerivAt_pow 2 w
        have hd_ds2 : HasDerivAt ds2 (deriv ds2 w) w := hw_ana.differentiableAt.hasDerivAt
        have hd_prod : HasDerivAt (fun x => x ^ 2 * ds2 x) (2 * w * ds2 w + w ^ 2 * deriv ds2 w) w :=
          hd_w2.mul hd_ds2
        rw [show f = fun x => x ^ 2 * ds2 x from funext hfw_all]
        exact hd_prod.deriv
      have hd_rhs : HasDerivAt (fun w : ℂ => 2 * w * ds2 w + w ^ 2 * deriv ds2 w) (2 * ds2 0) 0 := by
        have h1 : HasDerivAt (fun w : ℂ => 2 * w) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
        have h2 : HasDerivAt ds2 (deriv ds2 0) 0 := hds2_ana.differentiableAt.hasDerivAt
        have h12 : HasDerivAt (fun w : ℂ => 2 * w * ds2 w) (2 * ds2 0 + 2 * 0 * deriv ds2 0) 0 :=
          h1.mul h2
        have h3 : HasDerivAt (fun w : ℂ => w ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℂ)
        have h4 : HasDerivAt (deriv ds2) (deriv (deriv ds2) 0) 0 :=
          hds2_deriv_ana.differentiableAt.hasDerivAt
        have h34 : HasDerivAt (fun w : ℂ => w ^ 2 * deriv ds2 w) (0 * deriv ds2 0 + 0 ^ 2 * deriv (deriv ds2) 0) 0 :=
          h3.mul h4
        simpa using h12.fun_add h34
      have hd_df : HasDerivAt (deriv f) (2 * ds2 0) 0 :=
        hd_rhs.congr_of_eventuallyEq hev_df
      have hev_P' : deriv f =ᶠ[𝓝 0] fun w => ℘'[L] (w + a) := by
        filter_upwards [(continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
          (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using ha))] with w hw
        have hP : HasDerivAt ℘[L] (℘'[L] (w + a)) (w + a) := by
          simpa [L.deriv_weierstrassP] using
            (L.differentiableOn_weierstrassP.differentiableAt
              (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
        simpa [f] using ((hP.comp w ((hasDerivAt_id w).add_const a)).sub_const (℘[L] a)).deriv
      have hd_P' : HasDerivAt (fun w => ℘'[L] (w + a)) (deriv ℘'[L] a) 0 := by
        have hP' : HasDerivAt ℘'[L] (deriv ℘'[L] a) (0 + a) := by
          simpa using (L.differentiableOn_derivWeierstrassP.differentiableAt
            (L.isClosed_lattice.isOpen_compl.mem_nhds ha)).hasDerivAt
        change HasDerivAt (℘'[L] ∘ fun w => w + a) (deriv ℘'[L] a) 0
        simpa using hP'.comp 0 ((hasDerivAt_id 0).add_const a)
      have heq_2 := (hd_df.congr_of_eventuallyEq hev_P'.symm).unique hd_P'
      rw [second_deriv_weierstrassP L ha] at heq_2
      dsimp [C]
      linear_combination heq_2 / 2
    let φ : ℂ → ℂ := fun w => ds2 w * (1 + w ^ 2 * (℘[L - (0 : ℂ)] w - ℘[L] a))
    have hP0 : DifferentiableAt ℂ ℘[L - (0 : ℂ)] 0 :=
      (L.differentiableOn_weierstrassPExcept 0).differentiableAt
        (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    have hφ_diff : DifferentiableAt ℂ φ 0 :=
      hds2_ana.differentiableAt.mul ((differentiableAt_const 1).add
        ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) 0).mul
          (hP0.sub (differentiableAt_const _))))
    refine hφ_diff.congr_of_eventuallyEq ?_
    have hmem0 : ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
    have hmem1 : (fun w => w + a) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (0 : ℂ) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using ha))
    filter_upwards [hmem0, hmem1] with w hw0 hw1
    by_cases hw_zero : w = 0
    · subst hw_zero
      simp [φ, K, hds2_0]
    · have hwn : w ∉ L.lattice := fun hm => hw0 ⟨hm, hw_zero⟩
      have hP : ℘[L - (0 : ℂ)] w = ℘[L] w - 1 / w ^ 2 := by
        simpa [sub_eq_add_neg] using L.weierstrassPExcept_def 0 w
      have hfw : f w = w ^ 2 * ds2 w := by
        have h1 : f w - f 0 = w * ds1 w := by
          simpa [ds1, dslope_of_ne _ hw_zero, slope_def_field] using
            (mul_div_cancel₀ (f w - f 0) hw_zero).symm
        have h2 : ds1 w - ds1 0 = w * ds2 w := by
          simpa [ds2, dslope_of_ne _ hw_zero, slope_def_field] using
            (mul_div_cancel₀ (ds1 w - ds1 0) hw_zero).symm
        rw [hf0, sub_zero] at h1
        rw [hds1_0, sub_zero] at h2
        rw [h1, h2]; ring
      have heq : 1 + w ^ 2 * (℘[L - (0 : ℂ)] w - ℘[L] a) = w ^ 2 * (℘[L] w - ℘[L] a) := by
        rw [hP]; field_simp [hw_zero]; ring
      have hw1' : w + a ∉ L.lattice := hw1
      dsimp only [K, φ]
      rw [if_neg (not_or.mpr ⟨hwn, hw1'⟩), heq]
      change (℘[L] (w + a) - ℘[L] a) * (℘[L] w - ℘[L] a) = ds2 w * (w ^ 2 * (℘[L] w - ℘[L] a))
      rw [show ℘[L] (w + a) - ℘[L] a = f w from rfl, hfw]
      ring
  have hK_diff : Differentiable ℂ K := by
    intro w
    by_cases hw0 : w ∈ L.lattice
    · have hd0 : DifferentiableAt ℂ K ((fun y => y - w) w) := by simpa using hK_diff_zero
      have heq : K =ᶠ[𝓝 w] fun y => K (y - w) :=
        Eventually.of_forall fun y => by simpa using (hK_per ⟨w, hw0⟩ (y - w))
      exact (DifferentiableAt.comp (g := K) (f := fun y => y - w) w hd0
        (differentiableAt_id.sub_const w)).congr_of_eventuallyEq heq
    · by_cases hw1 : w + a ∈ L.lattice
      · have hd0 : DifferentiableAt ℂ K ((fun y => y - w) w) := by simpa using hK_diff_zero
        have heq : K =ᶠ[𝓝 w] fun y => K (y - w) :=
          Eventually.of_forall fun y => by
            have h1 := hK_per ⟨w + a, hw1⟩ (y - w)
            have h2 := hK_shift (y + a)
            rw [show y - w + (w + a) = y + a by ring] at h1
            rw [add_sub_cancel_right] at h2
            exact h2.trans h1
        exact (DifferentiableAt.comp (g := K) (f := fun y => y - w) w hd0
          (differentiableAt_id.sub_const w)).congr_of_eventuallyEq heq
      · have hmem0 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 w := L.isClosed_lattice.isOpen_compl.mem_nhds hw0
        have hmem1 : (fun y => y + a) ⁻¹' (L.lattice : Set ℂ)ᶜ ∈ 𝓝 w :=
          (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
            (L.isClosed_lattice.isOpen_compl.mem_nhds hw1)
        have hmem1' : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (w + a) :=
          L.isClosed_lattice.isOpen_compl.mem_nhds hw1
        have hPw : DifferentiableAt ℂ ℘[L] w :=
          L.differentiableOn_weierstrassP.differentiableAt hmem0
        have hPwa : DifferentiableAt ℂ (fun y => ℘[L] (y + a)) w :=
          (L.differentiableOn_weierstrassP.differentiableAt hmem1').comp w
            (differentiableAt_id.add (differentiableAt_const a))
        have hd : DifferentiableAt ℂ (fun y => (℘[L] (y + a) - ℘[L] a) * (℘[L] y - ℘[L] a)) w :=
          (hPwa.sub (differentiableAt_const _)).mul (hPw.sub (differentiableAt_const _))
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [hmem0, hmem1] with y hy0 hy1
        have hy0' : y ∉ L.lattice := hy0
        have hy1' : y + a ∉ L.lattice := hy1
        simp [K, hy0', hy1']
  have hbd : Bornology.IsBounded (Set.range K) :=
    (IsZLattice.isCompact_range_of_periodic L.lattice K hK_diff.continuous
      fun z w hw => hK_per ⟨w, hw⟩ z).isBounded
  have hKt := hK_diff.apply_eq_apply_of_bounded hbd t 0
  have hK0 : K 0 = C := if_pos (Or.inl (zero_mem _))
  rw [hK0] at hKt
  simpa [K, ht, hta, C] using hKt

end HalfPeriod

end OMA.P_mo_180381

open PeriodPair OMA.P_mo_180381 in
theorem OMA.solution : type_of% @OMA.S_mo_180381.main := by
  refine ⟨weierstrassP_surjective, ?_, ?_⟩
  · intro L a ha hda t ht hslit
    have hne0 : sigma L (t - a) / sigma L (t + a) ≠ 0 :=
      Complex.slitPlane_ne_zero hslit
    have hs1_ne : sigma L (t - a) ≠ 0 := fun h => hne0 (by simp [h])
    have hs2_ne : sigma L (t + a) ≠ 0 := fun h => hne0 (by simp [h])
    have hsub : t - a ∉ L.lattice := fun hm => hs1_ne (sigma_eq_zero_of_mem L hm)
    have hadd : t + a ∉ L.lattice := fun hm => hs2_ne (sigma_eq_zero_of_mem L hm)
    have hsig1 : HasDerivAt (fun w => sigma L (w - a)) (zeta L (t - a) * sigma L (t - a)) t := by
      change HasDerivAt (sigma L ∘ fun w => w - a) (zeta L (t - a) * sigma L (t - a)) t
      simpa using (hasDerivAt_sigma L hsub).comp t ((hasDerivAt_id t).sub_const a)
    have hsig2 : HasDerivAt (fun w => sigma L (w + a)) (zeta L (t + a) * sigma L (t + a)) t := by
      change HasDerivAt (sigma L ∘ fun w => w + a) (zeta L (t + a) * sigma L (t + a)) t
      simpa using (hasDerivAt_sigma L hadd).comp t ((hasDerivAt_id t).add_const a)
    have hdiv : HasDerivAt (fun w => sigma L (w - a) / sigma L (w + a))
        ((zeta L (t - a) * sigma L (t - a) * sigma L (t + a) -
          sigma L (t - a) * (zeta L (t + a) * sigma L (t + a))) / sigma L (t + a) ^ 2) t :=
      hsig1.div hsig2 hs2_ne
    have hlog := hdiv.clog hslit
    have hlin : HasDerivAt (fun w : ℂ => 2 * zeta L a * w) (2 * zeta L a) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * zeta L a)
    have htot := (hlin.fun_add hlog).div_const (℘'[L] a)
    refine htot.congr_deriv ?_
    have hzeta_id := zeta_sub_sub_add L ha ht hsub hadd
    have hpt_ne : ℘[L] t - ℘[L] a ≠ 0 := weierstrassP_ne_of_notMem L ha ht hsub hadd
    have hlog_simp :
        ((zeta L (t - a) * sigma L (t - a) * sigma L (t + a) -
          sigma L (t - a) * (zeta L (t + a) * sigma L (t + a))) / sigma L (t + a) ^ 2) /
          (sigma L (t - a) / sigma L (t + a)) = zeta L (t - a) - zeta L (t + a) := by
      field_simp [hs1_ne, hs2_ne]
    rw [hlog_simp]
    have hsum_eq : 2 * zeta L a + (zeta L (t - a) - zeta L (t + a)) =
        ℘'[L] a / (℘[L] t - ℘[L] a) := by
      linear_combination hzeta_id
    rw [hsum_eq]
    field_simp [hda, hpt_ne]
  · intro L a ha hda t ht hta
    obtain ⟨ha2, hden_ne⟩ := half_period_dichotomy L ha hda
    have hsub : t - a ∉ L.lattice := by
      intro hm
      exact hta (by rw [show t + a = (t - a) + 2 * a by ring]; exact add_mem hm ha2)
    have hpt_ne : ℘[L] t - ℘[L] a ≠ 0 := weierstrassP_ne_of_notMem L ha ht hsub hta
    have hprod := weierstrassP_half_period_prod L ha hda ht hta
    have hzeta : HasDerivAt (fun w => zeta L (w + a)) (-℘[L] (t + a)) t := by
      change HasDerivAt (zeta L ∘ fun w => w + a) (-℘[L] (t + a)) t
      simpa using (hasDerivAt_zeta L hta).comp t ((hasDerivAt_id t).add_const a)
    have hlin : HasDerivAt (fun w : ℂ => ℘[L] a * w) (℘[L] a) t := by
      simpa using (hasDerivAt_id t).const_mul (℘[L] a)
    have htot := ((hzeta.fun_add hlin).fun_neg).div_const (3 * ℘[L] a ^ 2 - L.g₂ / 4)
    refine htot.congr_deriv ?_
    have hcalc : -(-℘[L] (t + a) + ℘[L] a) = ℘[L] (t + a) - ℘[L] a := by ring
    rw [hcalc]
    have hdiv : (℘[L] (t + a) - ℘[L] a) / (3 * ℘[L] a ^ 2 - L.g₂ / 4) =
        1 / (℘[L] t - ℘[L] a) := by
      rw [div_eq_div_iff hden_ne hpt_ne, one_mul, hprod]
    exact hdiv
