import OMAStatements.S_mo_296788

/-!
# Algebraic versus holomorphic de Rham complex on the multiplicative group

Source: https://mathoverflow.net/questions/296788
Credit: @Kay0k1
-/

namespace Mo296788

open OMA.S_mo_296788 Complex

lemma punct_open : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton

lemma const_of_zero (F : ℂ → ℂ) (h : ∀ z : ℂ, z ≠ 0 → HasDerivAt F 0 z)
    (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) : F z = F w := by
  have hd : ∀ t : ℂ, HasDerivAt (fun s => F (exp s)) 0 t := by
    intro t
    have := (h (exp t) (exp_ne_zero t)).comp t (hasDerivAt_exp t)
    rw [zero_mul] at this
    exact this
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (log z) (log w)
  simpa [exp_log hz, exp_log hw] using hc

lemma unique_res (f : ℂ → ℂ) (c1 c2 : ℂ) (h1 : HolExact (fun z => f z - c1 / z))
    (h2 : HolExact (fun z => f z - c2 / z)) : c1 = c2 := by
  obtain ⟨F1, h1⟩ := h1
  obtain ⟨F2, h2⟩ := h2
  have hd : ∀ t : ℂ, HasDerivAt (fun s => F2 (exp s) - F1 (exp s) - (c1 - c2) * s) 0 t := by
    intro t
    have hne := exp_ne_zero t
    have a2 := (h2 (exp t) hne).comp t (hasDerivAt_exp t)
    have a1 := (h1 (exp t) hne).comp t (hasDerivAt_exp t)
    have := (a2.sub a1).sub ((hasDerivAt_id t).const_mul (c1 - c2))
    have e : (f (exp t) - c2 / exp t) * exp t - (f (exp t) - c1 / exp t) * exp t
        - (c1 - c2) * 1 = 0 := by
      field_simp
      ring
    rw [e] at this
    exact this
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (2 * Real.pi * I) 0
  simp only [exp_two_pi_mul_I, exp_zero, mul_zero, sub_zero] at hc
  have h0 : (c1 - c2) * (2 * Real.pi * I) = 0 := by linear_combination -hc
  have := (mul_eq_zero.mp h0).resolve_right two_pi_I_ne_zero
  exact sub_eq_zero.mp this

lemma entire_primitive (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    ∃ G : ℂ → ℂ, ∀ z, HasDerivAt G (g z) z := by
  have h := hg.isExactOn_univ
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun z => hG z (Set.mem_univ z)⟩

lemma exists_res (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {0}ᶜ) :
    ∃ c : ℂ, HolExact (fun z => f z - c / z) := by
  have hfa : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (punct_open.mem_nhds hz)
  set g : ℂ → ℂ := fun w => f (exp w) * exp w with hg
  have hgd : Differentiable ℂ g := fun w =>
    ((hfa _ (exp_ne_zero w)).comp w differentiableAt_exp).mul differentiableAt_exp
  obtain ⟨G, hG⟩ := entire_primitive g hgd
  set T : ℂ := 2 * Real.pi * I with hT
  have hper : ∀ w, g (w + T) = g w := by
    intro w
    simp only [hg, hT, exp_periodic w]
  have hshift : ∀ w, HasDerivAt (fun s => G (s + T) - G s) 0 w := by
    intro w
    have := ((hG (w + T)).comp_add_const w T).sub (hG w)
    rw [hper, sub_self] at this
    exact this
  set c : ℂ := (G T - G 0) / T with hc
  have hT0 : T ≠ 0 := two_pi_I_ne_zero
  have hGT : ∀ w, G (w + T) = G w + c * T := by
    intro w
    have h := is_const_of_deriv_eq_zero (fun t => (hshift t).differentiableAt)
      (fun t => (hshift t).deriv) w 0
    simp only [zero_add] at h
    rw [hc, div_mul_cancel₀ _ hT0]
    linear_combination h
  set P : ℂ → ℂ := fun w => G w - c * w with hP
  have hPper : Function.Periodic P T := by
    intro w
    simp only [hP, hGT]
    ring
  have hPexp : ∀ u v : ℂ, exp u = exp v → P u = P v := by
    intro u v huv
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp huv
    rw [hn, ← hT]
    exact hPper.int_mul n v
  refine ⟨c, fun z => P (log z), fun z hz => ?_⟩
  have hlog : HasDerivAt (fun y => log (y / z) + log z) z⁻¹ z := by
    have h1 : HasDerivAt (fun y : ℂ => y / z) z⁻¹ z := by
      simpa using (hasDerivAt_id z).div_const z
    have h2 : (z / z) ∈ slitPlane := by
      rw [div_self hz]
      exact one_mem_slitPlane
    have h3 := (h1.clog h2).add_const (log z)
    simpa [div_self hz] using h3
  have hval : log (z / z) + log z = log z := by
    rw [div_self hz, log_one, zero_add]
  have hPd : HasDerivAt P (g (log z) - c) (log (z / z) + log z) := by
    rw [hval]
    have := (hG (log z)).sub ((hasDerivAt_id (log z)).const_mul c)
    rw [mul_one] at this
    exact this
  have hcomp := hPd.comp z hlog
  have heq : (fun y => P (log y)) =ᶠ[nhds z] (P ∘ fun y => log (y / z) + log z) := by
    filter_upwards [punct_open.mem_nhds hz] with y hy
    apply hPexp
    rw [exp_add, exp_log (div_ne_zero hy hz), exp_log hz, exp_log hy, div_mul_cancel₀ y hz]
  have hfin := hcomp.congr_of_eventuallyEq heq
  have e : (g (log z) - c) * z⁻¹ = f z - c / z := by
    simp only [hg, exp_log hz]
    field_simp
  rw [e] at hfin
  exact hfin

noncomputable def prim (a : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  (a.erase (-1)).sum fun n c => Finsupp.single (n + 1) (c / ((n : ℂ) + 1))

lemma prim_apply (a : ℤ →₀ ℂ) (n : ℤ) :
    prim a (n + 1) = (a.erase (-1)) n / ((n : ℂ) + 1) := by
  classical
  unfold prim
  rw [Finsupp.sum_apply, Finsupp.sum]
  rw [Finset.sum_eq_single n]
  · rw [Finsupp.single_eq_same]
  · intro m _ hm
    rw [Finsupp.single_eq_of_ne]
    omega
  · intro h
    rw [Finsupp.notMem_support_iff.mp h]
    simp

lemma alg_iff (a : ℤ →₀ ℂ) : AlgExact a ↔ a (-1) = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    have := hb (-1)
    simpa using this
  · intro h
    refine ⟨prim a, fun n => ?_⟩
    rw [prim_apply]
    by_cases hn : n = -1
    · subst hn
      simp [h]
    · have hne : (n : ℂ) + 1 ≠ 0 := by
        intro h0
        apply hn
        have : ((n + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h0
        have := Int.cast_eq_zero.mp this
        omega
      rw [Finsupp.erase_ne hn]
      field_simp

lemma hol_of_zero (a : ℤ →₀ ℂ) (h : a (-1) = 0) : HolExact (ev a) := by
  refine ⟨fun z => ∑ n ∈ a.support, a n / ((n : ℂ) + 1) * z ^ (n + 1), fun z hz => ?_⟩
  unfold ev Finsupp.sum
  apply HasDerivAt.fun_sum
  intro n hn
  have hn1 : n ≠ -1 := by
    intro e
    rw [e] at hn
    exact (Finsupp.mem_support_iff.mp hn) h
  have hne : (n : ℂ) + 1 ≠ 0 := by
    intro h0
    apply hn1
    have : ((n + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h0
    have := Int.cast_eq_zero.mp this
    omega
  have hd := (hasDerivAt_zpow (n + 1) z (Or.inl hz)).const_mul (a n / ((n : ℂ) + 1))
  have e : a n / ((n : ℂ) + 1) * ((((n + 1 : ℤ)) : ℂ) * z ^ (n + 1 - 1)) = a n * z ^ n := by
    rw [add_sub_cancel_right]
    push_cast
    field_simp
  rw [e] at hd
  exact hd

lemma ev_erase (a : ℤ →₀ ℂ) (z : ℂ) : ev (a.erase (-1)) z = ev a z - a (-1) / z := by
  have h : a = Finsupp.single (-1) (a (-1)) + a.erase (-1) := (Finsupp.single_add_erase _ _).symm
  have e : ev a z = a (-1) * z ^ (-1 : ℤ) + ev (a.erase (-1)) z := by
    unfold ev
    conv_lhs => rw [h]
    rw [Finsupp.sum_add_index', Finsupp.sum_single_index]
    · simp
    · simp
    · intro n x y
      ring
  rw [e, zpow_neg_one, div_eq_mul_inv]
  ring

lemma residue (a : ℤ →₀ ℂ) : HolExact (fun z => ev a z - a (-1) / z) := by
  have h := hol_of_zero (a.erase (-1)) Finsupp.erase_same
  have e : ev (a.erase (-1)) = fun z => ev a z - a (-1) / z := funext (ev_erase a)
  rwa [e] at h

lemma hol_iff (a : ℤ →₀ ℂ) : HolExact (ev a) ↔ a (-1) = 0 := by
  constructor
  · intro h
    have h0 : HolExact (fun z => ev a z - 0 / z) := by simpa using h
    exact unique_res (ev a) _ _ (residue a) h0
  · exact hol_of_zero a

end Mo296788

theorem OMA.solution : type_of% @OMA.S_mo_296788.main := by
  refine ⟨fun f hf => ?_, Mo296788.const_of_zero,
    fun a => ⟨Mo296788.alg_iff a, Mo296788.hol_iff a⟩, Mo296788.residue⟩
  obtain ⟨c, hc⟩ := Mo296788.exists_res f hf
  exact ⟨c, hc, fun c' hc' => Mo296788.unique_res f c' c hc' hc⟩
