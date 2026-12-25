import OMAStatements.S_mo_258540

open OMA.S_mo_258540

namespace OMA.P258540

open WittVector

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem logMap_apply (m : ℕ) (x : WittVector p k) :
    logMap p k m x = x - (p : WittVector p k) ^ (m - 1) * frobenius x := rfl

variable [IsAlgClosed k]

theorem eq_p_mul (x : WittVector p k) (h : x.coeff 0 = 0) : ∃ y, x = p * y := by
  have := (mem_span_p_iff_coeff_zero_eq_zero x).2 h
  exact Ideal.mem_span_singleton.1 this

theorem p_ne : (p : WittVector p k) ≠ 0 := (WittVector.irreducible p).ne_zero

theorem haus (x : WittVector p k) (h : ∀ n : ℕ, ∃ y, x = (p : WittVector p k) ^ n * y) : x = 0 := by
  ext n
  obtain ⟨y, hy⟩ := h (n + 1)
  have := (mem_span_p_pow_iff_le_coeff_eq_zero x (n + 1)).1 (Ideal.mem_span_singleton.2 ⟨y, hy⟩) n (Nat.lt_succ_self n)
  rw [this, zero_coeff]

theorem prec (u : ℕ → WittVector p k) : ∃ L : WittVector p k, ∀ n : ℕ, ∃ y,
    (∑ i ∈ Finset.range n, (p : WittVector p k) ^ i * u i) - L = (p : WittVector p k) ^ n * y := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {(p : WittVector p k)}) (M := WittVector p k)
    inferInstance (f := fun n => ∑ i ∈ Finset.range n, (p : WittVector p k) ^ i * u i) (by
      intro m n hmn
      rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, ← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      refine Finset.dvd_sum fun i hi => ?_
      exact Dvd.dvd.mul_right (pow_dvd_pow _ (Finset.mem_Ico.1 hi).1) _)
  refine ⟨L, fun n => ?_⟩
  have h := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  exact h

/-- successive approximation -/
theorem surj_of_approx (T : WittVector p k →+ WittVector p k)
    (hT : ∀ (n : ℕ) x, T ((p : WittVector p k) ^ n * x) = (p : WittVector p k) ^ n * T x)
    (h : ∀ w, ∃ x y, w = T x + p * y) : Function.Surjective T := by
  intro w
  choose f g hfg using h
  let r : ℕ → WittVector p k := fun n => Nat.rec w (fun _ z => g z) n
  have hr : ∀ n, r n = T (f (r n)) + p * r (n + 1) := fun n => hfg (r n)
  have hsum : ∀ n, w = T (∑ i ∈ Finset.range n, (p : WittVector p k) ^ i * f (r i)) + (p : WittVector p k) ^ n * r n := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, hT]
      calc w = _ := ih
        _ = _ := by
          conv_lhs => rw [hr n]
          ring
  obtain ⟨L, hL⟩ := prec (fun i => f (r i))
  refine ⟨L, ?_⟩
  have h0 : w - T L = 0 := by
    apply haus
    intro n
    obtain ⟨y, hy⟩ := hL n
    refine ⟨T y + r n, ?_⟩
    have h1 : T (∑ i ∈ Finset.range n, (p : WittVector p k) ^ i * f (r i)) - T L = (p : WittVector p k) ^ n * T y := by
      rw [← map_sub, hy, hT]
    linear_combination hsum n + h1
  exact (sub_eq_zero.1 h0).symm

theorem log_pow (m n : ℕ) (x : WittVector p k) :
    logMap p k m ((p : WittVector p k) ^ n * x) = (p : WittVector p k) ^ n * logMap p k m x := by
  simp only [logMap_apply, map_mul, map_pow, map_natCast]
  ring

theorem coeff_zero_sub (x y : WittVector p k) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (constantCoeff : WittVector p k →+* k) x y

theorem surj_one : Function.Surjective (logMap p k 1) := by
  apply surj_of_approx _ (log_pow 1)
  intro w
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ : ∃ a : k, a - a ^ p = w.coeff 0 := by
    have hd : (Polynomial.X ^ p - Polynomial.X + Polynomial.C (w.coeff 0) : Polynomial k).degree ≠ 0 := by
      have h1 : (Polynomial.X ^ p - Polynomial.X + Polynomial.C (w.coeff 0) : Polynomial k).natDegree = p := by
        have h3 : (Polynomial.X ^ p - Polynomial.X + Polynomial.C (w.coeff 0) : Polynomial k) =
            Polynomial.X ^ p + (Polynomial.C (w.coeff 0) - Polynomial.X) := by ring
        rw [h3]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
        rw [Polynomial.natDegree_X_pow]
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        exact max_lt (by omega) hp
      intro h2
      have h4 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h2.le
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hd
    refine ⟨a, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at ha
    linear_combination -ha
  obtain ⟨y, hy⟩ := eq_p_mul (w - logMap p k 1 (teichmuller p a)) (by
    rw [coeff_zero_sub, logMap_apply, coeff_zero_sub, Nat.sub_self, pow_zero, one_mul, coeff_frobenius_charP,
      teichmuller_coeff_zero, ha, sub_self])
  exact ⟨teichmuller p a, y, by linear_combination hy⟩

theorem bij_big (m : ℕ) (hm : 1 < m) : Function.Bijective (logMap p k m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have hs : ∀ x : WittVector p k, logMap p k (j + 2) x = x - p * ((p : WittVector p k) ^ j * frobenius x) := by
    intro x
    rw [logMap_apply, show j + 2 - 1 = j + 1 by omega]
    ring
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hs] at hx
    apply haus
    intro n
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨(p : WittVector p k) ^ j * frobenius y, ?_⟩
      have h2 : frobenius x = (p : WittVector p k) ^ n * frobenius y := by
        conv_lhs => rw [hy]
        simp only [map_mul, map_pow, map_natCast]
      rw [h2] at hx
      linear_combination hx
  · apply surj_of_approx _ (log_pow _)
    intro w
    exact ⟨w, (p : WittVector p k) ^ j * frobenius w, by rw [hs]; ring⟩

theorem mem_ker_one (x : WittVector p k) : x ∈ (logMap p k 1).ker ↔ frobenius x = x := by
  rw [AddMonoidHom.mem_ker, logMap_apply, Nat.sub_self, pow_zero, one_mul, sub_eq_zero, eq_comm]

theorem ker_equiv : Nonempty ((logMap p k 1).ker ≃+ ℤ_[p]) := by
  let i : ZMod p →+* k := ZMod.castHom dvd_rfl k
  let f : WittVector p (ZMod p) →+* WittVector p k := WittVector.map i
  have hf : Function.Injective f := map_injective i i.injective
  have hmem : ∀ x, f x ∈ (logMap p k 1).ker := by
    intro x
    rw [mem_ker_one]
    ext n
    rw [coeff_frobenius_charP, map_coeff, ← map_pow, ZMod.pow_card]
  have hsurj : ∀ y ∈ (logMap p k 1).ker, ∃ x, f x = y := by
    intro y hy
    rw [mem_ker_one] at hy
    have h1 : ∀ n, ∃ a : ZMod p, i a = y.coeff n := by
      intro n
      have h2 : y.coeff n ^ p = y.coeff n := by
        rw [← coeff_frobenius_charP, hy]
      letI : Algebra (ZMod p) k := ZMod.algebra k p
      have h3 : y.coeff n ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).2 h2
      have h4 : (⊥ : Subfield k) ≤ i.fieldRange := bot_le
      exact h4 h3
    choose a ha using h1
    refine ⟨WittVector.mk p a, ?_⟩
    ext n
    rw [map_coeff, coeff_mk, ha]
  let g : WittVector p (ZMod p) →+ (logMap p k 1).ker := f.toAddMonoidHom.codRestrict _ hmem
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      exact hf (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨x, hx⟩ := hsurj y.1 y.2
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨(AddEquiv.ofBijective g hg).symm.trans (WittVector.equiv p).toAddEquiv⟩

theorem quot_equiv : Nonempty ((logMap p k 1).ker ⧸ (nsmulAddMonoidHom (α := (logMap p k 1).ker) p).range ≃+ ZMod p) := by
  obtain ⟨e⟩ := ker_equiv (p := p) (k := k)
  let q : (logMap p k 1).ker →+ ZMod p := (PadicInt.toZMod (p := p)).toAddMonoidHom.comp e.toAddMonoidHom
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) a
    exact ⟨e.symm z, by change PadicInt.toZMod (e (e.symm z)) = a; rw [e.apply_symm_apply, hz]⟩
  have hk : (nsmulAddMonoidHom (α := (logMap p k 1).ker) p).range = q.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    change _ ↔ PadicInt.toZMod (e x) = 0
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨e y, ?_⟩
      change e (p • y) = _
      rw [map_nsmul, nsmul_eq_mul]
    · rintro ⟨z, hz⟩
      refine ⟨e.symm z, ?_⟩
      apply e.injective
      change e (p • e.symm z) = _
      rw [map_nsmul, nsmul_eq_mul, e.apply_symm_apply, hz]
  rw [hk]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective q hq⟩

theorem frob_teich (a : k) : frobenius (teichmuller p a) = (teichmuller p a) ^ p := by
  rw [← map_pow]
  ext n
  rw [coeff_frobenius_charP]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [teichmuller_coeff_zero, teichmuller_coeff_zero]
  · rw [teichmuller_coeff_pos _ _ _ hn, teichmuller_coeff_pos _ _ _ hn, zero_pow (Fact.out : p.Prime).ne_zero]

/-- if `z` is congruent to 1 and `phi z = z ^ p` then `z = 1` -/
theorem one_of_cong (z : WittVector p k) (h0 : z.coeff 0 = 1) (h : frobenius z = z ^ p) : z = 1 := by
  have key : ∀ n : ℕ, ∃ y, z - 1 = (p : WittVector p k) ^ (n + 1) * y := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hy⟩ := eq_p_mul (z - 1) (by rw [coeff_zero_sub, h0, one_coeff_zero, sub_self])
      exact ⟨y, by rw [hy]; ring⟩
    | succ n ih =>
      have h1 : ((p : WittVector p k) ^ (n + 1)) ∣ z - 1 := ih
      have h2 : (p : WittVector p k) ^ (n + 1 + 1) ∣ z ^ p - 1 ^ p := by
        obtain ⟨y, hy⟩ := h1
        have hz : z = 1 + (p : WittVector p k) ^ (n + 1) * y := by linear_combination hy
        obtain ⟨c, hc⟩ := Polynomial.powAddExpansion (1 : WittVector p k) ((p : WittVector p k) ^ (n + 1) * y) p
        refine ⟨y + c * (p : WittVector p k) ^ n * y ^ 2, ?_⟩
        rw [hz, hc]
        simp only [one_pow]
        ring
      rw [one_pow, ← h] at h2
      obtain ⟨y, hy⟩ := h2
      obtain ⟨y', rfl⟩ := (frobenius_bijective p k).2 y
      refine ⟨y', (frobenius_bijective p k).1 ?_⟩
      rw [map_sub, map_one, hy]
      simp only [map_mul, map_pow, map_natCast]
  rw [← sub_eq_zero]
  apply haus
  intro n
  obtain ⟨y, hy⟩ := key n
  exact ⟨p * y, by rw [hy]; ring⟩

theorem eq_teich (x : WittVector p k) (h0 : x.coeff 0 ≠ 0) (h : frobenius x = x ^ p) :
    x = teichmuller p (x.coeff 0) := by
  let t : WittVector p k := teichmuller p (x.coeff 0)
  let s : WittVector p k := teichmuller p (x.coeff 0)⁻¹
  have hts : t * s = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  have hz : x * s = 1 := by
    apply one_of_cong
    · rw [mul_coeff_zero, teichmuller_coeff_zero, mul_inv_cancel₀ h0]
    · rw [map_mul, h, frob_teich, mul_pow]
  calc x = x * s * t := by linear_combination -x * hts
    _ = t := by rw [hz, one_mul]

theorem mem_strict (x : (WittVector p k)ˣ) :
    x ∈ strictUnits p k ↔ frobenius (x : WittVector p k) = (x : WittVector p k) ^ p := by
  change Units.map _ x = x ^ p ↔ _
  rw [Units.ext_iff]
  rfl

theorem unit_coeff (x : (WittVector p k)ˣ) : (x : WittVector p k).coeff 0 ≠ 0 := by
  have h := congrArg (fun y : WittVector p k => y.coeff 0) x.mul_inv
  simp only [mul_coeff_zero, one_coeff_zero] at h
  exact left_ne_zero_of_mul_eq_one h

theorem strict_iff (x : (WittVector p k)ˣ) :
    x ∈ strictUnits p k ↔ ∃ a : k, a ≠ 0 ∧ (x : WittVector p k) = teichmuller p a := by
  rw [mem_strict]
  constructor
  · intro h
    exact ⟨_, unit_coeff x, eq_teich _ (unit_coeff x) h⟩
  · rintro ⟨a, -, ha⟩
    rw [ha, frob_teich]

theorem strict_bij : Function.Bijective (fun x : strictUnits p k => x ^ p) := by
  constructor
  · intro x y hxy
    have h1 : (x.1 : WittVector p k) ^ p = (y.1 : WittVector p k) ^ p := by
      have := congrArg (fun z : strictUnits p k => ((z.1 : (WittVector p k)ˣ) : WittVector p k)) hxy
      simpa using this
    rw [← (mem_strict x.1).1 x.2, ← (mem_strict y.1).1 y.2] at h1
    exact Subtype.ext (Units.ext ((frobenius_bijective p k).1 h1))
  · intro x
    obtain ⟨a, ha0, ha⟩ := (strict_iff x.1).1 x.2
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow (Fact.out : p.Prime).ne_zero] at hb
      exact ha0 hb.symm
    let y : (WittVector p k)ˣ := Units.map (teichmuller p : k →* WittVector p k) (Units.mk0 b hb0)
    have hy : y ∈ strictUnits p k := (strict_iff y).2 ⟨b, hb0, rfl⟩
    refine ⟨⟨y, hy⟩, Subtype.ext (Units.ext ?_)⟩
    change (teichmuller p b) ^ p = (x.1 : WittVector p k)
    rw [ha, ← map_pow, hb]

end

end OMA.P258540

theorem OMA.solution : type_of% @OMA.S_mo_258540.main := by
  intro p _ k _ _ _
  refine ⟨⟨OMA.P258540.strict_iff, OMA.P258540.strict_bij⟩,
    ⟨OMA.P258540.surj_one, OMA.P258540.ker_equiv, ?_, OMA.P258540.quot_equiv⟩, OMA.P258540.bij_big⟩
  intro x hx
  apply Subtype.ext
  have h : (p : WittVector p k) * x.1 = 0 := by
    have := congrArg Subtype.val hx
    simpa [nsmul_eq_mul] using this
  exact (mul_eq_zero.1 h).resolve_left OMA.P258540.p_ne
