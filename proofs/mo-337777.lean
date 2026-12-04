import OMAStatements.S_mo_337777
open OMA.S_mo_337777
open Polynomial

lemma mo_residue {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) (s : V.decompositionSubgroup K)
    (hs : s ∈ V.inertiaSubgroup K) (x : V) :
    IsLocalRing.residue V (s • x) = IsLocalRing.residue V x := by
  change s • IsLocalRing.residue V x = IsLocalRing.residue V x
  have h : (MulSemiringAction.toRingAut _ (IsLocalRing.ResidueField V)) s = 1 := hs
  exact DFunLike.congr_fun h _

lemma mo_diff {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (x y t : L) (hx : x ^ (p ^ 2) * (x - 1) = t) (hy : y ^ (p ^ 2) * (y - 1) = t)
    (hxy : y ≠ x) :
    (y - x) ^ (p ^ 2 - 1) * (y - 1) = - x ^ (p ^ 2) := by
  have hp := (Fact.out : p.Prime).pos
  have hqpos : 0 < p ^ 2 := pow_pos hp _
  have hq : p ^ 2 - 1 + 1 = p ^ 2 := by omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  calc
    _ = (y - x) ^ (p ^ 2) * (y - 1) := by
      rw [mul_right_comm, ← pow_succ, hq]
    _ = _ := by
      rw [sub_pow_char_pow]
      linear_combination hy - hx

lemma mo_integral {L : Type*} [Field L] (V : ValuationSubring L) (q : ℕ)
    (x t : L) (ht : V.valuation t < 1) (hx : x ^ q * (x - 1) = t) : x ∈ V := by
  rw [← V.valuation_le_one_iff]
  apply le_of_not_gt
  intro h
  have hval : V.valuation (x - 1) = V.valuation x :=
    V.valuation.map_sub_eq_of_lt_left (by simpa using h)
  have he := congrArg V.valuation hx
  rw [map_mul, map_pow, hval, ← pow_succ] at he
  exact (not_lt_of_ge (he ▸ one_le_pow₀ h.le)) ht

lemma mo_affine {R : Type*} [Field R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (f : ℕ → R) (u : R) (h0 : f 0 = 0) (hq : f (p ^ 2) = 0)
    (hs : ∀ n, f (n + 1) = u * f n + 1) : f p = 0 := by
  have h (n : ℕ) : (u - 1) * f n = u ^ n - 1 := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hs, pow_succ]
      linear_combination u * ih
  have hu : u ^ (p ^ 2) = 1 := by
    have H := h (p ^ 2)
    rw [hq, mul_zero] at H
    exact sub_eq_zero.mp H.symm
  have hu' : u = 1 := by
    apply sub_eq_zero.mp
    have H : (u - 1) ^ (p ^ 2) = 0 := by
      rw [sub_pow_char_pow, hu, one_pow, sub_self]
    exact eq_zero_of_pow_eq_zero H
  have hf (n : ℕ) : f n = (n : R) := by
    induction n with
    | zero => simpa using h0
    | succ n ih => simp [hs, hu', ih, Nat.cast_succ]
  rw [hf, CharP.cast_eq_zero]

lemma mo_orbit {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (V : ValuationSubring L)
    (s : V.decompositionSubgroup K) (hs : s ∈ V.inertiaSubgroup K)
    (z : ℕ → L) (t : L) (ht : V.valuation t < 1)
    (hz : ∀ n, z n ^ (p ^ 2) * (z n - 1) = t)
    (hstep : ∀ n, s.val (z n) = z (n+1)) (hneq : ∀ n, z n ≠ z (n+1))
    (hperiod : z (p ^ 2) = z 0) (hpneq : z p ≠ z 0) : False := by
  let v := V.valuation
  let ρ := IsLocalRing.residue V
  have hp := (Fact.out : p.Prime)
  have hq : 1 < p ^ 2 := by nlinarith [hp.two_le]
  let : CharP V p := RingHom.charP V.subtype Subtype.val_injective p
  let : CharP (IsLocalRing.ResidueField V) p :=
    CharP.of_ringHom_of_ne_zero ρ p hp.ne_zero
  let Z (n : ℕ) : V := ⟨z n, mo_integral V _ _ _ ht (hz n)⟩
  have hZ (n : ℕ) : s • Z n = Z (n+1) := Subtype.ext (hstep n)
  have hres (n : ℕ) : ρ (Z (n+1)) = ρ (Z n) := by
    rw [← hZ]
    exact mo_residue V s hs _
  have hunit (n : ℕ) : v (z n - 1) = 1 := by
    have H : v (z n - 1) ≤ 1 := V.valuation_le_one (Z n - 1)
    apply le_antisymm H
    by_contra! hlt
    have hzero : ρ (Z n - 1) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff _).2 hlt)
    rw [map_sub, map_one] at hzero
    have hr : ρ (Z (n+1)) = 1 := (hres n).trans (sub_eq_zero.mp hzero)
    have hv : v (z (n+1)) = 1 := by
      apply le_antisymm (V.valuation_le_one (Z (n+1)))
      by_contra! hlt'
      have := (IsLocalRing.residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff (Z (n+1))).2 hlt')
      exact one_ne_zero (hr.symm.trans this)
    have he := congrArg v (mo_diff p _ _ t (hz (n+1)) (hz n) (hneq n))
    change v ((z n - z (n+1)) ^ (p ^ 2 - 1) * (z n - 1)) = _ at he
    rw [map_mul, map_pow, Valuation.map_neg, map_pow, hv, one_pow] at he
    have hd := V.valuation_le_one (Z n - Z (n+1))
    exact (ne_of_lt (mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ (zero_le) hd) (zero_le) hlt)) he
  let d := z 1 - z 0
  have hd : d ≠ 0 := sub_ne_zero.mpr (hneq 0).symm
  have hvd : v d ≠ 0 := (v.ne_zero_iff).2 hd
  have hdiff (n : ℕ) (hn : z n ≠ z 0) : v (z n - z 0) = v d := by
    have he (m : ℕ) (hm : z m ≠ z 0) :
        v (z m - z 0) ^ (p ^ 2 - 1) = v (z 0) ^ (p ^ 2) := by
      have hh := congrArg v (mo_diff p _ _ t (hz 0) (hz m) hm)
      simpa only [map_mul, map_pow, hunit, mul_one, Valuation.map_neg] using hh
    have H := (he n hn).trans (he 1 (hneq 0).symm).symm
    rcases lt_trichotomy (v (z n - z 0)) (v d) with h | h | h
    · exact (ne_of_lt (pow_lt_pow_left₀ h (zero_le) (by omega : p ^ 2 - 1 ≠ 0)) H).elim
    · exact h
    · exact (ne_of_lt (pow_lt_pow_left₀ h (zero_le) (by omega : p ^ 2 - 1 ≠ 0)) H.symm).elim
  have hquot (n : ℕ) (hn : z n ≠ z 0) : v ((z n - z 0) / d) = 1 := by
    rw [map_div₀, hdiff n hn, div_self hvd]
  let Y (n : ℕ) : V := ⟨(z n - z 0) / d, (V.valuation_le_one_iff _).1 (by
    by_cases hn : z n = z 0
    · simp [hn]
    · exact (hquot n hn).le)⟩
  let U : V := Y 2 - Y 1
  have hU : (U : L) = s.val d / d := by
    change (z 2 - z 0) / d - (z 1 - z 0) / d = s.val (z 1 - z 0) / d
    rw [map_sub, hstep, hstep]
    ring
  have hY (n : ℕ) : Y (n+1) = U * (s • Y n) + 1 := by
    apply Subtype.ext
    change (z (n+1) - z 0) / d = (U : L) * s.val ((z n - z 0) / d) + 1
    have hm : s.val ((z n - z 0) / d) = (z (n+1) - z 1) / s.val d := by
      rw [map_div₀, map_sub s.val (z n) (z 0), hstep n, hstep 0]
    have hsd : s.val d ≠ 0 := (map_ne_zero_iff s.val s.val.injective).2 hd
    rw [hU, hm]
    calc
      _ = ((z (n+1) - z 1) + d) / d := by dsimp [d]; ring
      _ = _ := by
        rw [add_div, div_self hd, div_mul_div_comm]
        congr 1
        rw [mul_comm (s.val d) _, mul_div_mul_right _ _ hsd]
  have hY0 : Y 0 = 0 := Subtype.ext (by change (z 0 - z 0) / d = 0; simp)
  have hYq : Y (p^2) = 0 := Subtype.ext (by change (z (p^2) - z 0) / d = 0; simp [hperiod])
  have h := mo_affine p (fun n => ρ (Y n)) (ρ U) (by simp [hY0]) (by simp [hYq]) (by
    intro n
    rw [hY, map_add, map_mul, map_one, mo_residue V s hs])
  have hlt : v ((z p - z 0) / d) < 1 :=
    (V.valuation_lt_one_iff (Y p)).1 ((IsLocalRing.residue_eq_zero_iff _).1 h)
  exact (ne_of_lt hlt) (hquot p hpneq)

theorem OMA.solution : type_of% @OMA.S_mo_337777.main := by
  intro k _ _ p _ _
  classical
  let K := LaurentSeries k
  let T : K := HahnSeries.single (1 : ℤ) (1 : k)
  let a : Fin 2 → k := ![0, 1]
  let e : Fin 2 → ℕ := ![p ^ 2, 1]
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ 2 := pow_pos hp.pos _
  have hpq : p < p ^ 2 := by nlinarith [hp.two_le]
  let : CharP K p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k K) p hp.ne_zero
  have hT : T ≠ 0 := by
    intro ht
    have H := congrArg (fun x : K => x.coeff 1) ht
    simp [T, HahnSeries.coeff_single_same] at H
  refine ⟨2, a, e, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  · intro i
    fin_cases i <;> simp_all [e]
  let F := equation a e
  let L := F.SplittingField
  change F.Separable ∧ ∀ V : ValuationSubring L, _
  have hF : F = X ^ (p ^ 2) * (X - 1) - C T := by
    simp [F, equation, Fin.prod_univ_two, a, e, T]
  constructor
  · rw [hF]
    change IsCoprime _ _
    have hcast : ((p ^ 2 : ℕ) : K) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hderX : derivative ((X : K[X]) ^ (p ^ 2)) = 0 := by
      rw [derivative_pow, hcast, map_zero, zero_mul, zero_mul]
    have hder : derivative (X ^ (p ^ 2) * (X - 1) - C T) = X ^ (p ^ 2) := by
      simp only [derivative_sub, derivative_mul, hderX, zero_mul, derivative_X,
        derivative_one, sub_zero, mul_one, zero_add, derivative_C]
    rw [hder]
    refine ⟨-C T⁻¹, C T⁻¹ * (X-1), ?_⟩
    have H : C T⁻¹ * C T = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hT, map_one]
    linear_combination H
  intro V hV
  rintro ⟨s, hs, b, hb⟩
  have hsI : s ∈ V.inertiaSubgroup K := by
    rw [hs]
    exact Subgroup.mem_zpowers s
  let t : L := algebraMap K L T
  have hTinv : T⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    let S : K := HahnSeries.single (-1 : ℤ) (1 : k)
    have hmul : T * S = 1 := by
      change (HahnSeries.single (1 : ℤ) (1 : k) : K) * HahnSeries.single (-1 : ℤ) (1 : k) = 1
      rw [HahnSeries.single_mul_single]
      simp
    change T⁻¹ = S
    calc
      _ = T⁻¹ * (T * S) := by rw [hmul, mul_one]
      _ = S := by rw [← mul_assoc, inv_mul_cancel₀ hT, one_mul]
  have htinv : t⁻¹ ∉ V := by
    rw [← map_inv₀ (algebraMap K L)]
    intro ht
    have h := (hV T⁻¹).1 ht (-1) (by omega)
    rw [hTinv, HahnSeries.coeff_single_same] at h
    exact one_ne_zero h
  have htn : t ≠ 0 := (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).2 hT
  have ht : V.valuation t < 1 := by
    apply lt_of_not_ge
    intro h
    apply htinv
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact (inv_le_one₀ (pos_iff_ne_zero.mpr ((V.valuation.ne_zero_iff).2 htn))).2 h
  let : CharP L p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K L) p hp.ne_zero
  let z (n : ℕ) : L := (b ⟨0, (n : ZMod (e 0))⟩).val
  have hz (n : ℕ) : z n ^ (p ^ 2) * (z n - 1) = t := by
    have H : aeval (z n) F = 0 := (b ⟨0, (n : ZMod (e 0))⟩).property
    let ev : K[X] →ₐ[K] L := aeval (z n)
    have HE := (congrArg ev hF).symm.trans H
    exact sub_eq_zero.mp (by simpa [t, ev, map_sub, map_mul, map_pow, aeval_C] using HE)
  have hstep (n : ℕ) : s.val (z n) = z (n+1) := by
    simpa [z, Nat.cast_succ] using hb 0 (n : ZMod (e 0))
  have hcast (m n : ℕ) (h : z m = z n) : (m : ZMod (p ^ 2)) = n := by
    have H := b.injective (Subtype.ext h)
    have H' : (m : ZMod (e 0)) = n := by simpa using H
    exact H'
  have hneq (n : ℕ) : z n ≠ z (n+1) := by
    intro h
    have H := hcast _ _ h
    rw [Nat.cast_succ, left_eq_add] at H
    have H' : ((1 : ℕ) : ZMod (p ^ 2)) = 0 := by simpa using H
    exact (not_le_of_gt (show 1 < p ^ 2 by nlinarith [hp.two_le]))
      (Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff _ _).1 H'))
  have hperiod : z (p ^ 2) = z 0 := by
    have H : ((p ^ 2 : ℕ) : ZMod (e 0)) = 0 := by
      exact ZMod.natCast_self (p ^ 2)
    simp [z, H]
  have hpneq : z p ≠ z 0 := by
    intro h
    have H := hcast _ _ h
    rw [Nat.cast_zero, ZMod.natCast_eq_zero_iff] at H
    exact (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos H)
  exact mo_orbit p V s hsI z t ht hz hstep hneq hperiod hpneq
