import OMAStatements.S_mo_68143

open OMA.S_mo_68143 Quaternion

/-- If `-1` is not a square in `K`, an action on the plane writes `-p` as a sum of two squares. -/
lemma sum_sq_of_acts {p : ℕ} {K : Type} [Field K] (hK : ∀ t : K, t ^ 2 ≠ -1)
    (h : ActsOnPlane p K) : ∃ a b : K, a ^ 2 + b ^ 2 = -(p : K) := by
  obtain ⟨f⟩ := h
  set I : Module.End K (Fin 2 → K) := f ⟨0, 1, 0, 0⟩ with hI
  set F : Module.End K (Fin 2 → K) := f ⟨0, 0, 1, 0⟩ with hF
  have hII : I * I = -1 := by
    rw [hI, ← map_mul, ← map_one f, ← map_neg]
    congr 1
    ext <;> simp
  have hFF : F * F = -(p : Module.End K (Fin 2 → K)) := by
    rw [hF, ← map_mul, ← map_natCast f, ← map_neg]
    congr 1
    ext <;> simp
  have hFI : F * I = -(I * F) := by
    rw [hF, hI, ← map_mul, ← map_mul, ← map_neg]
    congr 1
    ext <;> simp
  have eII : ∀ w, I (I w) = -w := fun w => by
    have := congrArg (fun g : Module.End K (Fin 2 → K) => g w) hII
    simpa using this
  have eFF : ∀ w, F (F w) = -((p : K) • w) := fun w => by
    have := congrArg (fun g : Module.End K (Fin 2 → K) => g w) hFF
    simpa [Module.End.natCast_apply, Nat.cast_smul_eq_nsmul] using this
  have eFI : ∀ w, F (I w) = -(I (F w)) := fun w => by
    have := congrArg (fun g : Module.End K (Fin 2 → K) => g w) hFI
    simpa using this
  let v : Fin 2 → K := fun _ => 1
  have hv : v ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
  have hli : LinearIndependent K ![v, I v] := by
    rw [LinearIndependent.pair_iff' hv]
    intro t ht
    have h1 : I (I v) = (t ^ 2) • v := by
      rw [← ht, map_smul, ← ht, smul_smul, pow_two]
    rw [eII] at h1
    have h2 : (t ^ 2 + 1) • v = 0 := by
      rw [add_smul, ← h1, one_smul, neg_add_cancel]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hK t (eq_neg_of_add_eq_zero_left h3)
    · exact hv h3
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : F v ∈ Submodule.span K (Set.range ![v, I v]) := by
    rw [hspan]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  refine ⟨a, b, ?_⟩
  have h1 : F (F v) = (a ^ 2 + b ^ 2) • v := by
    conv_lhs => rw [← hab, map_add, map_smul, map_smul, eFI, ← hab, map_add, map_smul, map_smul, eII]
    module
  rw [eFF] at h1
  have h2 : (a ^ 2 + b ^ 2 + (p : K)) • v = 0 := by
    rw [add_smul, ← h1, neg_add_cancel]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact eq_neg_of_add_eq_zero_left h3
  · exact absurd h3 hv

/-- A solution of `x² + y² = -p` gives an action on the plane. -/
lemma acts_of_sum_sq {p : ℕ} {K : Type} [Field K] {x y : K} (h : x ^ 2 + y ^ 2 = -(p : K)) :
    ActsOnPlane p K := by
  let q : QuaternionAlgebra.Basis (R := ℤ) (Matrix (Fin 2) (Fin 2) K) (-1) 0 (-(p : ℤ)) :=
    { i := !![0, -1; 1, 0]
      j := !![x, y; y, -x]
      k := !![-y, x; x, y]
      i_mul_i := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ← h] <;> ring
      i_mul_j := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_i := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  exact ⟨((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] _) :
    Matrix (Fin 2) (Fin 2) K →+* Module.End K (Fin 2 → K)).comp q.liftHom.toRingHom⟩

/-- For `p % 4 = 3` a sum `1 + u²` with `u` a `p`-adic integer is a unit. -/
lemma norm_one_add_sq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (u : ℚ_[p]) (hu : ‖u‖ ≤ 1) :
    ‖1 + u ^ 2‖ = 1 := by
  let w : ℤ_[p] := ⟨u, hu⟩
  have hw : ‖(1 + w ^ 2 : ℤ_[p])‖ = ‖1 + u ^ 2‖ := by
    rw [PadicInt.norm_def]; push_cast; rfl
  rw [← hw]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => ?_)
  have hmem : (1 + w ^ 2 : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact PadicInt.mem_nonunits.2 hlt
  rw [RingHom.mem_ker, map_add, map_pow, map_one] at hmem
  refine (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 ⟨PadicInt.toZMod w, ?_⟩ hp
  rw [← pow_two]
  exact (eq_neg_of_add_eq_zero_right hmem).symm

lemma padic_sq_ne {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (t : ℚ_[p]) : t ^ 2 ≠ -1 := by
  intro ht
  have h1 : ‖t‖ ≤ 1 := by
    have : ‖t‖ ^ 2 = 1 := by rw [← norm_pow, ht, norm_neg, norm_one]
    nlinarith [norm_nonneg t]
  have := norm_one_add_sq hp t h1
  rw [ht] at this
  simp at this

/-- `‖x‖² = 1 / p` is impossible in `ℚ_p`. -/
lemma padic_norm_sq_ne {p : ℕ} [hp : Fact p.Prime] (x : ℚ_[p]) : ‖x‖ ^ 2 ≠ (p : ℝ)⁻¹ := by
  intro h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hx : x ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    simp at h
    exact absurd h.symm (by simpa using hp.out.ne_zero)
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one] at h
  have := zpow_right_injective₀ (by linarith) hp1.ne' h
  push_cast at this
  omega

lemma padic_no_sum {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) (x y : ℚ_[p]) :
    x ^ 2 + y ^ 2 ≠ -(p : ℚ_[p]) := by
  have key : ∀ x y : ℚ_[p], ‖y‖ ≤ ‖x‖ → x ^ 2 + y ^ 2 ≠ -(p : ℚ_[p]) := by
    intro x y hxy h
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hx : x ≠ 0 := by
      rintro rfl
      have hy : y = 0 := by simpa using hxy
      subst hy
      apply hp0
      simpa using h.symm
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := norm_one_add_sq hp4 (y / x) (by rw [norm_div]; exact (div_le_one hxn).2 hxy)
    have h2 : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by field_simp
    have h3 : ‖x ^ 2 + y ^ 2‖ = ‖x‖ ^ 2 := by rw [h2, norm_mul, h1, mul_one, norm_pow]
    rw [h, norm_neg, Padic.norm_p] at h3
    exact padic_norm_sq_ne x h3.symm
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact key x y h
  · rw [add_comm]; exact key y x h

/-- Hensel's lemma for square roots. -/
lemma hensel_sq {l : ℕ} [Fact l.Prime] (a c : ℤ_[l]) (h : ‖a ^ 2 - c‖ < ‖2 * a‖ ^ 2) :
    ∃ z : ℤ_[l], z ^ 2 = c := by
  have hF : ‖(Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℤ_[l]).aeval a‖ <
      ‖(Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℤ_[l]).derivative.aeval a‖ ^ 2 := by
    simpa [one_add_one_eq_two] using h
  obtain ⟨z, hz, -⟩ := hensels_lemma hF
  refine ⟨z, ?_⟩
  simpa [sub_eq_zero] using hz

lemma hensel_odd {l : ℕ} [hl : Fact l.Prime] (hl2 : l ≠ 2) (a c : ℤ_[l])
    (ha : PadicInt.toZMod a ≠ 0) (h : PadicInt.toZMod (a ^ 2 - c) = 0) :
    ∃ z : ℤ_[l], z ^ 2 = c := by
  have hmem : ∀ w : ℤ_[l], PadicInt.toZMod w = 0 ↔ ‖w‖ < 1 := fun w => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact PadicInt.mem_nonunits
  have h2a : ‖2 * a‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => ?_)
    rw [← hmem, map_mul, mul_eq_zero] at hlt
    rcases hlt with h2 | h2
    · have h3 : ((2 : ℕ) : ZMod l) = 0 := by
        rw [← h2]; push_cast; exact (map_ofNat PadicInt.toZMod 2).symm
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact hl2 ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).1 h3)
    · exact ha h2
  apply hensel_sq a c
  rw [h2a, one_pow]
  exact (hmem _).1 h

lemma two_adic_sq (m : ℤ) (hm : m % 8 = 1) : ∃ z : ℤ_[2], z ^ 2 = (m : ℤ_[2]) := by
  apply hensel_sq 1
  have h1 : ‖((1 - m : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-((3 : ℕ) : ℤ)) := by
    rw [PadicInt.norm_int_le_pow_iff_dvd]
    norm_num
    omega
  have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  have h3 : ((1 : ℤ_[2]) ^ 2 - (m : ℤ_[2])) = ((1 - m : ℤ) : ℤ_[2]) := by push_cast; ring
  rw [h3, mul_one, h2]
  refine lt_of_le_of_lt h1 ?_
  norm_num

lemma ladic_sum {p l : ℕ} [hp : Fact p.Prime] [hl : Fact l.Prime] (hp4 : p % 4 = 3) (hlp : l ≠ p) :
    ∃ x y : ℤ_[l], x ^ 2 + y ^ 2 = -(p : ℤ_[l]) := by
  by_cases hl2 : l = 2
  · subst hl2
    have h8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases h8 with h8 | h8
    · obtain ⟨z, hz⟩ := two_adic_sq (-(p : ℤ) - 4) (by omega)
      refine ⟨z, 2, ?_⟩
      rw [hz]; push_cast; ring
    · obtain ⟨z, hz⟩ := two_adic_sq (-(p : ℤ)) (by omega)
      refine ⟨z, 0, ?_⟩
      rw [hz]; push_cast; ring
  · obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq l (-(p : ZMod l))
    have hpl : (p : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl.out hp.out).1 h)
    obtain ⟨A, hA⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) a
    obtain ⟨B, hB⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) b
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        rintro rfl
        subst ha
        apply hpl
        simpa using hab.symm
      obtain ⟨z, hz⟩ := hensel_odd hl2 B (-(p : ℤ_[l]) - A ^ 2) (by rwa [hB]) (by
        simp only [map_sub, map_pow, map_neg, map_natCast, hA, hB]
        rw [← hab]; ring)
      exact ⟨A, z, by rw [hz]; ring⟩
    · obtain ⟨z, hz⟩ := hensel_odd hl2 A (-(p : ℤ_[l]) - B ^ 2) (by rwa [hA]) (by
        simp only [map_sub, map_pow, map_neg, map_natCast, hA, hB]
        rw [← hab]; ring)
      exact ⟨z, B, by rw [hz]; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_68143.main := by
  intro p hp hp4
  have hpos : 0 < p := hp.out.pos
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun l hl hlp => ?_⟩
  · obtain ⟨a, b, hab⟩ := sum_sq_of_acts (fun t ht => by nlinarith [sq_nonneg t]) h
    have : (0 : ℚ) < p := by exact_mod_cast hpos
    nlinarith [sq_nonneg a, sq_nonneg b]
  · obtain ⟨a, b, hab⟩ := sum_sq_of_acts (fun t ht => by nlinarith [sq_nonneg t]) h
    have : (0 : ℝ) < p := by exact_mod_cast hpos
    nlinarith [sq_nonneg a, sq_nonneg b]
  · obtain ⟨a, b, hab⟩ := sum_sq_of_acts (padic_sq_ne hp4) h
    exact padic_no_sum hp4 a b hab
  · obtain ⟨x, y, hxy⟩ := ladic_sum hp4 hlp
    refine acts_of_sum_sq (x := (x : ℚ_[l])) (y := (y : ℚ_[l])) ?_
    exact_mod_cast congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) hxy
