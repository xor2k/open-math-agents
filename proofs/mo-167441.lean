import OMAStatements.S_mo_167441

open OMA.S_mo_167441

namespace OMA.P167441

section
variable {R : Type} [CommRing R]

theorem hs (f : PowerSeries R) (hf : PowerSeries.constantCoeff f = 0) :
    MvPowerSeries.HasSubst ![f, (PowerSeries.X : PowerSeries R)] := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => ?_
  fin_cases s
  · exact hf
  · exact PowerSeries.constantCoeff_X

theorem cc (F : FormalGroup R) (n : ℕ) : PowerSeries.constantCoeff (nSeries F n) = 0 := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    refine MvPowerSeries.constantCoeff_subst_eq_zero (hs _ ih) (fun s => ?_) F.zero_constantCoeff
    fin_cases s
    · exact ih
    · exact PowerSeries.constantCoeff_X

theorem c1_aux (f : PowerSeries R) (hf : PowerSeries.constantCoeff f = 0) (a b : ℕ) :
    PowerSeries.coeff 1 (f ^ a * PowerSeries.X ^ b) =
      if a = 1 ∧ b = 0 then PowerSeries.coeff 1 f else if a = 0 ∧ b = 1 then 1 else 0 := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.2 hf
  have e : (PowerSeries.X * g) ^ a * PowerSeries.X ^ b = PowerSeries.X ^ (a + b) * g ^ a := by ring
  rw [e, PowerSeries.coeff_X_pow_mul']
  by_cases h : a = 1 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [PowerSeries.coeff_succ_X_mul 0 g]
  · by_cases h' : a = 0 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h'
      simp
    · rw [if_neg h, if_neg h']
      by_cases h0 : a + b = 0
      · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
        simp [PowerSeries.coeff_one]
      · rw [if_neg (by omega)]

theorem c1_subst (F : FormalGroup R) (f : PowerSeries R) (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.coeff 1 (MvPowerSeries.subst ![f, (PowerSeries.X : PowerSeries R)] F.toPowerSeries : PowerSeries R)
      = PowerSeries.coeff 1 f + 1 := by
  have key : ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff (Finsupp.single () 1)
      (d.prod fun s e => (![f, (PowerSeries.X : PowerSeries R)] s) ^ e) =
      if d 0 = 1 ∧ d 1 = 0 then PowerSeries.coeff 1 f else if d 0 = 0 ∧ d 1 = 1 then 1 else 0 := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    exact c1_aux f hf (d 0) (d 1)
  have h01 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst (hs f hf),
    finsum_eq_sum_of_support_subset (s := {Finsupp.single 0 1, Finsupp.single 1 1})]
  · rw [Finset.sum_pair h01, key, key, F.lin_coeff_X, F.lin_coeff_Y]
    simp [PowerSeries.coeff]
  · intro d hd
    rw [Function.mem_support, key] at hd
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h : d 0 = 1 ∧ d 1 = 0
    · left
      ext i
      fin_cases i <;> simp [h.1, h.2]
    · rw [if_neg h] at hd
      by_cases h' : d 0 = 0 ∧ d 1 = 1
      · right
        ext i
        fin_cases i <;> simp [h'.1, h'.2]
      · simp [h'] at hd

theorem c1 (F : FormalGroup R) (n : ℕ) : PowerSeries.coeff 1 (nSeries F n) = (n : R) := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    rw [nSeries, c1_subst F _ (cc F n), ih]
    push_cast
    rfl

theorem u0 (F : FormalGroup R) (p : ℕ) : u F p 0 = (p : R) := by
  rw [u, pow_zero, c1]

theorem mem_I (F : FormalGroup R) (p : ℕ) {i j : ℕ} (h : j < i) : u F p j ∈ I F p i :=
  Ideal.subset_span ⟨j, h, rfl⟩

theorem I_mono (F : FormalGroup R) (p : ℕ) {i j : ℕ} (h : i ≤ j) : I F p i ≤ I F p j :=
  Ideal.span_mono fun _ ⟨l, hl, e⟩ => ⟨l, hl.trans_le h, e⟩

theorem reg_top (F : FormalGroup R) (p i : ℕ) (h : I F p i = ⊤) : RegularAt F p i := by
  intro x _
  rw [h]
  trivial

theorem crit (F : FormalGroup R) (p h : ℕ) (h1 : ∀ i < h, RegularAt F p i) (h2 : I F p (h + 1) = ⊤) (i : ℕ) :
    RegularAt F p i := by
  rcases lt_trichotomy i h with hi | rfl | hi
  · exact h1 i hi
  · intro x hx
    have h3 : (1 : R) ∈ I F p (i + 1) := by rw [h2]; trivial
    have h4 : I F p (i + 1) ≤ I F p i ⊔ Ideal.span {u F p i} := by
      refine Ideal.span_le.2 ?_
      rintro r ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Ideal.mem_sup_left (mem_I F p hj)
      · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h4 h3)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have e : x = a * x + c * (u F p i * x) := by
      calc x = (a + c * u F p i) * x := by rw [hab, one_mul]
        _ = _ := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hx)
  · refine reg_top F p i (top_le_iff.1 ?_)
    rw [← h2]
    exact I_mono F p hi

theorem unit_exact (F : FormalGroup R) (p : ℕ) (h : IsUnit (p : R)) (i : ℕ) : RegularAt F p i := by
  refine crit F p 0 (fun i hi => absurd hi (Nat.not_lt_zero i)) ?_ i
  refine Ideal.eq_top_of_isUnit_mem _ (mem_I F p (Nat.lt_succ_self 0)) ?_
  rwa [u0]

theorem I_zero (F : FormalGroup R) (p : ℕ) : I F p 0 = ⊥ := by
  rw [I, Ideal.span_eq_bot]
  rintro x ⟨j, hj, -⟩
  exact absurd hj (Nat.not_lt_zero j)

theorem I_one (F : FormalGroup R) (p : ℕ) : I F p 1 = Ideal.span {(p : R)} := by
  rw [I]
  congr 1
  ext r
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain rfl : j = 0 := by omega
    exact u0 F p
  · intro h
    exact ⟨0, one_pos, h.trans (u0 F p).symm⟩

theorem nmap {S : Type} [CommRing S] (f : R →+* S) (F : FormalGroup R) (n : ℕ) :
    nSeries (F.map f) n = PowerSeries.map f (nSeries F n) := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    have h := MvPowerSeries.map_subst (hs _ (cc F n)) (h := f) F.toPowerSeries
    have e : (fun i => MvPowerSeries.map f (![nSeries F n, (PowerSeries.X : PowerSeries R)] i)) =
        ![nSeries (F.map f) n, (PowerSeries.X : PowerSeries S)] := by
      funext i
      fin_cases i
      · exact ih.symm
      · exact PowerSeries.map_X f
    rw [e] at h
    exact h.symm

theorem umap {S : Type} [CommRing S] (f : R →+* S) (F : FormalGroup R) (p i : ℕ) :
    u (F.map f) p i = f (u F p i) := by
  rw [u, nmap, PowerSeries.coeff_map, u]

theorem gm (n : ℕ) : nSeries (FormalGroup.𝔾ₘ : FormalGroup R) n = (1 + PowerSeries.X) ^ n - 1 := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    have h := hs _ (cc (FormalGroup.𝔾ₘ : FormalGroup R) n)
    rw [nSeries, FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add h, MvPowerSeries.subst_add h,
      MvPowerSeries.subst_mul h, MvPowerSeries.subst_X h, MvPowerSeries.subst_X h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ih]
    ring

theorem ga (n : ℕ) : nSeries (FormalGroup.𝔾ₐ : FormalGroup R) n = (n : PowerSeries R) * PowerSeries.X := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    have h := hs _ (cc (FormalGroup.𝔾ₐ : FormalGroup R) n)
    rw [nSeries, FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add h, MvPowerSeries.subst_X h,
      MvPowerSeries.subst_X h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ih]
    push_cast
    ring

theorem gm_u (p : ℕ) (hp : p.Prime) : u (FormalGroup.𝔾ₘ : FormalGroup R) p 1 = 1 := by
  rw [u, gm, pow_one, map_sub, PowerSeries.coeff_one, if_neg hp.ne_zero, sub_zero]
  have e : ((1 + PowerSeries.X : PowerSeries R)) ^ p = (((1 + Polynomial.X) ^ p : Polynomial R) : PowerSeries R) := by
    simp
  rw [e, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one]

theorem ga_u (p : ℕ) (hp : p.Prime) : u (FormalGroup.𝔾ₐ : FormalGroup R) p 1 = 0 := by
  rw [u, ga, pow_one, ← map_natCast (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    if_neg hp.one_lt.ne', mul_zero]

end

section
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

theorem mem_p (x : WittVector p k) : x ∈ Ideal.span {(p : WittVector p k)} ↔ WittVector.constantCoeff x = 0 := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
  · intro h
    rw [← (WittVector.irreducible p (k := k)).maximalIdeal_eq, IsLocalRing.mem_maximalIdeal]
    intro hu
    exact (hu.map (WittVector.constantCoeff : WittVector p k →+* k)).ne_zero h

theorem witt (F : FormalGroup (WittVector p k)) :
    LandweberExact F ↔ u (F.map (WittVector.constantCoeff : WittVector p k →+* k)) p 1 ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [umap]
  constructor
  · intro h h0
    have h1 := h p hp 1 1
    rw [I_one, mul_one, mem_p, mem_p, map_one] at h1
    exact one_ne_zero (h1 h0)
  · intro h0 q hq i
    have hu : ∀ x : WittVector p k, WittVector.constantCoeff x ≠ 0 → IsUnit x := fun x hx =>
      WittVector.isUnit_of_coeff_zero_ne_zero x hx
    by_cases hqp : q = p
    · subst hqp
      refine crit F q 1 (fun i hi => ?_) ?_ i
      · obtain rfl : i = 0 := by omega
        intro x hx
        rw [I_zero, Ideal.mem_bot, u0] at hx
        rw [I_zero, Ideal.mem_bot]
        exact (mul_eq_zero.1 hx).resolve_left (WittVector.p_nonzero q k)
      · exact Ideal.eq_top_of_isUnit_mem _ (mem_I F q (Nat.lt_succ_self 1)) (hu _ h0)
    · refine unit_exact F q (hu _ ?_) i
      rw [map_natCast, Ne, CharP.cast_eq_zero_iff k p]
      exact fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm

end

end OMA.P167441

open OMA.P167441 in
theorem OMA.solution : type_of% @OMA.S_mo_167441.main := by
  refine ⟨fun R _ F n => c1 F n, ?_, ?_, ?_⟩
  · intro R _ _ F p hp i
    refine unit_exact F p ?_ i
    have : IsUnit ((p : ℚ)) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hp.ne_zero)
    simpa using this.map (algebraMap ℚ R)
  · intro R _ F h p hp i
    obtain ⟨m, h1, h2⟩ := h p hp
    exact crit F p m h1 h2 i
  · intro p _ k _ _ _
    have hp : p.Prime := Fact.out
    refine ⟨witt p k, ?_, ?_⟩
    · rw [witt, umap, gm_u p hp, map_one]
      exact one_ne_zero
    · rw [witt, umap, ga_u p hp, map_zero]
      simp
