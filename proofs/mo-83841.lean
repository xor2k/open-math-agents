import OMAStatements.S_mo_83841

namespace OMA.S_mo_83841.Helper

open OMA.S_mo_83841

private lemma coeff_coe_powerSeries_neg (x : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (x : K).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, hm⟩
  change (m : ℤ) = n at hm
  omega

private lemma coe_powerSeries_of_neg_eq_zero (x : K) (hx : ∀ n : ℤ, n < 0 → x.coeff n = 0) :
    ∃ y : PowerSeries ℂ, (y : K) = x := by
  refine ⟨PowerSeries.mk (fun n : ℕ => x.coeff n), ?_⟩
  ext n
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
  · rw [coeff_coe_powerSeries_neg _ hn, hx n hn]

private lemma coeffVec_add (x y : W) (n : ℤ) :
    coeffVec (x + y) n = coeffVec x n + coeffVec y n := by
  ext i
  simp [coeffVec]

private lemma coeffVec_sub (x y : W) (n : ℤ) :
    coeffVec (x - y) n = coeffVec x n - coeffVec y n := by
  ext i
  simp [coeffVec]

private lemma coeffVec_monomial (m n : ℤ) (u : V) :
    coeffVec (monomial m u) n = if n = m then u else 0 := by
  ext i
  by_cases h : n = m
  · subst n
    simp [coeffVec, monomial]
  · simp [coeffVec, monomial, h]

private lemma monomial_zero (m : ℤ) : monomial m (0 : V) = 0 := by
  ext i n
  simp [monomial]

private lemma coeffVec_shift (m n : ℤ) (x : W) :
    coeffVec (shift m x) n = coeffVec x (n - m) := by
  ext i
  simp [coeffVec, shift, HahnSeries.coeff_single_mul]

private lemma shift_neg_vec (m : ℤ) (x : W) :
    shift m (-x) = -shift m x := by
  ext i n
  change coeffVec (shift m (-x)) n i = -coeffVec (shift m x) n i
  rw [coeffVec_shift, coeffVec_shift]
  rfl

private lemma shift_zero_vec (m : ℤ) : shift m (0 : W) = 0 := by
  ext i
  simp [shift]

private lemma shift_shift (m n : ℤ) (x : W) :
    shift m (shift n x) = shift (m + n) x := by
  ext i
  simp [shift, ← mul_assoc, HahnSeries.single_mul_single]

private lemma shift_zero (x : W) : shift 0 x = x := by
  ext i
  simp [shift, HahnSeries.single_zero_one]

private lemma act_add (A : Mat) (x y : W) :
    act A (x + y) = act A x + act A y := by
  simp only [act, Matrix.mulVec_add]

private lemma act_neg (A : Mat) (x : W) :
    act (-A) x = -act A x := by
  have h : (-A).map (HahnSeries.C : ℂ →+* K) = -(A.map (HahnSeries.C : ℂ →+* K)) := by
    ext i j
    simp
  rw [act, act, h, Matrix.neg_mulVec]

private lemma act_zero (x : W) : act (0 : Mat) x = 0 := by
  simp [act]

private lemma act_shift (A : Mat) (n : ℤ) (x : W) :
    act A (shift n x) = shift n (act A x) := by
  change (A.map (HahnSeries.C : ℂ →+* K)).mulVec ((HahnSeries.single n (1 : ℂ) : K) • x) =
    (HahnSeries.single n (1 : ℂ) : K) • (A.map (HahnSeries.C : ℂ →+* K)).mulVec x
  rw [Matrix.mulVec_smul]

private lemma act_act (A B : Mat) (x : W) :
    act A (act B x) = act (A * B) x := by
  simp only [act, Matrix.mulVec_mulVec, Matrix.map_mul]

private lemma coeffVec_act (A : Mat) (x : W) (n : ℤ) :
    coeffVec (act A x) n = A.mulVec (coeffVec x n) := by
  ext i
  simp [coeffVec, act, Matrix.mulVec, dotProduct, HahnSeries.C_apply]

private lemma mul_self_eq_zero {A : Mat} (hA : IsNilpotent A) : A * A = 0 := by
  have h : A.charpoly - Polynomial.X ^ Fintype.card (Fin 2) = 0 :=
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  have hc : A.charpoly = Polynomial.X ^ 2 := sub_eq_zero.mp h
  simpa [hc, sq] using A.aeval_self_charpoly

private lemma loop_neg_loop {A : Mat} (hAA : A * A = 0) (x : W) :
    loop (-A) (loop A x) = x := by
  unfold loop
  rw [act_neg, act_add, act_shift, act_act, hAA, act_zero, shift_zero_vec, add_zero,
    shift_neg_vec, add_neg_cancel_right]

private lemma coeffVec_loop (A : Mat) (x : W) (n : ℤ) :
    coeffVec (loop A x) n = coeffVec x n + A.mulVec (coeffVec x (n + 1)) := by
  simp only [loop, coeffVec_add, coeffVec_shift, coeffVec_act, sub_neg_eq_add]

private lemma standardLattice_eq :
    standardLattice = Set.range (fun y : Fin 2 → PowerSeries ℂ => fun i => (y i : K)) := by
  ext x
  constructor
  · intro hx
    have hi : ∀ i : Fin 2, ∃ y : PowerSeries ℂ, (y : K) = x i := fun i =>
      coe_powerSeries_of_neg_eq_zero (x i) (fun n hn => congr_fun (hx n hn) i)
    choose y hy using hi
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩ n hn
    ext i
    exact coeff_coe_powerSeries_neg (y i) hn

private lemma baseLattice_iff_shift (x : W) :
    x ∈ baseLattice ↔ shift 1 x ∈ standardLattice := by
  constructor
  · intro hx n hn
    rw [coeffVec_shift]
    exact hx (n - 1) (by omega)
  · intro hx n hn
    have h := hx (n + 1) (by omega)
    rw [coeffVec_shift, add_sub_cancel_right] at h
    exact h

private lemma baseLattice_eq :
    baseLattice = Set.range
      (fun y : Fin 2 → PowerSeries ℂ => shift (-1) (fun i => (y i : K))) := by
  ext x
  rw [baseLattice_iff_shift, standardLattice_eq]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change (fun i => (y i : K)) = shift 1 x at hy
    change shift (-1) (fun i => (y i : K)) = x
    rw [hy, shift_shift, show (-1 : ℤ) + 1 = 0 by decide, shift_zero]
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [shift_shift, show (1 : ℤ) + -1 = 0 by decide, shift_zero]

private lemma graphLattice_iff {A : Mat} (x : W) :
    x ∈ graphLattice A ↔
      (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
        coeffVec x (-2) = A.mulVec (coeffVec x (-1)) := by
  constructor
  · rintro ⟨u, w, hw, rfl⟩
    have h1 : coeffVec (w + monomial (-1) u + monomial (-2) (A.mulVec u)) (-1) = u := by
      simp only [coeffVec_add, hw (-1) (by omega), coeffVec_monomial, if_true,
        if_neg (show (-1 : ℤ) ≠ -2 by decide), zero_add, add_zero]
    refine ⟨fun n hn => ?_, ?_⟩
    · simp only [coeffVec_add, hw n (by omega), coeffVec_monomial,
        if_neg (show n ≠ -1 by omega), if_neg (show n ≠ -2 by omega), zero_add]
    · rw [h1]
      simp only [coeffVec_add, hw (-2) (by omega), coeffVec_monomial, if_true,
        if_neg (show (-2 : ℤ) ≠ -1 by decide), zero_add]
  · rintro ⟨hx, hx2⟩
    refine ⟨coeffVec x (-1), x - monomial (-1) (coeffVec x (-1)) -
      monomial (-2) (A.mulVec (coeffVec x (-1))), fun n hn => ?_, ?_⟩
    · simp only [coeffVec_sub, coeffVec_monomial]
      by_cases hn2 : n = -2
      · subst n
        simp only [if_neg (show (-2 : ℤ) ≠ -1 by decide), if_true, sub_zero, hx2,
          sub_self]
      · by_cases hn1 : n = -1
        · subst n
          simp only [if_true, if_neg hn2, sub_self]
        · simp only [if_neg hn2, if_neg hn1, hx n (by omega), sub_zero]
    · abel

private lemma act_ambientPower {A : Mat} (hAA : A * A = 0) (x : W) (k : ℕ) :
    act A (ambientPower A x k) = shift (k : ℤ) (act A x) := by
  induction k with
  | zero => simp only [ambientPower, Nat.cast_zero, shift_zero]
  | succ k ih =>
    simp only [ambientPower, act_add, act_shift, ih, act_act, hAA, act_zero, shift_zero_vec,
      add_zero, shift_shift, Nat.cast_succ, add_comm (1 : ℤ)]

end OMA.S_mo_83841.Helper

open OMA.S_mo_83841 OMA.S_mo_83841.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_83841.main := by
  refine ⟨standardLattice_eq, baseLattice_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx u
    constructor
    · intro h
      have h1 := h (-1) (by omega)
      rwa [coeffVec_sub, coeffVec_monomial, if_pos rfl, sub_eq_zero] at h1
    · intro h n hn
      rw [coeffVec_sub, coeffVec_monomial]
      by_cases hn1 : n = -1
      · subst n
        rw [if_pos rfl, h, sub_self]
      · rw [if_neg hn1, hx n (by omega), sub_zero]
  · intro u
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [coeffVec_monomial, if_neg (by omega)]
    · rw [coeffVec_monomial, if_pos rfl]
  · exact fun x hx => (baseLattice_iff_shift x).mp hx
  · intro u
    simp only [quotientT, coeffVec_shift, coeffVec_monomial,
      if_neg (show (-1 : ℤ) - 1 ≠ -1 by decide)]
  · intro A hA
    have hAA := mul_self_eq_zero hA
    have hvec (v : V) : A.mulVec (A.mulVec v) = 0 := by
      rw [Matrix.mulVec_mulVec, hAA, Matrix.zero_mulVec]
    have hloop (x : W) : loop (-A) (loop A x) = x ∧ loop A (loop (-A) x) = x := by
      refine ⟨loop_neg_loop hAA x, ?_⟩
      have hneg : (-A) * (-A) = 0 := by simpa only [neg_mul_neg] using hAA
      simpa only [neg_neg] using loop_neg_loop hneg x
    have hambient (k : ℕ) (x : W) : ambientTerm A k x = shift (-1) (act A x) := by
      rw [ambientTerm, act_ambientPower hAA, shift_shift,
        show -(k : ℤ) - 1 + (k : ℤ) = -1 by omega]
    refine ⟨?_, ?_, hloop, graphLattice_iff, ?_, ?_, hambient, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hbelow, htwo⟩ := (graphLattice_iff x).mp hx
        refine ⟨loop (-A) x, fun n hn => ?_, (hloop x).2⟩
        rw [coeffVec_loop, Matrix.neg_mulVec]
        by_cases h : n = -2
        · subst n
          rw [show (-2 : ℤ) + 1 = -1 by decide, htwo, add_neg_cancel]
        · rw [hbelow n (by omega), zero_add]
          by_cases h' : n = -3
          · subst n
            rw [show (-3 : ℤ) + 1 = -2 by decide, htwo, hvec, neg_zero]
          · rw [hbelow (n + 1) (by omega), Matrix.mulVec_zero, neg_zero]
      · rintro ⟨y, hy, rfl⟩
        refine (graphLattice_iff _).mpr ⟨fun n hn => ?_, ?_⟩
        · rw [coeffVec_loop, hy n (by omega), hy (n + 1) (by omega),
            Matrix.mulVec_zero, zero_add]
        · rw [coeffVec_loop, coeffVec_loop, hy (-2) (by omega), zero_add,
            show (-2 : ℤ) + 1 = -1 by decide, show (-1 : ℤ) + 1 = 0 by decide,
            Matrix.mulVec_add, hvec, add_zero]
    · intro x
      simp only [loop, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rfl
    · intro x hx
      obtain ⟨hbelow, htwo⟩ := (graphLattice_iff x).mp hx
      refine ⟨(graphLattice_iff _).mpr ⟨fun n hn => ?_, ?_⟩, ?_⟩
      · rw [coeffVec_shift]
        exact hbelow (n - 1) (by omega)
      · rw [coeffVec_shift, coeffVec_shift, show (-2 : ℤ) - 1 = -3 by decide,
          show (-1 : ℤ) - 1 = -2 by decide, hbelow (-3) (by omega), htwo, hvec]
      · rwa [coeffVec_shift, show (-1 : ℤ) - 1 = -2 by decide]
    · intro u
      refine ⟨?_, fun k => ?_⟩
      · simp only [graphTerm, pow_zero, mul_one, Nat.cast_zero, neg_zero, zero_sub]
      · simp only [graphTerm, pow_succ', ← mul_assoc, hAA, zero_mul,
          Matrix.zero_mulVec, monomial_zero]
    · intro u i hne
      have hconst : (fun k : ℕ => (ambientTerm A k (monomial 0 u) i).coeff (-1)) =
          fun _ => A.mulVec u i := by
        funext k
        rw [hambient]
        change coeffVec (shift (-1) (act A (monomial 0 u))) (-1) i = A.mulVec u i
        rw [coeffVec_shift, show (-1 : ℤ) - -1 = 0 by decide, coeffVec_act,
          coeffVec_monomial, if_pos rfl]
      rw [hconst, summable_const_iff]
      exact hne
