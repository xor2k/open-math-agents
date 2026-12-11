import OMAStatements.S_mo_505998

namespace OMA.S_mo_505998.Proof

private lemma solves_shift (n x k d : ℤ) (p : ℕ) :
    Solves n x k (d + 3*x) p ↔
      Admissible n x ∧ p.Prime ∧
      (p : ℤ) ∣ cubicDefect n x k ∧ d ∣ quadraticDefect n x k ∧
      k*(p : ℤ) = primeNumerator n x d := by
  unfold Solves cubicDefect quadraticDefect primeNumerator
  simp only [add_sub_cancel_right]
  simp only [Int.modEq_iff_dvd, abs_dvd]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, dvd_sub_comm.mp h3, dvd_sub_comm.mp h5, ?_⟩
    linear_combination -h4
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, dvd_sub_comm.mp h3, ?_, dvd_sub_comm.mp h4⟩
    linear_combination -h5

private lemma exists_solves_iff (n x k : ℤ) (p : ℕ) (hk : k ≠ 0) :
    (∃ s, Solves n x k s p) ↔
      Admissible n x ∧ p.Prime ∧ (p : ℤ) ∣ cubicDefect n x k ∧
      ∃ d : ℤ, d ∣ quadraticDefect n x k ∧
        k ∣ primeNumerator n x d ∧ (p : ℤ) = primeNumerator n x d / k := by
  constructor
  · rintro ⟨s, hs⟩
    have h := (solves_shift n x k (s - 3*x) p).mp (by simpa [sub_add_cancel] using hs)
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, s - 3*x, h4, ⟨(p : ℤ), h5.symm⟩, ?_⟩
    rw [← h5, Int.mul_ediv_cancel_left _ hk]
  · rintro ⟨h1, h2, h3, d, h4, h5, h6⟩
    refine ⟨d + 3*x, (solves_shift n x k d p).mpr ⟨h1, h2, h3, h4, ?_⟩⟩
    rw [h6, Int.mul_ediv_cancel' h5]

private lemma two_dvd_of_sq {a b : ℤ} (h : a^2 = 4 * b) : (2 : ℤ) ∣ a := by
  have h2 : (2 : ℤ) ∣ a^2 := ⟨2 * b, by linarith⟩
  exact Int.prime_two.dvd_of_dvd_pow h2

private lemma cubicDefect_eq_zero_iff (n x k : ℤ) :
    cubicDefect n x k = 0 ↔ ∃ y : ℤ, k = 8*y ∧ IntegralPoint n x y := by
  unfold cubicDefect IntegralPoint
  constructor
  · intro h
    have hk2 : k^2 = 64 * cubic n x := by linarith
    obtain ⟨k1, rfl⟩ := two_dvd_of_sq (a := k) (b := 16 * cubic n x) (by linarith)
    have hk1 : k1^2 = 16 * cubic n x := by linarith
    obtain ⟨k2, rfl⟩ := two_dvd_of_sq (a := k1) (b := 4 * cubic n x) (by linarith)
    have hk2' : k2^2 = 4 * cubic n x := by linarith
    obtain ⟨y, rfl⟩ := two_dvd_of_sq (a := k2) (b := cubic n x) (by linarith)
    refine ⟨y, by ring, by linarith⟩
  · rintro ⟨y, rfl, hy⟩
    rw [← hy]
    ring

private lemma solves_bounds (n x k s : ℤ) (p : ℕ) (hs : Solves n x k s p) :
    (cubicDefect n x k ≠ 0 → p ≤ (cubicDefect n x k).natAbs) ∧
    (quadraticDefect n x k ≠ 0 →
      (s - 3*x).natAbs ≤ (quadraticDefect n x k).natAbs) := by
  have h := (solves_shift n x k (s - 3*x) p).mp (by simpa [sub_add_cancel] using hs)
  rcases h with ⟨_, _, hc, hq, _⟩
  refine ⟨fun hne => ?_, fun hne => ?_⟩
  · have hc' : p ∣ (cubicDefect n x k).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hc
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)) hc'
  · have hq' : (s - 3*x).natAbs ∣ (quadraticDefect n x k).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hq
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)) hq'

private lemma solves_integralPoint (n x y s : ℤ) (p : ℕ) (hy : IntegralPoint n x y) :
    Solves n x (8*y) s p ↔
      Admissible n x ∧ p.Prime ∧
      s^2 = (8*y)*(p : ℤ) + 4*n^2 - 3*x^2 ∧ (s - 3*x) ∣ 64*x^2*(x - 1) := by
  unfold IntegralPoint at hy
  have hsq : (8*y)^2 = 64 * cubic n x := by rw [← hy]; ring
  have hc : cubicDefect n x (8*y) = 0 := sub_eq_zero.mpr hsq
  have hq : quadraticDefect n x (8*y) = 64*x^2*(x - 1) := by
    unfold quadraticDefect
    rw [hsq]
    unfold cubic
    ring
  have h := solves_shift n x (8*y) (s - 3*x) p
  simp only [sub_add_cancel, hc, dvd_zero, hq, true_and] at h
  rw [h]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, h3⟩
    unfold primeNumerator at h4
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h4, ?_⟩
    unfold primeNumerator
    linarith

private lemma branch_5 :
    (∃ y : ℤ, IntegralPoint 5 (-4) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 5 (-7) y) ∧
      Solves 5 (-7) 24 (-1) 2 ∧ Solves 5 (-7) 24 (-5) 3 ∧ Solves 5 (-7) 24 (-37) 59 := by
  refine ⟨⟨6, by norm_num [IntegralPoint, cubic]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    unfold IntegralPoint cubic at hy
    nlinarith
  · refine ⟨by norm_num [Admissible], by decide, ?_, by norm_num, ?_⟩ <;>
    · rw [Int.modEq_iff_dvd]; norm_num [cubic]
  · refine ⟨by norm_num [Admissible], by decide, ?_, by norm_num, ?_⟩ <;>
    · rw [Int.modEq_iff_dvd]; norm_num [cubic]
  · refine ⟨by norm_num [Admissible], by decide, ?_, by norm_num, ?_⟩ <;>
    · rw [Int.modEq_iff_dvd]; norm_num [cubic]

private lemma branch_34 :
    (∃ y : ℤ, IntegralPoint 34 (-2) y) ∧ (¬ ∃ y : ℤ, IntegralPoint 34 (-12) y) ∧
      Solves 34 (-12) 528 76 3 ∧ Solves 34 (-12) 528 188 59 := by
  refine ⟨⟨48, by norm_num [IntegralPoint, cubic]⟩, ?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    unfold IntegralPoint cubic at hy
    have h : y ≤ 110 ∧ -110 ≤ y ∨ 111 ≤ y ∨ y ≤ -111 := by omega
    rcases h with ⟨h1, h2⟩ | h1 | h1 <;> nlinarith
  · refine ⟨by norm_num [Admissible], by decide, ?_, by norm_num, ?_⟩ <;>
    · rw [Int.modEq_iff_dvd]; norm_num [cubic]
  · refine ⟨by norm_num [Admissible], by decide, ?_, by norm_num, ?_⟩ <;>
    · rw [Int.modEq_iff_dvd]; norm_num [cubic]

private lemma branch_17 :
    (¬ ∃ y : ℤ, IntegralPoint 17 10 y) ∧ Solves 17 10 84 32 2 ∧ Solves 17 10 84 38 7 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    unfold IntegralPoint cubic at hy
    nlinarith
  · refine ⟨by norm_num [Admissible], by decide, ?_, by norm_num, ?_⟩ <;>
    · rw [Int.modEq_iff_dvd]; norm_num [cubic]
  · refine ⟨by norm_num [Admissible], by decide, ?_, by norm_num, ?_⟩ <;>
    · rw [Int.modEq_iff_dvd]; norm_num [cubic]

private lemma unbounded_prime_2 (n bound : ℤ) :
    ∃ x k s : ℤ, bound < x ∧ 0 < k ∧ 0 < s ∧ Solves n x k s 2 := by
  let x := max (bound + 1) (|n| + 1)
  let k := 2 * (3*x^2 + 3*x + 1 - n^2)
  let s := 3*x + 2
  have hx_gt : bound < x := lt_of_lt_of_le (lt_add_one bound) (le_max_left _ _)
  have hx_abs : |n| + 1 ≤ x := le_max_right _ _
  have hx_ge1 : 1 ≤ x := by linarith [abs_nonneg n]
  have hn2 : n^2 ≤ (|n|)^2 := by rw [sq_abs]
  have hx2 : (|n| + 1)^2 ≤ x^2 := by nlinarith [abs_nonneg n]
  have hk_pos : 0 < k := by
    dsimp [k]
    nlinarith [abs_nonneg n]
  have hs_pos : 0 < s := by dsimp [s]; omega
  refine ⟨x, k, s, hx_gt, hk_pos, hs_pos, ?_⟩
  have hadm : Admissible n x := by
    have hn_le : n ≤ |n| := le_abs_self n
    have hneg_le : -n ≤ |n| := neg_le_abs n
    exact ⟨by omega, by omega, by omega⟩
  refine ⟨hadm, Nat.prime_two, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨32 * cubic n x - 2 * (3*x^2 + 3*x + 1 - n^2)^2, ?_⟩
    dsimp [k]
    ring
  · dsimp [k, s]
    ring
  · have hs3 : |s - 3*x| = 2 := by
      dsimp [s]
      norm_num
    rw [hs3, Int.modEq_iff_dvd]
    refine ⟨32 * (x^2 - n^2*x) - 2 * (3*x^2 + 3*x + 1 - n^2)^2, ?_⟩
    dsimp [k]
    ring

private def natDivs (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (fun d => d ∣ n)

private def d64List : List ℕ := [1, 2, 4, 8, 16, 32, 64]

private def rowCandidates (n x k : ℤ) : List (ℕ × ℤ) :=
  let dx := natDivs x.natAbs
  let dx1 := natDivs (x - 1).natAbs
  let posDs := (d64List.flatMap fun a =>
    dx.flatMap fun b =>
      dx.flatMap fun c =>
        dx1.map fun e => a * b * c * e).dedup
  let ds : List ℤ := posDs.flatMap fun (d : ℕ) => [(d : ℤ), -(d : ℤ)]
  ds.filterMap fun d =>
    let num := primeNumerator n x d
    if num % k == 0 && 0 < num / k && num / k ≤ 5000 then
      let p := (num / k).toNat
      if Nat.Prime p then some (p, d + 3 * x) else none
    else none

private def solvesBool (n x k s : ℤ) (p : ℕ) : Bool :=
  decide (x ≠ 0 ∧ x ≠ n ∧ x ≠ -n) &&
  decide (Nat.Prime p) &&
  decide (k^2 ≡ 64*cubic n x [ZMOD (p : ℤ)]) &&
  decide (s^2 = k*(p : ℤ) + 4*n^2 - 3*x^2) &&
  decide (k^2 ≡ 64*(x^2 - n^2*x) [ZMOD |s - 3*x|])

private lemma solvesBool_iff (n x k s : ℤ) (p : ℕ) :
    solvesBool n x k s p = true ↔ Solves n x k s p := by
  simp [solvesBool, Solves, Admissible, Bool.and_eq_true, and_assoc]

private def checkRow (r : Observation) : Bool :=
  decide (r.k = 8 * r.y) &&
  decide (r.y^2 = cubic r.n r.x) &&
  decide (r.k ≠ 0) &&
  decide (r.x ≠ 0) &&
  decide (r.x - 1 ≠ 0) &&
  r.solutions.all (fun ps => decide (ps.1 ≤ 5000) && solvesBool r.n r.x r.k ps.2 ps.1) &&
  (rowCandidates r.n r.x r.k).all (fun ps => decide (ps ∈ r.solutions))

private lemma mem_natDivs_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) : d ∈ natDivs n := by
  unfold natDivs
  rw [List.mem_filter, List.mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd), decide_eq_true hd⟩

private lemma mem_d64List_of_dvd {a : ℕ} (ha : a ∣ 64) : a ∈ d64List := by
  have hle : a ≤ 64 := Nat.le_of_dvd (by decide) ha
  have hmem : a ∈ List.range 65 := List.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hall : (List.range 65).all (fun x => !(decide (x ∣ 64)) || decide (x ∈ d64List)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have := hall a hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  exact this.resolve_left (not_not.mpr ha)

private lemma mem_rowCandidates {n x k s : ℤ} {p : ℕ}
    (hk0 : k ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hp : p.Prime) (hp5000 : p ≤ 5000)
    (hkp : k * (p : ℤ) = primeNumerator n x (s - 3*x))
    (hdvd : (s - 3*x) ∣ 64*x^2*(x - 1)) :
    (p, s) ∈ rowCandidates n x k := by
  let d := s - 3*x
  have hdvd_nat : d.natAbs ∣ 64 * x.natAbs * x.natAbs * (x - 1).natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    have h2 : (64 * x^2 * (x - 1)).natAbs = 64 * x.natAbs * x.natAbs * (x - 1).natAbs := by
      simp [Int.natAbs_mul, sq, mul_assoc]
    rwa [h2] at h1
  obtain ⟨abc, e, habc, he, heq1⟩ := Nat.dvd_mul.mp hdvd_nat
  obtain ⟨ab, c, hab, hc, heq2⟩ := Nat.dvd_mul.mp habc
  obtain ⟨a, b, ha, hb, heq3⟩ := Nat.dvd_mul.mp hab
  have ha_mem : a ∈ d64List := mem_d64List_of_dvd ha
  have hb_mem : b ∈ natDivs x.natAbs := mem_natDivs_of_dvd (Int.natAbs_ne_zero.mpr hx0) hb
  have hc_mem : c ∈ natDivs x.natAbs := mem_natDivs_of_dvd (Int.natAbs_ne_zero.mpr hx0) hc
  have he_mem : e ∈ natDivs (x - 1).natAbs :=
    mem_natDivs_of_dvd (Int.natAbs_ne_zero.mpr hx1) he
  have hpos_mem : d.natAbs ∈ (d64List.flatMap fun a =>
      (natDivs x.natAbs).flatMap fun b =>
        (natDivs x.natAbs).flatMap fun c =>
          (natDivs (x - 1).natAbs).map fun e => a * b * c * e).dedup := by
    rw [List.mem_dedup]
    refine List.mem_flatMap.mpr ⟨a, ha_mem, List.mem_flatMap.mpr ⟨b, hb_mem,
      List.mem_flatMap.mpr ⟨c, hc_mem, List.mem_map.mpr ⟨e, he_mem, ?_⟩⟩⟩⟩
    rw [← heq1, heq3, heq2]
  have hd_mem : d ∈ ((d64List.flatMap fun a =>
      (natDivs x.natAbs).flatMap fun b =>
        (natDivs x.natAbs).flatMap fun c =>
          (natDivs (x - 1).natAbs).map fun e => a * b * c * e).dedup).flatMap
      (fun (m : ℕ) => [(m : ℤ), -(m : ℤ)]) := by
    refine List.mem_flatMap.mpr ⟨d.natAbs, hpos_mem, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Int.natAbs_eq d
  unfold rowCandidates
  refine List.mem_filterMap.mpr ⟨d, hd_mem, ?_⟩
  have hnum : primeNumerator n x d = k * (p : ℤ) := hkp.symm
  have hmod : primeNumerator n x d % k = 0 := by rw [hnum]; exact Int.mul_emod_right k (p : ℤ)
  have hdiv : primeNumerator n x d / k = (p : ℤ) := by
    rw [hnum]; exact Int.mul_ediv_cancel_left (p : ℤ) hk0
  have hcond : (primeNumerator n x d % k == 0 && 0 < primeNumerator n x d / k &&
      primeNumerator n x d / k ≤ 5000) = true := by
    simp [hmod, hdiv, hp.pos, hp5000]
  rw [if_pos hcond, hdiv]
  simp [hp, d]

private lemma checkRow_sound (r : Observation) (h : checkRow r = true) :
    r.k = 8*r.y ∧ IntegralPoint r.n r.x r.y ∧
      ∀ (p : ℕ) (s : ℤ), (p ≤ 5000 ∧ Solves r.n r.x r.k s p) ↔ (p, s) ∈ r.solutions := by
  unfold checkRow at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hk, hy⟩, hk0⟩, hx0⟩, hx1⟩, hsols⟩, hcands⟩
  refine ⟨hk, hy, fun p s => ⟨?_, ?_⟩⟩
  · rintro ⟨hp5000, hsol⟩
    have hsol' : Solves r.n r.x (8*r.y) s p := by rwa [← hk]
    rcases (solves_integralPoint r.n r.x r.y s p hy).mp hsol' with ⟨_, hp, hs_eq, hdvd⟩
    have hkp : r.k * (p : ℤ) = primeNumerator r.n r.x (s - 3*r.x) := by
      rw [hk]
      unfold primeNumerator
      linear_combination -hs_eq
    exact hcands (p, s) (mem_rowCandidates hk0 hx0 hx1 hp hp5000 hkp hdvd)
  · intro hmem
    have hps := hsols (p, s) hmem
    rw [solvesBool_iff] at hps
    exact hps

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma check_observations :
    ∀ row ∈ observations,
      row.k = 8*row.y ∧ IntegralPoint row.n row.x row.y ∧
      ∀ (p : ℕ) (s : ℤ), (p ≤ 5000 ∧ Solves row.n row.x row.k s p) ↔
        (p, s) ∈ row.solutions := by
  intro row hrow
  apply checkRow_sound
  simp only [observations, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

end OMA.S_mo_505998.Proof

theorem OMA.solution : type_of% @OMA.S_mo_505998.main :=
  ⟨OMA.S_mo_505998.Proof.solves_shift,
   OMA.S_mo_505998.Proof.exists_solves_iff,
   OMA.S_mo_505998.Proof.cubicDefect_eq_zero_iff,
   OMA.S_mo_505998.Proof.solves_bounds,
   OMA.S_mo_505998.Proof.solves_integralPoint,
   OMA.S_mo_505998.Proof.branch_5,
   OMA.S_mo_505998.Proof.branch_34,
   OMA.S_mo_505998.Proof.branch_17,
   OMA.S_mo_505998.Proof.unbounded_prime_2,
   OMA.S_mo_505998.Proof.check_observations⟩
