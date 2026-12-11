import OMAStatements.S_mo_153682

namespace OMA.Mo153682Aux

open Polynomial OMA.S_mo_153682

private lemma coord_le {n : ℕ} {K : Type*} [Field K]
    (γ : Fin n → K[X]) (i : Fin n) : (γ i).natDegree ≤ curveDeg γ :=
  Finset.le_sup (f := fun k => (γ k).natDegree) (Finset.mem_univ i)

private lemma pair_deg (a b : ℕ) :
    pairMinDeg a b = max (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  unfold pairMinDeg
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.div_le_div_right h)]
  · rw [max_eq_left h, max_eq_left (Nat.div_le_div_right h)]

private lemma obstruction {n : ℕ} {K : Type*} [Field K]
    (a : Fin n → K) (d : Fin n → ℕ) (γ : Fin n → K[X])
    (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 2 ≤ d i)
    (hOn : OnDiagHypersurface a d γ) (hNC : IsNonConstCurve γ) :
    (∃ i j : Fin n, i ≠ j ∧
      1 ≤ (γ i).natDegree ∧ 1 ≤ (γ j).natDegree ∧
      d i * (γ i).natDegree = d j * (γ j).natDegree ∧
      (d j / Nat.gcd (d i) (d j)) ∣ (γ i).natDegree ∧
      (d i / Nat.gcd (d i) (d j)) ∣ (γ j).natDegree ∧
      pairMinDeg (d i) (d j) ≤ curveDeg γ) ∧
    (Function.Injective d → 2 ≤ curveDeg γ) := by
  classical
  let p : Fin n → K[X] := fun k => C (a k) * (γ k) ^ (d k)
  let m := Finset.univ.sup (fun k => (p k).natDegree)
  have hp (k : Fin n) : (p k).natDegree = d k * (γ k).natDegree := by
    change (C (a k) * (γ k) ^ (d k)).natDegree = _
    rw [natDegree_C_mul_of_isUnit (ha k).isUnit, natDegree_pow]
  have hle (k : Fin n) : (p k).natDegree ≤ m :=
    Finset.le_sup (f := fun k => (p k).natDegree) (Finset.mem_univ k)
  obtain ⟨k, hk⟩ := hNC
  have hm : 0 < m := by
    have hpos : 0 < (p k).natDegree := by
      rw [hp]
      exact Nat.mul_pos (by have := hd k; omega) hk
    exact hpos.trans_le (hle k)
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨k, Finset.mem_univ k⟩
      (fun k => (p k).natDegree)
  change m = (p i).natDegree at hi
  have hsecond : ∃ j : Fin n, j ≠ i ∧ (p j).natDegree = m := by
    by_contra hnone
    have hrest :
        (∑ j ∈ Finset.univ.erase i, p j).natDegree ≤ m - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      have hne : (p j).natDegree ≠ m :=
        fun he => hnone ⟨j, (Finset.mem_erase.mp hj).1, he⟩
      have := hle j
      omega
    have hlt : (∑ j ∈ Finset.univ.erase i, p j).natDegree < (p i).natDegree := by
      omega
    have hsum : p i + ∑ j ∈ Finset.univ.erase i, p j = 0 := by
      rw [Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)]
      exact hOn
    have hdeg := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hsum, natDegree_zero] at hdeg
    omega
  obtain ⟨j, hji, hj⟩ := hsecond
  have hpos (k : Fin n) (h : (p k).natDegree = m) : 1 ≤ (γ k).natDegree := by
    by_contra hn
    have hz : (γ k).natDegree = 0 := by omega
    rw [hp, hz, mul_zero] at h
    omega
  have hγi := hpos i hi.symm
  have hγj := hpos j hj
  have heq : d i * (γ i).natDegree = d j * (γ j).natDegree := by
    rw [← hp, ← hp, ← hi, hj]
  let g := Nat.gcd (d i) (d j)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by have := hd i; omega)
  have hdi : g * (d i / g) = d i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hdj : g * (d j / g) = d j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hred : (d i / g) * (γ i).natDegree = (d j / g) * (γ j).natDegree := by
    apply Nat.eq_of_mul_eq_mul_left hg
    simpa only [← mul_assoc, hdi, hdj] using heq
  have hcop : Nat.Coprime (d i / g) (d j / g) := Nat.coprime_div_gcd_div_gcd hg
  have hdivi : (d j / g) ∣ (γ i).natDegree := by
    apply hcop.symm.dvd_of_dvd_mul_left
    rw [hred]
    exact dvd_mul_right _ _
  have hdivj : (d i / g) ∣ (γ j).natDegree := by
    apply hcop.dvd_of_dvd_mul_left
    rw [← hred]
    exact dvd_mul_right _ _
  refine ⟨⟨i, j, hji.symm, hγi, hγj, heq, hdivi, hdivj, ?_⟩, ?_⟩
  · rw [pair_deg]
    exact max_le ((Nat.le_of_dvd hγj hdivj).trans (coord_le γ j))
      ((Nat.le_of_dvd hγi hdivi).trans (coord_le γ i))
  · intro hinj
    by_contra hn
    have hbi := coord_le γ i
    have hbj := coord_le γ j
    have hi1 : (γ i).natDegree = 1 := by omega
    have hj1 : (γ j).natDegree = 1 := by omega
    rw [hi1, hj1, mul_one, mul_one] at heq
    exact hji (hinj heq).symm

private lemma attainment {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (a : Fin n → K) (d : Fin n → ℕ)
    (ha : ∀ i, a i ≠ 0) (hd : ∀ i, 2 ≤ d i)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ γ : Fin n → K[X], OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
      curveDeg γ = pairMinDeg (d i) (d j) := by
  classical
  have hdpos (k : Fin n) : 0 < d k := by have := hd k; omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(a j / a i)) (hdpos i)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow (hdpos i).ne'] at hc
    exact neg_ne_zero.mpr (div_ne_zero (ha j) (ha i)) hc.symm
  let g := Nat.gcd (d i) (d j)
  let ei := d j / g
  let ej := d i / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hdpos i)
  have hei : g * ei = d j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hej : g * ej = d i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hexp : ei * d i = ej * d j := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, ← mul_assoc, hei, hej, mul_comm]
  let γ : Fin n → K[X] := fun k =>
    if k = i then C c * X ^ ei else if k = j then X ^ ej else 0
  have hgi : (γ i).natDegree = ei := by
    simpa only [γ, if_pos rfl] using natDegree_C_mul_X_pow ei c hc0
  have hgj : (γ j).natDegree = ej := by simp [γ, hij.symm]
  refine ⟨γ, ?_, ⟨i, ?_⟩, ?_⟩
  · unfold OnDiagHypersurface
    have hterm (k : Fin n) : C (a k) * (γ k) ^ (d k) =
        (if k = i then C (a i * c ^ d i) * X ^ (ei * d i) else 0) +
        (if k = j then C (a j) * X ^ (ej * d j) else 0) := by
      by_cases hki : k = i
      · subst k
        simp [γ, hij, mul_pow, ← pow_mul, C_mul, C_pow, mul_assoc]
      · by_cases hkj : k = j
        · subst k
          simp [γ, hki, ← pow_mul]
        · simp [γ, hki, hkj, zero_pow (hdpos k).ne']
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hexp, ← add_mul, ← C_add, hc]
    have hcoeff : a i * -(a j / a i) + a j = 0 := by
      field_simp [ha i] <;> ring
    rw [hcoeff, C_0, zero_mul]
  · rw [hgi]
    exact Nat.div_pos (Nat.le_of_dvd (hdpos j) (Nat.gcd_dvd_right _ _)) hg
  · have hupper : curveDeg γ ≤ max ei ej := by
      apply Finset.sup_le
      intro k _
      by_cases hki : k = i
      · subst k
        rw [hgi]
        exact le_max_left _ _
      · by_cases hkj : k = j
        · subst k
          rw [hgj]
          exact le_max_right _ _
        · simp [γ, hki, hkj]
    have hlower : max ei ej ≤ curveDeg γ := by
      apply max_le
      · rw [← hgi]
        exact coord_le γ i
      · rw [← hgj]
        exact coord_le γ j
    rw [le_antisymm hupper hlower, pair_deg, max_comm]

private lemma weighted {n : ℕ} {K : Type*} [Field K]
    (a : Fin n → K) (d : Fin n → ℕ) (D : ℕ) (p : Fin n → K)
    (hd : ∀ i, 2 ≤ d i) (hD : 0 < D) (hdD : ∀ i, d i ∣ D)
    (hp : diagEval a d p = 0) (hp0 : ∃ i, p i ≠ 0) :
    let w : Fin n → ℕ := fun i => D / d i
    let γ := monomialCurve p w
    OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
    curveDeg γ ≤ Finset.univ.sup w ∧
    (∀ i, 2 * w i ≤ D) ∧
    (∀ t : K, diagEval a d (fun i => (γ i).eval t) = 0) ∧
    (∀ i₀ : Fin n, d i₀ = D → w i₀ = 1) := by
  intro w γ
  have hOn : OnDiagHypersurface a d γ := by
    unfold OnDiagHypersurface
    have hterm (i : Fin n) : C (a i) * (γ i) ^ (d i) = C (a i * p i ^ d i) * X ^ D := by
      have hwd : w i * d i = D := Nat.div_mul_cancel (hdD i)
      change C (a i) * (C (p i) * X ^ w i) ^ d i = _
      rw [mul_pow, ← pow_mul, hwd, ← mul_assoc, ← C_pow, ← C_mul]
    simp_rw [hterm, ← Finset.sum_mul, ← map_sum]
    change C (diagEval a d p) * X ^ D = 0
    rw [hp, C_0, zero_mul]
  refine ⟨hOn, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hp0
    refine ⟨i, ?_⟩
    change 1 ≤ (C (p i) * X ^ w i).natDegree
    rw [natDegree_C_mul_X_pow _ _ hi]
    exact Nat.div_pos (Nat.le_of_dvd hD (hdD i)) (by have := hd i; omega)
  · apply Finset.sup_le
    intro i _
    exact (natDegree_C_mul_X_pow_le (p i) (w i)).trans
      (Finset.le_sup (f := w) (Finset.mem_univ i))
  · intro i
    calc
      2 * w i ≤ d i * w i := Nat.mul_le_mul_right (w i) (hd i)
      _ = D := Nat.mul_div_cancel' (hdD i)
  · intro t
    have hev := congrArg (eval t) hOn
    simpa only [OnDiagHypersurface, diagEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_zero]
      using hev
  · intro i₀ hi₀
    change D / d i₀ = 1
    rw [hi₀, Nat.div_self hD]

private lemma degree_three {K : Type*} [Field K] (γ : Fin 3 → K[X]) :
    curveDeg γ =
      max (γ 0).natDegree (max (γ 1).natDegree (γ 2).natDegree) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact max_le (coord_le γ 0) (max_le (coord_le γ 1) (coord_le γ 2))

private lemma benchmark :
    let d632 : Fin 3 → ℕ := fun i => if i = 0 then 6 else if i = 1 then 3 else 2
    (∀ {K : Type*} [Field K] (a : Fin 3 → K) (γ : Fin 3 → K[X]),
      (∀ i, a i ≠ 0) → OnDiagHypersurface a d632 γ → IsNonConstCurve γ →
      2 ≤ curveDeg γ) ∧
    (∀ a₃ : ℚ,
      let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then -1 else a₃
      ∃ γ : Fin 3 → ℚ[X],
        OnDiagHypersurface a d632 γ ∧ IsNonConstCurve γ ∧ curveDeg γ = 2) ∧
    (let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then 1 else -2
     let p : Fin 3 → ℚ := fun _ => 1
     let w : Fin 3 → ℕ := fun i => 6 / d632 i
     let γ := monomialCurve p w
     OnDiagHypersurface a d632 γ ∧
     (∀ i : Fin 3, 1 ≤ (γ i).natDegree) ∧ curveDeg γ = 3) := by
  intro d632
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hd : ∀ i : Fin 3, 2 ≤ d632 i := by
    intro i
    fin_cases i <;> decide
  have hinj : Function.Injective d632 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [d632]
  refine ⟨?_, ?_, ?_⟩
  · intro K _ a γ ha hOn hNC
    exact (obstruction a d632 γ ha hd hOn hNC).2 hinj
  · intro a₃ a
    let γ : Fin 3 → ℚ[X] := fun i => if i = 0 then X else if i = 1 then X ^ 2 else 0
    refine ⟨γ, ?_, ⟨1, ?_⟩, ?_⟩
    · simp [OnDiagHypersurface, Fin.sum_univ_three, a, d632, γ] <;> ring
    · simp [γ]
    · rw [degree_three]
      norm_num [γ, h20, h21]
  · intro a p w γ
    have hp : diagEval a d632 p = 0 := by
      norm_num [diagEval, Fin.sum_univ_three, a, d632, p, h20, h21]
    have hdD : ∀ i : Fin 3, d632 i ∣ 6 := by
      intro i
      fin_cases i <;> decide
    have h := weighted a d632 6 p hd (by decide) hdD hp ⟨0, one_ne_zero⟩
    refine ⟨h.1, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [γ, monomialCurve, p, w, d632]
    · rw [degree_three]
      norm_num [γ, monomialCurve, p, w, d632, h20, h21]

end OMA.Mo153682Aux

theorem OMA.solution : type_of% @OMA.S_mo_153682.main :=
  ⟨fun {_ _ _} a d γ ha hd hOn hNC => OMA.Mo153682Aux.obstruction a d γ ha hd hOn hNC,
   fun {_ _ _ _} a d ha hd i j hij => OMA.Mo153682Aux.attainment a d ha hd i j hij,
   fun {_ _ _} a d D p hd hD hdD hp hp0 => OMA.Mo153682Aux.weighted a d D p hd hD hdD hp hp0,
   OMA.Mo153682Aux.benchmark⟩
