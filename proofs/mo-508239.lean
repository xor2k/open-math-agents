import OMAStatements.S_mo_508239
import Mathlib

open scoped BigOperators
open OMA.S_mo_508239

namespace OMAMo508239

open Polynomial (C X)
open PowerSeries (coeff)

private noncomputable def geom (a : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => (-a) ^ k

private noncomputable def seg {e : ℕ} (a : Fin e → ℤ) : PowerSeries ℤ :=
  ∏ j, geom (a j)

private theorem geom_cancel (a : ℤ) :
    (1 + PowerSeries.C a * PowerSeries.X) * geom a = 1 := by
  ext k
  rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_one]
  cases k with
  | zero => simp [geom, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [geom, pow_succ]
    ring

theorem coeff_mul_range (m : ℕ) (P Q : PowerSeries ℤ) :
    coeff m (P * Q) = ∑ p ∈ Finset.range (m + 1), coeff p P * coeff (m - p) Q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    ((↑(∏ i ∈ s, f i)) : PowerSeries ℤ) = ∏ i ∈ s, (↑(f i) : PowerSeries ℤ) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

theorem seg_cancel {e : ℕ} (a : Fin e → ℤ) :
    ((chernPoly a : Polynomial ℤ) : PowerSeries ℤ) * seg a = 1 := by
  classical
  simp only [chernPoly, seg, coe_prod, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, ← Finset.prod_mul_distrib,
    geom_cancel, Finset.prod_const_one]

theorem seg_class {e : ℕ} (a : Fin e → ℤ) (m : ℕ) :
    segreClass a m = coeff m (seg a) := by
  classical
  rw [segreClass, ← Polynomial.coeff_coe]
  unfold segreSeries seg
  rw [coe_prod]
  suffices h : ∀ (s : Finset (Fin e)) (k : ℕ), k ≤ m →
      coeff k (∏ j ∈ s, ((∑ r ∈ Finset.range (m + 1), C ((-a j) ^ r) * X ^ r :
        Polynomial ℤ) : PowerSeries ℤ)) = coeff k (∏ j ∈ s, geom (a j)) by
    exact h Finset.univ m le_rfl
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro k hk
    simp only [Finset.prod_insert hj, coeff_mul_range]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
    rw [ih _ (le_trans (Nat.sub_le ..) hk), Polynomial.coeff_coe]
    congr 1
    simp only [geom, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      PowerSeries.coeff_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro r hr hri
      simp [Ne.symm hri]
    · simp [Finset.mem_range, Nat.lt_succ_of_le him]

private theorem porteous_eq (n : ℕ) {e : ℕ} (a : Fin e → ℤ)
    (b : Fin (n + e - 1) → ℤ) :
    porteousCorank1 n a b = coeff n ((chernPoly b : PowerSeries ℤ) * seg a) := by
  simp only [porteousCorank1, seg_class, coeff_mul_range, Polynomial.coeff_coe]

theorem kernel_eq (n e : ℕ) (he : 1 ≤ e) (a : Fin e → ℤ)
    (b : Fin (n + e - 1) → ℤ) :
    kernelIncidenceDeg n a b = porteousCorank1 n a b := by
  unfold kernelIncidenceDeg porteousCorank1
  symm
  calc
    _ = ∑ p ∈ Finset.range (n + 1), (chernPoly b).coeff p *
        (if n + e - 1 - p < e - 1 then 0 else segreClass a (n + e - 1 - p - (e - 1))) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.mem_range.mp hp
      rw [if_neg (by omega), show n + e - 1 - p - (e - 1) = n - p by omega]
    _ = _ := ?_
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro p hp hpn
  have hp' := Finset.mem_range.mp hp
  have hpn' : n + 1 ≤ p := by simpa [Finset.mem_range, not_lt] using hpn
  rw [if_pos (by omega), mul_zero]

private noncomputable def linearProd {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    Polynomial ℤ := ∏ j ∈ s, (X + C (a j))

private theorem linear_monic {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (linearProd s a).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (a i)

private theorem linear_degree {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (linearProd s a).natDegree = s.card := by
  unfold linearProd
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (a i))]
  simp only [Polynomial.natDegree_X_add_C]
  simp

private theorem reflect_linear {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (linearProd s a).reflect s.card = ∏ j ∈ s, (1 + C (a j) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearProd]
  | @insert j s hj ih =>
    have h : linearProd (insert j s) a = (X + C (a j)) * linearProd s a := by
      simp [linearProd, hj]
    rw [h, Finset.card_insert_of_notMem hj, add_comm s.card 1,
      Polynomial.reflect_mul _ _ (by rw [Polynomial.natDegree_X_add_C] : (X + C (a j)).natDegree ≤ 1)
        (linear_degree s a).le, ih, Finset.prod_insert hj,
      Polynomial.reflect_add, Polynomial.reflect_C]
    have hx : (X : Polynomial ℤ).reflect 1 = 1 := by
      exact Polynomial.ext fun k => by
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp
          | succ k => simp
    rw [hx, pow_one]

private theorem reflect_chern {m : ℕ} (a : Fin m → ℤ) :
    (linearProd Finset.univ a).reflect m = chernPoly a := by
  simpa [chernPoly] using reflect_linear Finset.univ a

private theorem chern_degree {m : ℕ} (a : Fin m → ℤ) :
    (linearProd Finset.univ a).natDegree = m := by
  simpa using linear_degree Finset.univ a

private theorem coeff_remainder (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e)
    (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) :
    porteousCorank1 n a b =
      ((linearProd Finset.univ b) %ₘ (linearProd Finset.univ a)).coeff (e - 1) := by
  let f := n + e - 1
  let A := linearProd Finset.univ a
  let B := linearProd Finset.univ b
  let R := B %ₘ A
  let Q := B /ₘ A
  change _ = R.coeff (e - 1)
  have hA : A.natDegree = e := chern_degree a
  have hB : B.natDegree = f := chern_degree b
  have hm : A.Monic := linear_monic _ _
  have hR : R.natDegree < e := by
    rw [← hA]
    apply Polynomial.natDegree_modByMonic_lt B hm
    intro hh
    simp [hh] at hA
    omega
  have hQ : Q.natDegree ≤ f - e := by
    rw [Polynomial.natDegree_divByMonic B hm, hA, hB]
  have hdecomp : R + A * Q = B := Polynomial.modByMonic_add_div B A
  have hrev : chernPoly b = R.reflect f + chernPoly a * Q.reflect (f - e) := by
    rw [← reflect_chern b, ← reflect_chern a]
    change B.reflect f = _
    have hf : e + (f - e) = f := by dsimp [f]; omega
    have hh := Polynomial.reflect_mul A Q hA.le hQ
    rw [hf] at hh
    rw [← hdecomp, Polynomial.reflect_add, hh]
  rw [porteous_eq, hrev, Polynomial.coe_add, Polynomial.coe_mul, add_mul,
    show (↑(chernPoly a) : PowerSeries ℤ) * ↑(Q.reflect (f - e)) * seg a =
      ↑(Q.reflect (f - e)) by
        rw [mul_comm (↑(chernPoly a) : PowerSeries ℤ), mul_assoc, seg_cancel, mul_one],
    map_add, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (show (Q.reflect (f - e)).natDegree < n by
        refine Polynomial.natDegree_reflect_le.trans_lt ?_
        rw [max_eq_left hQ]
        dsimp [f]
        omega), add_zero, coeff_mul_range]
  rw [Finset.sum_eq_single n]
  · have hnf : n ≤ f := by dsimp [f]; omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_reflect, Polynomial.revAt_le hnf,
      show f - n = e - 1 by dsimp [f]; omega, Nat.sub_self]
    have hzero : coeff 0 (seg a) = 1 := by
      simp [seg, geom, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hzero, mul_one]
  · intro i hi hin
    have hi' := Finset.mem_range.mp hi
    have hif : i ≤ f := by dsimp [f]; omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_reflect, Polynomial.revAt_le hif,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [f]; omega), zero_mul]
  · simp

private theorem linear_shift {ι : Type*} (s : Finset ι) (a : ι → ℤ) (c : ℤ) :
    linearProd s (fun j => a j + c) = (linearProd s a).comp (X + C c) := by
  unfold linearProd
  change _ = Polynomial.compRingHom (X + C c) _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  change X + C (a i + c) = (X + C (a i)).comp (X + C c)
  rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
  abel

theorem twist (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e)
    (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) (c : ℤ) :
    porteousCorank1 n (fun j => a j + c) (fun i => b i + c) =
      porteousCorank1 n a b := by
  rw [coeff_remainder n e hn he, coeff_remainder n e hn he, linear_shift, linear_shift]
  let A := linearProd Finset.univ a
  let B := linearProd Finset.univ b
  let R := B %ₘ A
  let Q := B /ₘ A
  let T : Polynomial ℤ := X + C c
  have hm : A.Monic := linear_monic _ _
  have hA : A.natDegree = e := chern_degree a
  have hR : R.natDegree < e := by
    rw [← hA]
    apply Polynomial.natDegree_modByMonic_lt B hm
    intro hh
    simp [hh] at hA
    omega
  have hT : T.natDegree = 1 := Polynomial.natDegree_X_add_C c
  have hRT : (R.comp T).natDegree ≤ R.natDegree := by
    simpa [hT] using (Polynomial.natDegree_comp_le (p := R) (q := T))
  have hAT : (A.comp T).natDegree = e := by
    rw [Polynomial.natDegree_comp, hA, hT, mul_one]
  have hdec : R.comp T + A.comp T * Q.comp T = B.comp T := by
    simpa only [Polynomial.coe_compRingHom, map_add, map_mul] using
      congrArg (Polynomial.compRingHom T) (Polynomial.modByMonic_add_div B A)
  have heq : R.comp T = B.comp T %ₘ A.comp T := by
    symm
    apply (Polynomial.div_modByMonic_unique (Q.comp T) (R.comp T) (hm.comp_X_add_C c) ⟨hdec, ?_⟩).2
    exact Polynomial.degree_lt_degree (hRT.trans_lt (hR.trans_eq hAT.symm))
  change (B.comp T %ₘ A.comp T).coeff (e - 1) = R.coeff (e - 1)
  rw [← heq]
  by_cases h : R.natDegree = e - 1
  · have hc := Polynomial.coeff_comp_degree_mul_degree (p := R) (q := T) (by omega)
    rw [h, hT, mul_one] at hc
    rw [show T.leadingCoeff = 1 from Polynomial.leadingCoeff_X_add_C c,
      one_pow, mul_one, Polynomial.leadingCoeff, h] at hc
    exact hc
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hRT.trans_lt (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem coeff_lower (P Q : PowerSeries ℤ) (m i : ℕ) (hi : i ≤ m)
    (hP : ∀ k, 0 ≤ coeff k P) (hQ : ∀ k, 0 ≤ coeff k Q) :
    coeff i P * coeff (m - i) Q ≤ coeff m (P * Q) := by
  rw [coeff_mul_range]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hP k) (hQ (m - k)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem coeff_nonneg_mul (P Q : PowerSeries ℤ)
    (hP : ∀ k, 0 ≤ coeff k P) (hQ : ∀ k, 0 ≤ coeff k Q) (m : ℕ) :
    0 ≤ coeff m (P * Q) :=
  (mul_nonneg (hP 0) (hQ _)).trans (coeff_lower P Q m 0 (Nat.zero_le m) hP hQ)

private theorem seg_nonneg {e : ℕ} (a : Fin e → ℤ) (ha : ∀ j, a j ≤ 0) :
    ∀ k, 0 ≤ coeff k (seg a) := by
  classical
  unfold seg
  apply Finset.prod_induction _ (fun S : PowerSeries ℤ => ∀ k, 0 ≤ coeff k S)
  · exact coeff_nonneg_mul
  · intro k
    simp only [PowerSeries.coeff_one]
    split <;> norm_num
  · intro i hi k
    simp only [geom, PowerSeries.coeff_mk]
    exact pow_nonneg (neg_nonneg.mpr (ha i)) _

private theorem chern_pos {ι : Type*} (s : Finset ι) (b : ι → ℤ)
    (hb : ∀ i ∈ s, 0 < b i) :
    (∀ k, 0 ≤ coeff k (∏ i ∈ s, (1 + PowerSeries.C (b i) * PowerSeries.X))) ∧
    (∀ k ≤ s.card, 0 < coeff k (∏ i ∈ s, (1 + PowerSeries.C (b i) * PowerSeries.X))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro k
      simp only [Finset.prod_empty, PowerSeries.coeff_one]
      split <;> norm_num
    · intro k hk
      have : k = 0 := by simpa using hk
      simp [this]
  | @insert j s hj ih =>
    obtain ⟨hS, hSpos⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hjpos := hb j (Finset.mem_insert_self j s)
    let L : PowerSeries ℤ := 1 + PowerSeries.C (b j) * PowerSeries.X
    let S : PowerSeries ℤ := ∏ i ∈ s, (1 + PowerSeries.C (b i) * PowerSeries.X)
    have hL : ∀ k, coeff k L = (if k = 0 then 1 else 0) + (if k = 1 then b j else 0) := by
      intro k
      simp only [L, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, mul_ite, mul_one, mul_zero]
    have hLnon : ∀ k, 0 ≤ coeff k L := by
      intro k
      rw [hL]
      split <;> split <;> omega
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    change (∀ k, 0 ≤ coeff k (L * S)) ∧ ∀ k ≤ s.card + 1, 0 < coeff k (L * S)
    refine ⟨coeff_nonneg_mul L S hLnon hS, ?_⟩
    intro k hk
    cases k with
    | zero =>
      have h := coeff_lower L S 0 0 le_rfl hLnon hS
      have hpos := hSpos 0 (Nat.zero_le _)
      change 0 < coeff 0 S at hpos
      simpa [hL] using hpos.trans_le (by simpa [hL] using h)
    | succ k =>
      have h := coeff_lower L S (k + 1) 1 (by omega) hLnon hS
      have hpos := hSpos k (by omega)
      change 0 < coeff k S at hpos
      exact (mul_pos hjpos hpos).trans_le (by simpa [hL] using h)

theorem positive (n e : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e)
    (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) (hab : ∀ i j, a j < b i) :
    0 < porteousCorank1 n a b := by
  classical
  let values := Finset.univ.image a
  have hex : values.Nonempty := ⟨a ⟨0, by omega⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  let M := values.max' hex
  have hM : M ∈ values := Finset.max'_mem _ _
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hM
  let a' : Fin e → ℤ := fun i => a i + -M
  let b' : Fin (n + e - 1) → ℤ := fun i => b i + -M
  have ha' (i : Fin e) : a' i ≤ 0 := by
    have h := values.le_max' (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
    change a i ≤ M at h
    change a i + -M ≤ 0
    omega
  have hb' (i : Fin (n + e - 1)) : 0 < b' i := by
    have h := hab i j
    change 0 < b i + -M
    omega
  rw [← twist n e hn he a b (-M)]
  change 0 < porteousCorank1 n a' b'
  rw [porteous_eq]
  have hseg : coeff 0 (seg a') = 1 := by
    simp [seg, geom, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have ⟨hc, hp⟩ := chern_pos Finset.univ b' (fun i _ => hb' i)
  have heq : (↑(chernPoly b') : PowerSeries ℤ) =
      ∏ i, (1 + PowerSeries.C (b' i) * PowerSeries.X) := by
    simp only [chernPoly, coe_prod, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  rw [heq]
  have h := coeff_lower _ (seg a') n n le_rfl hc (seg_nonneg a' ha')
  have hp' := hp n (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  simpa [hseg] using hp'.trans_le (by simpa [hseg] using h)

theorem example_degree :
    porteousCorank1 2 (fun _ : Fin 2 => 0) (fun _ : Fin 3 => 1) = 3 := by
  rw [porteous_eq]
  have hg : geom 0 = 1 := by
    ext k
    cases k <;> simp [geom, PowerSeries.coeff_one]
  rw [show seg (fun _ : Fin 2 => 0) = 1 by simp [seg, hg], mul_one, Polynomial.coeff_coe]
  have h : chernPoly (fun _ : Fin 3 => 1) = (1 + X) ^ 3 := by
    simp [chernPoly]
  rw [h, Polynomial.coeff_one_add_X_pow]
  decide

theorem transverse {K : Type*} [Field K] (p : K × K × K) :
    rankLeOne32 (transMat32 p) ↔
      (p.2.1 = 0 ∧ p.2.2 = 0) ∨ (p.1 = 0 ∧ p.2.2 = 0) ∨ (p.1 = 0 ∧ p.2.1 = 0) := by
  simp [rankLeOne32, transMat32, mul_eq_zero]
  tauto

theorem excess {K : Type*} [Field K] (p : K × K × K) :
    rankLeOne32 (excessMat32 p) ↔ p.2.2 = 0 ∨ (p.1 = 0 ∧ p.2.1 = 0) := by
  simp [rankLeOne32, excessMat32, mul_eq_zero]
  tauto

theorem kernel_point {K : Type*} [Field K] (v : K × K) :
    inKernel32 (excessMat32 (0, 0, (1 : K))) v ↔ v.2 = 0 := by
  constructor
  · intro h
    simpa [excessMat32] using h 0
  · intro h i
    fin_cases i <;> simp [excessMat32, h]

theorem kernel_line {K : Type*} [Field K] (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0)
    (v : K × K) : inKernel32 (excessMat32 (x, y, 0)) v ↔ v.1 = 0 := by
  constructor
  · intro h
    rcases hxy with hx | hy
    · have h0 : x * v.1 = 0 := by simpa [excessMat32] using h 0
      exact (mul_eq_zero.mp h0).resolve_left hx
    · have h1 : y * v.1 = 0 := by simpa [excessMat32] using h 1
      exact (mul_eq_zero.mp h1).resolve_left hy
  · intro h i
    fin_cases i <;> simp [excessMat32, h]

end OMAMo508239

theorem OMA.solution : type_of% @OMA.S_mo_508239.main := by
  refine ⟨?_, OMAMo508239.kernel_eq, OMAMo508239.twist, OMAMo508239.positive,
    OMAMo508239.example_degree, ?_⟩
  · intro e a m
    simp only [OMAMo508239.seg_class, ← Polynomial.coeff_coe]
    rw [← OMAMo508239.coeff_mul_range, OMAMo508239.seg_cancel, PowerSeries.coeff_one]
  · intro K _
    exact ⟨OMAMo508239.transverse, OMAMo508239.excess, OMAMo508239.kernel_point,
      OMAMo508239.kernel_line⟩
