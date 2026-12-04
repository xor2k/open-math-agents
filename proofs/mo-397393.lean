import OMAStatements.S_mo_397393
open OMA.S_mo_397393

namespace Mo397393

open Matrix

abbrev SL (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

def tr {K : Type} [Field K] (A : SL K) : K :=
  A.1 0 0 + A.1 1 1

lemma cube_iff {K : Type} [Field K] (A : SL K) :
    A ^ 3 = 1 ↔ A = 1 ∨ tr A = -1 := by
  let M : Matrix (Fin 2) (Fin 2) K := A.1
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← det_fin_two]
    exact Matrix.SpecialLinearGroup.det_coe A
  have hc : M ^ 2 + 1 = tr A • M := by
    apply Matrix.ext
    intro i j
    dsimp [M] at hd
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, tr, M]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  have he : M ^ 3 - 1 = (tr A + 1) • (M ^ 2 - M) := calc
    M ^ 3 - 1 = (M - 1) * ((M ^ 2 + 1) + M) := by noncomm_ring
    _ = (tr A + 1) • (M ^ 2 - M) := by
      have hm : tr A • M + M = (tr A + 1) • M := by rw [add_smul, one_smul]
      rw [hc, hm, mul_smul_comm, sub_mul, one_mul, pow_two]
  have hcoe : A ^ 3 = 1 ↔ M ^ 3 = 1 := by
    constructor
    · intro h
      simpa only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] using
        congrArg (fun B : SL K => B.1) h
    · intro h
      apply Subtype.ext
      simpa only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] using h
  rw [hcoe, ← sub_eq_zero, he, smul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hsq : M ^ 2 = M ↔ A = 1 := by
    constructor
    · intro h
      have hh : A ^ 2 = A := by
        apply Subtype.ext
        simpa only [Matrix.SpecialLinearGroup.coe_pow] using h
      have hh' : A * A = A * 1 := by simpa [pow_two] using hh
      exact mul_left_cancel hh'
    · intro h
      simp [M, h]
  rw [hsq, or_comm]

def traceMatrix {K : Type} [Field K] (a b c : K)
    (h : a * (-1 - a) - b * c = 1) : SL K :=
  ⟨!![a, b; c, -1 - a], by simpa [det_fin_two] using h⟩

lemma traceMatrix_tr {K : Type} [Field K] (a b c : K) (h) :
    tr (traceMatrix a b c h) = -1 := by
  simp [tr, traceMatrix]

lemma trace_entry {K : Type} [Field K] (A : SL K) (h : tr A = -1) :
    A.1 1 1 = -1 - A.1 0 0 := by
  unfold tr at h
  linear_combination h

lemma trace_det {K : Type} [Field K] (A : SL K) (h : tr A = -1) :
    A.1 0 0 * (-1 - A.1 0 0) - A.1 0 1 * A.1 1 0 = 1 := by
  rw [← trace_entry A h, ← det_fin_two]
  exact Matrix.SpecialLinearGroup.det_coe A

abbrev TraceSet (K : Type) [Field K] := {A : SL K // tr A = -1}

abbrev RootSet (K : Type) [Field K] := {a : K // a ^ 2 + a + 1 = 0}

def traceZeroEquiv (K : Type) [Field K] :
    {A : TraceSet K // A.1.1 0 1 = 0} ≃ RootSet K × K where
  toFun A := (⟨A.1.1.1 0 0, by
    have h := trace_det A.1.1 A.1.2
    rw [A.2, zero_mul, sub_zero] at h
    linear_combination -h⟩, A.1.1.1 1 0)
  invFun x := ⟨⟨traceMatrix x.1.1 0 x.2 (by linear_combination -x.1.2),
    traceMatrix_tr ..⟩, rfl⟩
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact A.2.symm
    · rfl
    · exact (trace_entry A.1.1 A.1.2).symm
  right_inv x := rfl

def traceNonzeroEquiv (K : Type) [Field K] :
    {A : TraceSet K // ¬ A.1.1 0 1 = 0} ≃ K × Kˣ where
  toFun A := (A.1.1.1 0 0, Units.mk0 (A.1.1.1 0 1) A.2)
  invFun x := ⟨⟨traceMatrix x.1 x.2 ((x.1 * (-1 - x.1) - 1) / x.2) (by
    have hn := x.2.ne_zero
    field_simp
    ring), traceMatrix_tr ..⟩, x.2.ne_zero⟩
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change (A.1.1.1 0 0 * (-1 - A.1.1.1 0 0) - 1) / A.1.1.1 0 1 = A.1.1.1 1 0
      apply (div_eq_iff (A.2)).2
      linear_combination trace_det A.1.1 A.1.2
    · exact (trace_entry A.1.1 A.1.2).symm
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Units.ext
      rfl

lemma cube_card {K : Type} [Field K] [Fintype K] (h3 : (3 : K) ≠ 0) :
    Nat.card {A : SL K // A ^ 3 = 1} =
      1 + Nat.card (RootSet K) * Fintype.card K +
        Fintype.card K * (Fintype.card K - 1) := by
  classical
  let C := {A : SL K // A ^ 3 = 1}
  have ht : tr (1 : SL K) ≠ -1 := by
    intro h
    change (1 : K) + 1 = -1 at h
    apply h3
    linear_combination h
  have hi : {A : C // A.1 = 1} ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨⟨1, by simp⟩, rfl⟩
    left_inv := fun A => Subtype.ext (Subtype.ext A.2.symm)
    right_inv := fun _ => rfl }
  have hn : {A : C // ¬ A.1 = 1} ≃ TraceSet K := {
    toFun := fun A => ⟨A.1.1, ((cube_iff A.1.1).mp A.1.2).resolve_left A.2⟩
    invFun := fun A => ⟨⟨A.1, (cube_iff A.1).mpr (Or.inr A.2)⟩, fun h => ht (h ▸ A.2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change Nat.card C = _
  rw [Nat.card_congr (Equiv.sumCompl (fun A : C => A.1 = 1)).symm,
    Nat.card_sum, Nat.card_congr hi, Nat.card_unique, Nat.card_congr hn,
    Nat.card_congr (Equiv.sumCompl (fun A : TraceSet K => A.1.1 0 1 = 0)).symm,
    Nat.card_sum, Nat.card_congr (traceZeroEquiv K), Nat.card_congr (traceNonzeroEquiv K),
    Nat.card_prod, Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card (α := K)]
  omega

lemma root_cube {K : Type} [Field K] {r : K} (hr : r ^ 2 + r + 1 = 0) :
    r ^ 3 = 1 := by
  linear_combination (r - 1) * hr

lemma root_exists {K : Type} [Field K] [Fintype K]
    (hd : 3 ∣ Fintype.card K - 1) : ∃ r : K, r ^ 2 + r + 1 = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card] at hg
  obtain ⟨k, hk⟩ := hd
  have hp := Fintype.one_lt_card (α := K)
  have hkpos : 0 < k := by omega
  have hcube : (g ^ k) ^ 3 = 1 := by
    rw [← pow_mul, Nat.mul_comm k 3, ← hk, ← hg, pow_orderOf_eq_one]
  have hne : (g ^ k : Kˣ) ≠ 1 := by
    intro h
    have hh := Nat.le_of_dvd hkpos (orderOf_dvd_iff_pow_eq_one.mpr h)
    omega
  let r : K := (g ^ k : Kˣ).val
  have hrne : r ≠ 1 := fun h => hne (Units.ext h)
  have hrc : r ^ 3 = 1 := by
    simpa only [r, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : Kˣ => (u : K)) hcube
  refine ⟨r, (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hrne)⟩
  linear_combination hrc

lemma root_empty {K : Type} [Field K] [Fintype K] (h3 : (3 : K) ≠ 0)
    (hd : ¬ 3 ∣ Fintype.card K - 1) : Nat.card (RootSet K) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro r
  have hr0 : r.1 ≠ 0 := by
    intro h
    have hh := r.2
    rw [h] at hh
    simp at hh
  have hr1 : r.1 ≠ 1 := by
    intro h
    have hh := r.2
    rw [h] at hh
    apply h3
    linear_combination hh
  let u := Units.mk0 r.1 hr0
  have huc : u ^ 3 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact root_cube r.2
  have hu : orderOf u = 3 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_iff_pow_eq_one.mpr huc)).resolve_left
      (fun h => hr1 (congrArg (fun v : Kˣ => (v : K)) (orderOf_eq_one_iff.mp h)))
  have hh := orderOf_dvd_natCard u
  rw [hu, Nat.card_units, Nat.card_eq_fintype_card] at hh
  exact hd hh

lemma root_card_two {K : Type} [Field K] [Fintype K] (h3 : (3 : K) ≠ 0)
    (hd : 3 ∣ Fintype.card K - 1) : Nat.card (RootSet K) = 2 := by
  obtain ⟨r, hr⟩ := root_exists hd
  have hr' : r ≠ -1 - r := by
    intro he
    have he' : 2 * r + 1 = 0 := by linear_combination he
    apply h3
    linear_combination 4 * hr - (2 * r + 1) * he'
  have hs : {x : K | x ^ 2 + x + 1 = 0} = ({r, -1 - r} : Set K) := by
    ext x
    change x ^ 2 + x + 1 = 0 ↔ x = r ∨ x = -1 - r
    constructor
    · intro hx
      have hh : (x - r) * (x - (-1 - r)) = 0 := by linear_combination hx - hr
      simpa only [mul_eq_zero, sub_eq_zero] using hh
    · rintro (rfl | rfl)
      · exact hr
      · linear_combination hr
  change Set.ncard {x : K | x ^ 2 + x + 1 = 0} = 2
  rw [hs, Set.ncard_pair hr']

lemma prime_factor_two (n : ℕ) (h : n % 3 = 2) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime n hn => exact ⟨n, hn, dvd_rfl, h⟩
  | mul a b ha hb =>
    by_cases h₁ : a % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ha h₁
      exact ⟨p, hp, dvd_mul_of_dvd_left hd b, hm⟩
    by_cases h₂ : b % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := hb h₂
      exact ⟨p, hp, dvd_mul_of_dvd_right hd a, hm⟩
    exfalso
    rw [← Nat.mod_mul_mod] at h
    have h₁' : a % 3 = 0 ∨ a % 3 = 1 := by omega
    have h₂' : b % 3 = 0 ∨ b % 3 = 1 := by omega
    rcases h₁' with h₁' | h₁' <;> rcases h₂' with h₂' | h₂' <;>
      simp [h₁', h₂'] at h

lemma large_prime_two (B : ℕ) : ∃ p, B < p ∧ Nat.Prime p ∧ p % 3 = 2 := by
  let t := 3 * B.factorial - 1
  have hp := Nat.factorial_pos B
  have ht : t + 1 = 3 * B.factorial := by dsimp [t]; omega
  have hm : t % 3 = 2 := by omega
  obtain ⟨p, hp', hd, hm'⟩ := prime_factor_two t hm
  refine ⟨p, ?_, hp', hm'⟩
  by_contra! h
  have hdf := hp'.dvd_factorial.mpr h
  have hdt : p ∣ t + 1 := by
    rw [ht]
    exact dvd_mul_of_dvd_right hdf 3
  have hd1 := Nat.dvd_sub hdt hd
  rw [Nat.add_sub_cancel_left] at hd1
  exact hp'.not_dvd_one hd1

lemma char_three_ne_zero (K : Type) [Field K] (h : 3 < ringChar K) : (3 : K) ≠ 0 := by
  intro hz
  have hd : ringChar K ∣ 3 := ringChar.dvd (x := 3) (by exact_mod_cast hz)
  have hc := Nat.le_of_dvd (by decide : 0 < 3) hd
  omega

lemma square_mod_three {p : ℕ} (hp : Nat.Prime p) (h : 3 < p) :
    p ^ 2 % 3 = 1 := by
  have hn : p % 3 ≠ 0 := by
    intro hz
    have hd := Nat.dvd_iff_mod_eq_zero.mpr hz
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  rw [pow_two, Nat.mul_mod p p 3]
  have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hr with hr | hr <;> rw [hr]

lemma card_eval {K : Type} [Field K] [Fintype K] (h3 : (3 : K) ≠ 0) :
    (Nat.card {A : SL K // A ^ 3 = 1} : ℝ) =
      (Fintype.card K : ℝ) ^ 2 +
        (Nat.card (RootSet K) - 1 : ℝ) * (Fintype.card K : ℝ) + 1 := by
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [cube_card h3]
  push_cast [Nat.cast_sub hq]
  ring

end Mo397393

open Mo397393

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  classical
  rintro ⟨P, N, hP⟩
  let Q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.X + 1
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.not_finite.mp
    intro hf
    have hb := hf.bddAbove
    obtain ⟨x, hx⟩ := hb
    obtain ⟨n, hn⟩ := exists_nat_gt x
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max (N + 1) (max 4 n))
    have hN : N < p := by omega
    have hp3 : 3 < p := by omega
    have hnp : n ≤ p := by omega
    let : Fact (Nat.Prime p) := ⟨hprime⟩
    let K := GaloisField p 2
    let : Fintype K := Fintype.ofFinite K
    have hc : ringChar K = p := ringChar.eq K p
    have hcard : Fintype.card K = p ^ 2 := (Nat.card_eq_fintype_card (α := K)).symm.trans
      (GaloisField.card p 2 (by decide))
    have hd : 3 ∣ Fintype.card K - 1 := by
      have hm := square_mod_three hprime hp3
      rw [hcard, Nat.dvd_iff_mod_eq_zero]
      omega
    have hz : (3 : K) ≠ 0 := char_three_ne_zero K (by simpa only [hc] using hp3)
    have he := hP K (by simpa only [hc] using hN)
    rw [card_eval hz, root_card_two hz hd] at he
    have hm : (Fintype.card K : ℝ) ∈ {y | P.eval y = Q.eval y} := by
      change P.eval (Fintype.card K : ℝ) = Q.eval (Fintype.card K : ℝ)
      rw [← he]
      simp [Q]
      ring
    have hle : n ≤ Fintype.card K := by
      rw [hcard]
      exact hnp.trans (Nat.le_self_pow (by decide) p)
    have hle' : (n : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hle
    exact (not_lt_of_ge (hx hm)) (hn.trans_le hle')
  obtain ⟨p, hp, hprime, hm⟩ := large_prime_two (max N 3)
  have hpN : N < p := by omega
  have hp3 : 3 < p := by omega
  let : Fact (Nat.Prime p) := ⟨hprime⟩
  let : NeZero p := ⟨hprime.ne_zero⟩
  let K := ZMod p
  have hc : ringChar K = p := ZMod.ringChar_zmod_n p
  have hcard : Fintype.card K = p := ZMod.card p
  have hd : ¬ 3 ∣ Fintype.card K - 1 := by
    rw [hcard, Nat.dvd_iff_mod_eq_zero]
    omega
  have hz : (3 : K) ≠ 0 := char_three_ne_zero K (by simpa only [hc] using hp3)
  have he := hP K (by simpa only [hc] using hpN)
  rw [card_eval hz, root_empty hz hd, hPQ] at he
  simp [Q, hcard] at he
  have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  linarith
