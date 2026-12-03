import OMAStatements.S_mo_285791

open OMA.S_mo_285791
open scoped BigOperators

namespace OMA.Mo285791

lemma prefix_mul_le {d k : ℕ} (hkd : k ≤ d) {x : Fin d → ℝ}
    (hx : Antitone x) (hn : ∀ j, 0 ≤ x j) (i : Fin d) (hi : k ≤ i.val) :
    (k : ℝ) * x i ≤ ∑ j : Fin d, x j := by
  let e : Fin k ↪ Fin d :=
    ⟨Fin.castLE hkd, fun a b h =>
      Fin.ext (show a.val = b.val from congrArg (fun j : Fin d => j.val) h)⟩
  calc
    (k : ℝ) * x i = ∑ _j : Fin k, x i := by simp [nsmul_eq_mul]
    _ ≤ ∑ j : Fin k, x (e j) := by
      apply Finset.sum_le_sum
      intro j _
      apply hx
      change j.val ≤ i.val
      exact j.isLt.le.trans hi
    _ = (Finset.univ.map e).sum x := by rw [Finset.sum_map]
    _ ≤ ∑ j : Fin d, x j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hn j)

def threshold {d : ℕ} (f : Fin d → ℕ) (n : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => n ≤ f i)

lemma mem_threshold {d : ℕ} {f : Fin d → ℕ} {n : ℕ} {i : Fin d} :
    i ∈ threshold f n ↔ n ≤ f i := by
  simp [threshold]

lemma threshold_card_lt {d : ℕ} {f g : Fin d → ℕ}
    (hf : Antitone f) (hg : Antitone g) {i : Fin d} (hlt : f i < g i) :
    (threshold f (g i)).card < (threshold g (g i)).card := by
  have hsub : threshold f (g i) ⊆ threshold g (g i) := by
    intro j hj
    have hjf : g i ≤ f j := mem_threshold.mp hj
    have hji : j ≤ i := by
      by_contra hn
      have hij : i ≤ j := (lt_of_not_ge hn).le
      exact (not_le_of_gt hlt) (hjf.trans (hf hij))
    exact mem_threshold.mpr (hg hji)
  have hmem : i ∈ threshold g (g i) := mem_threshold.mpr le_rfl
  by_contra hn
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_not_gt hn)
  have hmem' : i ∈ threshold f (g i) := heq.symm ▸ hmem
  exact (not_le_of_gt hlt) (mem_threshold.mp hmem')

abbrev PackingRecord (k B M : ℕ) :=
  (Fin k → Fin M) × (Fin (B + 1) → Fin M)

end OMA.Mo285791

open OMA.Mo285791

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_285791.main := by
  classical
  intro ε hε h
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨C, hC⟩ := exists_nat_gt (1 / ε)
  have hCpos : (0 : ℝ) < C := (div_pos zero_lt_one hε).trans hC
  have hCnat : 0 < C := by exact_mod_cast hCpos
  have hC1 : 1 ≤ C := by omega
  have hεC : 1 / (C : ℝ) ≤ ε := by
    apply (div_le_iff₀ hCpos).2
    calc
      (1 : ℝ) ≤ (C : ℝ) * ε := ((div_lt_iff₀ hε).mp hC).le
      _ = ε * (C : ℝ) := mul_comm _ _
  let A : ℝ := 4 * (C : ℝ) + 2
  have hA : 0 < A := by dsimp [A]; positivity
  let u : ℝ := t / (2 * A)
  have hu : 0 < u := by dsimp [u]; positivity
  have hAu : A * u = t / 2 := by
    change A * (t / (2 * A)) = t / 2
    field_simp [hA.ne'] <;> ring
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * (C : ℝ) + 1) / (u ^ 3 / 6))
  obtain ⟨d, N, p, hD, hN, hp, hsep⟩ := h ((K + 1) ^ 2)
  let k := Nat.sqrt d
  have hKk : K + 1 ≤ k := Nat.le_sqrt'.2 hD
  have hk : 1 ≤ k := by omega
  have hkd : k ≤ d := Nat.sqrt_le_self d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkSq : (k : ℝ) ^ 2 ≤ d := by
    exact_mod_cast (show k ^ 2 ≤ d from Nat.sqrt_le' d)
  have hdSq : (d : ℝ) < ((k : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show d < (k + 1) ^ 2 from Nat.lt_succ_sqrt' d)
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    simpa only [one_mul, pow_two] using
      mul_le_mul_of_nonneg_right hkR (show (0 : ℝ) ≤ k by positivity)
  have hdbd : (d : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    nlinarith only [hdSq, hkk, hkR]
  let s : ℝ := (C : ℝ) * (d : ℝ)
  have hs : 0 < s := mul_pos hCpos hdpos
  let r (a : Fin N) (i : Fin d) : ℕ := Nat.floor (s * p a i)
  have hlo (a : Fin N) (i : Fin d) : (r a i : ℝ) ≤ s * p a i :=
    Nat.floor_le (mul_nonneg hs.le ((hp a).2.1 i))
  have hhi (a : Fin N) (i : Fin d) : s * p a i < (r a i : ℝ) + 1 :=
    Nat.lt_floor_add_one (s * p a i)
  have hrAnti (a : Fin N) : Antitone (r a) := by
    intro i j hij
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left ((hp a).1 hij) hs.le)
  have hrBound (a : Fin N) (i : Fin d) : r a i ≤ C * d := by
    have hp1 : p a i ≤ 1 := by
      calc
        p a i ≤ ∑ j : Fin d, p a j :=
          Finset.single_le_sum (fun j _ => (hp a).2.1 j) (Finset.mem_univ i)
        _ = 1 := (hp a).2.2
    have hr : (r a i : ℝ) ≤ (C : ℝ) * (d : ℝ) := by
      calc
        (r a i : ℝ) ≤ s * p a i := hlo a i
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left hp1 hs.le
        _ = (C : ℝ) * (d : ℝ) := mul_one s
    exact_mod_cast hr
  let B : ℕ := 4 * C * k
  have hrTail (a : Fin N) (i : Fin d) (hi : k ≤ i.val) : r a i ≤ B := by
    have hmass : (k : ℝ) * p a i ≤ 1 := by
      calc
        (k : ℝ) * p a i ≤ ∑ j : Fin d, p a j :=
          prefix_mul_le hkd (hp a).1 (hp a).2.1 i hi
        _ = 1 := (hp a).2.2
    have hr : (r a i : ℝ) ≤ 4 * (C : ℝ) * (k : ℝ) := by
      calc
        (r a i : ℝ) ≤ s * p a i := hlo a i
        _ ≤ ((C : ℝ) * (4 * (k : ℝ) ^ 2)) * p a i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdbd hCpos.le) ((hp a).2.1 i)
        _ = (4 * (C : ℝ) * (k : ℝ)) * ((k : ℝ) * p a i) := by ring
        _ ≤ (4 * (C : ℝ) * (k : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = 4 * (C : ℝ) * (k : ℝ) := mul_one _
    change r a i ≤ 4 * C * k
    exact_mod_cast hr
  have hcut (a : Fin N) (j : Fin (B + 1)) :
      (threshold (r a) j.val).card ≤ C * d := by
    calc
      (threshold (r a) j.val).card ≤ d := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (threshold (r a) j.val)
      _ = 1 * d := (one_mul d).symm
      _ ≤ C * d := Nat.mul_le_mul_right d hC1
  let code (a : Fin N) : PackingRecord k B (C * d + 1) :=
    (fun j => ⟨r a (Fin.castLE hkd j), Nat.lt_succ_of_le (hrBound a _)⟩,
      fun j => ⟨(threshold (r a) j.val).card, Nat.lt_succ_of_le (hcut a j)⟩)
  have hno (a b : Fin N) (i : Fin d) (hi : k ≤ i.val)
      (hab : code a = code b) : ¬ r a i < r b i := by
    intro hlt
    let j : Fin (B + 1) := ⟨r b i, Nat.lt_succ_of_le (hrTail b i hi)⟩
    have hc : (threshold (r a) (r b i)).card = (threshold (r b) (r b i)).card :=
      congrArg (fun z : PackingRecord k B (C * d + 1) => (z.2 j).val) hab
    exact (ne_of_lt (threshold_card_lt (hrAnti a) (hrAnti b) hlt)) hc
  have hinj : Function.Injective code := by
    intro a b hab
    have heq (i : Fin d) : r a i = r b i := by
      by_cases hi : i.val < k
      · let j : Fin k := ⟨i.val, hi⟩
        have hj : Fin.castLE hkd j = i := Fin.ext rfl
        have he := congrArg (fun z : PackingRecord k B (C * d + 1) => (z.1 j).val) hab
        change r a (Fin.castLE hkd j) = r b (Fin.castLE hkd j) at he
        simpa only [hj] using he
      · have hk' : k ≤ i.val := le_of_not_gt hi
        exact le_antisymm (le_of_not_gt (hno b a i hk' hab.symm))
          (le_of_not_gt (hno a b i hk' hab))
    have hpoint (i : Fin d) : |p a i - p b i| ≤ 1 / s := by
      apply (le_div_iff₀ hs).2
      have hcast : (r a i : ℝ) = (r b i : ℝ) :=
        congrArg (fun n : ℕ => (n : ℝ)) (heq i)
      calc
        |p a i - p b i| * s = s * |p a i - p b i| := mul_comm _ _
        _ = |s * p a i - s * p b i| := by
          simp only [← mul_sub, abs_mul, abs_of_pos hs]
        _ ≤ 1 := abs_le.mpr
          ⟨by linarith only [hlo a i, hhi b i, hcast],
           by linarith only [hhi a i, hlo b i, hcast]⟩
    have hdist : (∑ i : Fin d, |p a i - p b i|) ≤ ε := by
      calc
        (∑ i : Fin d, |p a i - p b i|) ≤ ∑ _i : Fin d, (1 / s) :=
          Finset.sum_le_sum (fun i _ => hpoint i)
        _ = (d : ℝ) * (1 / s) := by simp [nsmul_eq_mul]
        _ = 1 / (C : ℝ) := by
          dsimp [s]
          field_simp [hCpos.ne', hdpos.ne'] <;> ring
        _ ≤ ε := hεC
    by_contra hne
    exact (not_le_of_gt (hsep a b hne)) hdist
  have hcard : N ≤ (C * d + 1) ^ (k + (B + 1)) := by
    rw [pow_add]
    simpa only [PackingRecord, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin]
      using Fintype.card_le_of_injective code hinj
  have hcardR : (N : ℝ) ≤ ((C : ℝ) * (d : ℝ) + 1) ^ (k + (B + 1)) := by
    exact_mod_cast hcard
  have hKreal : (K : ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
  have hcoef : 4 * (C : ℝ) + 1 ≤ (u ^ 3 / 6) * (k : ℝ) := by
    calc
      4 * (C : ℝ) + 1 ≤ (k : ℝ) * (u ^ 3 / 6) :=
        ((div_lt_iff₀ (show (0 : ℝ) < u ^ 3 / 6 by positivity)).1
          (hK.trans_le hKreal)).le
      _ = (u ^ 3 / 6) * (k : ℝ) := mul_comm _ _
  have hbase : (C : ℝ) * (d : ℝ) + 1 ≤ Real.exp (u * (k : ℝ)) := by
    calc
      (C : ℝ) * (d : ℝ) + 1 ≤ (C : ℝ) * (4 * (k : ℝ) ^ 2) + (k : ℝ) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hdbd hCpos.le) (hkR.trans hkk)
      _ = (4 * (C : ℝ) + 1) * (k : ℝ) ^ 2 := by ring
      _ ≤ ((u ^ 3 / 6) * (k : ℝ)) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = (u * (k : ℝ)) ^ 3 / 6 := by ring
      _ ≤ Real.exp (u * (k : ℝ)) := by
        have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
        simpa only [hfac] using
          Real.pow_div_factorial_le_exp (u * (k : ℝ)) (by positivity) 3
  have hcount : ((k + (B + 1) : ℕ) : ℝ) ≤ A * (k : ℝ) := by
    change ((k + (4 * C * k + 1) : ℕ) : ℝ) ≤ (4 * (C : ℝ) + 2) * (k : ℝ)
    push_cast
    nlinarith only [hkR]
  have harg : ((k + (B + 1) : ℕ) : ℝ) * (u * (k : ℝ)) ≤
      (t / 2) * (d : ℝ) := by
    calc
      _ ≤ (A * (k : ℝ)) * (u * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (A * u) * (k : ℝ) ^ 2 := by ring
      _ = (t / 2) * (k : ℝ) ^ 2 := by rw [hAu]
      _ ≤ (t / 2) * (d : ℝ) := mul_le_mul_of_nonneg_left hkSq (by positivity)
  apply (not_lt_of_ge hN)
  calc
    (N : ℝ) ≤ ((C : ℝ) * (d : ℝ) + 1) ^ (k + (B + 1)) := hcardR
    _ ≤ Real.exp (u * (k : ℝ)) ^ (k + (B + 1)) :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp (((k + (B + 1) : ℕ) : ℝ) * (u * (k : ℝ))) := by
      first
      | exact (Real.exp_natCast_mul _ _).symm
      | exact (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((t / 2) * (d : ℝ)) := Real.exp_le_exp.mpr harg
    _ < Real.exp (t * (d : ℝ)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith only [ht]) hdpos)
