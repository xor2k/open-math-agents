import OMAStatements.S_mo_244828

open OMA.S_mo_244828
open Filter Finset
open scoped Topology Matrix BigOperators

lemma mo_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Bit) :
    (∑ b : ι → Bit, signBit (∑ j, v j * b j)) /
      (Fintype.card (ι → Bit) : ℝ) = if v = 0 then 1 else 0 := by
  classical
  split_ifs with hv
  · simp [hv, signBit, Fintype.card_ne_zero]
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    let w : ι → Bit := Pi.single j 1
    have hw : (∑ i, v i * w i) = 1 := by
      have h : v j = 1 := by
        have h' : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
        exact (h' _).resolve_left hj
      rw [Finset.sum_eq_single j]
      · simp [w, h]
      · intro i hi hij
        simp [w, Pi.single_eq_of_ne hij]
      · simp
    have hs (a : Bit) : signBit (a + 1) = -signBit a := by
      have h : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
      rcases h a with ha | ha
      · simp [ha, signBit, show (1 : Bit) ≠ 0 by decide]
      · simp only [ha, show (1 : Bit) + 1 = 0 by decide, signBit, if_true,
          if_neg (show (1 : Bit) ≠ 0 by decide), neg_neg]
    let S := ∑ b : ι → Bit, signBit (∑ i, v i * b i)
    have hS : S = -S := by
      calc
        S = ∑ b : ι → Bit, signBit (∑ i, v i * (b + w) i) := by
          exact (Equiv.sum_comp (Equiv.addRight w) _).symm
        _ = -S := by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hw, hs, Finset.sum_neg_distrib, S]
    exact (div_eq_zero_iff.mpr (Or.inl (by linarith : S = 0)))

lemma mo_dual (p : ℝ) (t : ℕ) : extinctBy p t = dualMean p t := by
  classical
  unfold extinctBy dualMean
  apply Finset.sum_congr rfl
  intro h hh
  congr 1
  exact (mo_fourier (transfer h 0)).symm

lemma mo_transition (p : ℝ) (l r : Bit) :
    (∑ a : Fin 3, weight p a * (if backwardBit a l r = 1 then 1 else 0)) =
      if l = 0 ∧ r = 0 then 0 else if l = r then 1-p else (1+p)/2 := by
  have h : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  have hz : (1 : Bit) + 1 = 0 := by decide
  have hn : (0 : Bit) ≠ 1 := by decide
  rcases h l with hl | hl <;> rcases h r with hr | hr <;>
    subst l <;> subst r <;>
    norm_num [Fin.sum_univ_succ, weight, backwardBit, hz, hn, Ne.symm hn,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 1 by decide] <;> ring

def mo_step (k : Fin 3) : Point := Pi.single k 1

noncomputable def mo_q (p : ℝ) (n : ℕ) (x : Point) : ℝ :=
  if x = 0 then 1 else 1 - avoid p n x

noncomputable def mo_pair (p a b : ℝ) : ℝ := (1+p)/2*(a+b) - p*a*b

noncomputable def mo_op (p : ℝ) (u : Point → ℝ) (x : Point) : ℝ :=
  (∑ k : Fin 3, mo_pair p (u (x + mo_step k)) (u (x - mo_step k))) / 3

lemma mo_pair_mono {p a b c d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : a ≤ c) (hb : b ≤ d) (hc : c ≤ 1) (hd : b ≤ 1) :
    mo_pair p a b ≤ mo_pair p c d := by
  have H := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (1+p)/2-p*b by nlinarith)
  have J := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (1+p)/2-p*c by nlinarith)
  unfold mo_pair
  nlinarith

lemma mo_succ (p : ℝ) (n : ℕ) (x : Point) :
    1 - avoid p (n+1) x = mo_op p (mo_q p n) x := by
  classical
  rw [avoid]
  unfold mo_op
  have H (y : Point) : (if y = 0 then 0 else avoid p n y) = 1 - mo_q p n y := by
    by_cases h : y = 0 <;> simp [mo_q, h]
  simp only [H, mo_step]
  have E : (∑ _ : Fin 3, (1 : ℝ)) = 3 := by norm_num
  rw [show (1:ℝ) = (∑ _ : Fin 3, (1 : ℝ)) / 3 by rw [E]; norm_num, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  unfold mo_pair
  ring

lemma mo_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (x : Point) :
    0 ≤ mo_q p n x ∧ mo_q p n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 0 <;> simp [mo_q, avoid, h]
  | succ n ih =>
    by_cases h : x = 0
    · simp [mo_q, h]
    simp only [mo_q, if_neg h]
    rw [mo_succ]
    unfold mo_op
    have H (k : Fin 3) := mo_pair_mono hp hp' (ih (x + mo_step k)).1
      (ih (x - mo_step k)).1 (ih (x + mo_step k)).2 (by norm_num : (0:ℝ) ≤ 1)
    have J (k : Fin 3) := mo_pair_mono hp hp' (ih (x + mo_step k)).2
      (ih (x - mo_step k)).2 (le_refl (1:ℝ)) (ih (x - mo_step k)).2
    have Z : mo_pair p 0 0 = 0 := by unfold mo_pair; ring
    have O : mo_pair p 1 1 = 1 := by unfold mo_pair; ring
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun k _ => Z ▸ H k) (by norm_num)
    · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).2
      rw [one_mul, show (3:ℝ) = ∑ _ : Fin 3, (1:ℝ) by norm_num]
      exact (Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => O ▸ J k)

lemma mo_increasing {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (x : Point) :
    mo_q p n x ≤ mo_q p (n+1) x := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 0
    · simp [mo_q, h]
    · simpa [mo_q, h, avoid] using (mo_bounds hp hp' 1 x).1
  | succ n ih =>
    by_cases h : x = 0
    · simp [mo_q, h]
    simp only [mo_q, if_neg h]
    rw [mo_succ, mo_succ]
    unfold mo_op
    gcongr with k
    exact mo_pair_mono hp hp' (ih _) (ih _) (mo_bounds hp hp' (n+1) _).2 (mo_bounds hp hp' n _).2

noncomputable def mo_u (p : ℝ) (x : Point) : ℝ := ⨆ n, mo_q p n x

lemma mo_limit {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Point) :
    Tendsto (fun n => mo_q p n x) atTop (𝓝 (mo_u p x)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => mo_increasing hp hp' n x)
  exact ⟨1, by rintro _ ⟨n, rfl⟩; exact (mo_bounds hp hp' n x).2⟩

lemma mo_ubounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Point) :
    0 ≤ mo_u p x ∧ mo_u p x ≤ 1 :=
  ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (mo_limit hp hp' x)
      (fun n => (mo_bounds hp hp' n x).1),
   le_of_tendsto' (mo_limit hp hp' x) fun n => (mo_bounds hp hp' n x).2⟩

lemma mo_op_limit {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Point) :
    Tendsto (fun n => mo_op p (mo_q p n) x) atTop (𝓝 (mo_op p (mo_u p) x)) := by
  unfold mo_op mo_pair
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro k hk
  exact (tendsto_const_nhds.mul ((mo_limit hp hp' _).add (mo_limit hp hp' _))).sub
    ((tendsto_const_nhds.mul (mo_limit hp hp' _)).mul (mo_limit hp hp' _))

lemma mo_ulaw {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Point) :
    mo_op p (mo_u p) x ≤ mo_u p x := by
  have H := (mo_limit hp hp' x).comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto_of_tendsto' (mo_op_limit hp hp' x) H
  intro n
  by_cases h : x = 0
  · rw [← mo_succ]
    simp only [Function.comp_apply, mo_q, if_pos h]
    rw [mo_succ]
    unfold mo_op
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).2
    have E : mo_pair p 1 1 = 1 := by unfold mo_pair; ring
    rw [one_mul, show (3:ℝ) = ∑ _ : Fin 3, (1:ℝ) by norm_num]
    exact (Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) =>
      E ▸ mo_pair_mono hp hp' (mo_bounds hp hp' n (x + mo_step k)).2
        (mo_bounds hp hp' n (x - mo_step k)).2 (le_refl (1:ℝ))
        (mo_bounds hp hp' n (x - mo_step k)).2)
  · simp [Function.comp_apply, mo_q, h, mo_succ]

lemma mo_pair_avg {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) : (a+b)/2 ≤ mo_pair p a b := by
  have H := mul_nonneg hb (sub_nonneg.mpr ha')
  have J := mul_nonneg ha (sub_nonneg.mpr hb')
  have K := mul_nonneg hp (show 0 ≤ (a+b)/2-a*b by linarith)
  unfold mo_pair
  nlinarith

lemma mo_neighbor {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Point) (k : Fin 3) :
    mo_u p (x + mo_step k) ≤ 6 * mo_u p x ∧
    mo_u p (x - mo_step k) ≤ 6 * mo_u p x := by
  let a := fun j : Fin 3 => mo_u p (x + mo_step j)
  let b := fun j : Fin 3 => mo_u p (x - mo_step j)
  have H (j : Fin 3) : (a j + b j)/2 ≤ mo_pair p (a j) (b j) :=
    mo_pair_avg hp (mo_ubounds hp hp' _).1 (mo_ubounds hp hp' _).1
      (mo_ubounds hp hp' _).2 (mo_ubounds hp hp' _).2
  have J : mo_pair p (a k) (b k) ≤ ∑ j : Fin 3, mo_pair p (a j) (b j) :=
    Finset.single_le_sum (fun j _ => (div_nonneg
      (add_nonneg (mo_ubounds hp hp' (x + mo_step j)).1 (mo_ubounds hp hp' (x - mo_step j)).1)
      (by norm_num)).trans (H j)) (Finset.mem_univ _)
  have K := mo_ulaw hp hp' x
  change (∑ j : Fin 3, mo_pair p (a j) (b j)) / 3 ≤ mo_u p x at K
  have A : 0 ≤ a k := (mo_ubounds hp hp' _).1
  have B : 0 ≤ b k := (mo_ubounds hp hp' _).1
  change a k ≤ _ ∧ b k ≤ _
  constructor <;> linarith [H k]

def mo_dist (z : Point) : ℕ := ∑ k, (z k).natAbs

lemma mo_dist_sum (x y : Point) : mo_dist (x+y) ≤ mo_dist x + mo_dist y := by
  unfold mo_dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => Int.natAbs_add_le _ _

lemma mo_dist_neg (x : Point) : mo_dist (-x) = mo_dist x := by
  simp [mo_dist, Pi.neg_apply]

lemma mo_dist_step (k : Fin 3) : mo_dist (mo_step k) = 1 := by
  classical
  unfold mo_dist
  rw [Finset.sum_eq_single k]
  · simp [mo_step]
  · intro j hj hjk
    simp [mo_step, Pi.single_eq_of_ne hjk]
  · simp

lemma mo_growth {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (c z : Point) :
    mo_u p (c+z) ≤ (6:ℝ)^mo_dist z * mo_u p c := by
  generalize he : mo_dist z = n
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases hz : z = 0
    · subst z
      simp [mo_dist] at he
      simp [← he]
    obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    have D (s : Point) (hs : ∀ j, j ≠ k → s j = z j)
        (hs' : (s k).natAbs + 1 = (z k).natAbs) : mo_dist s + 1 = mo_dist z := by
      unfold mo_dist
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      have E : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase k, (s j).natAbs) =
          ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase k, (z j).natAbs :=
        Finset.sum_congr rfl fun j hj => by rw [hs j (Finset.ne_of_mem_erase hj)]
      rw [E]
      omega
    by_cases h : 0 < z k
    · let s := z - mo_step k
      have H : mo_dist s + 1 = n := by
        rw [← he]
        apply D s
        · intro j hj
          simp [s, mo_step, Pi.single_eq_of_ne hj]
        · change (z k - mo_step k k).natAbs + 1 = _
          simp only [mo_step, Pi.single_eq_same]
          omega
      have A := ih (mo_dist s) (by omega) s rfl
      have B := (mo_neighbor hp hp' (c+s) k).1
      rw [show c+s+mo_step k = c+z by simp [s, add_assoc]] at B
      rw [← H, pow_succ]
      nlinarith
    · let s := z + mo_step k
      have H : mo_dist s + 1 = n := by
        rw [← he]
        apply D s
        · intro j hj
          simp [s, mo_step, Pi.single_eq_of_ne hj]
        · change (z k + mo_step k k).natAbs + 1 = _
          simp only [mo_step, Pi.single_eq_same]
          omega
      have A := ih (mo_dist s) (by omega) s rfl
      have B := (mo_neighbor hp hp' (c+s) k).2
      rw [show c+s-mo_step k = c+z by simp [s, ← add_assoc]] at B
      rw [← H, pow_succ]
      nlinarith

lemma mo_upos {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (c : Point) : 0 < mo_u p c := by
  have O : mo_u p 0 = 1 := by simp [mo_u, mo_q]
  have H := mo_growth hp hp' c (-c)
  rw [add_neg_cancel, O] at H
  by_contra! h
  have J := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (6:ℝ)^mo_dist (-c) by positivity) h
  linarith

noncomputable def mo_tent (R : ℕ) (i : ℤ) : ℝ := max 0 ((R:ℝ) - i.natAbs)

noncomputable def mo_test (R : ℕ) (z : Point) : ℝ := ∏ k, mo_tent R (z k)

lemma mo_tent_avg (R : ℕ) (hR : 0 < R) (i : ℤ) :
    2 * (1 - 1/(R:ℝ)) * mo_tent R i ≤ mo_tent R (i+1) + mo_tent R (i-1) := by
  unfold mo_tent
  have P : 0 < (R:ℝ) := by exact_mod_cast hR
  by_cases H : (i.natAbs : ℝ) ≤ R
  · rw [max_eq_right (sub_nonneg.mpr H)]
    by_cases h : i = 0
    · subst i
      simp only [Int.zero_add, Int.zero_sub, Int.natAbs_zero, Int.natAbs_neg,
        Int.natAbs_one, Nat.cast_zero, Nat.cast_one, sub_zero]
      have E : (1 - 1/(R:ℝ)) * R = R - 1 := by field_simp
      linarith [le_max_right (0:ℝ) ((R:ℝ)-1)]
    · have E : ((i+1).natAbs : ℝ) + ((i-1).natAbs : ℝ) = 2 * i.natAbs := by
        exact_mod_cast (show (i+1).natAbs + (i-1).natAbs = 2 * i.natAbs by omega)
      have J := mul_nonneg (show 0 ≤ 1/(R:ℝ) by positivity) (sub_nonneg.mpr H)
      linarith [le_max_right (0:ℝ) ((R:ℝ)-((i+1).natAbs:ℝ)),
        le_max_right (0:ℝ) ((R:ℝ)-((i-1).natAbs:ℝ))]
  · rw [max_eq_left (by linarith), mul_zero]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)

lemma mo_test_avg (R : ℕ) (hR : 0 < R) (z : Point) (k : Fin 3) :
    2 * (1 - 1/(R:ℝ)) * mo_test R z ≤
      mo_test R (z + mo_step k) + mo_test R (z - mo_step k) := by
  classical
  let A := ∏ j ∈ (Finset.univ : Finset (Fin 3)).erase k, mo_tent R (z j)
  have hA : 0 ≤ A := Finset.prod_nonneg fun j _ => le_max_left _ _
  have E (w : Point) (H : ∀ j, j ≠ k → w j = z j) :
      mo_test R w = A * mo_tent R (w k) := by
    unfold mo_test
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [H j (Finset.ne_of_mem_erase hj)]
  rw [E z (fun _ _ => rfl), E (z + mo_step k) (fun j hj => by
    simp [mo_step, Pi.single_eq_of_ne hj]), E (z - mo_step k) (fun j hj => by
    simp [mo_step, Pi.single_eq_of_ne hj])]
  simp only [Pi.add_apply, Pi.sub_apply, mo_step, Pi.single_eq_same]
  have H := mul_le_mul_of_nonneg_left (mo_tent_avg R hR (z k)) hA
  nlinarith only [H]

lemma mo_test_pos_dist {R : ℕ} {z : Point} (H : 0 < mo_test R z) :
    mo_dist z ≤ 3 * R := by
  classical
  have J (k : Fin 3) : (z k).natAbs ≤ R := by
    by_contra! h
    have E : mo_tent R (z k) = 0 := by
      unfold mo_tent
      have hh : (R:ℝ) < (z k).natAbs := by exact_mod_cast h
      rw [max_eq_left (by linarith)]
    have K : mo_test R z = 0 := by
      unfold mo_test
      exact Finset.prod_eq_zero (Finset.mem_univ k) E
    linarith
  unfold mo_dist
  calc
    _ ≤ ∑ _ : Fin 3, R := Finset.sum_le_sum fun k _ => J k
    _ = _ := by simp

lemma mo_test_bound (R : ℕ) (z : Point) : mo_test R z ≤ (R:ℝ)^3 := by
  unfold mo_test
  calc
    _ ≤ ∏ _ : Fin 3, (R:ℝ) := by
      apply Finset.prod_le_prod
      · exact fun _ _ => le_max_left _ _
      · intro k hk
        unfold mo_tent
        exact max_le (by positivity) (sub_le_self _ (by positivity))
    _ = _ := by simp

lemma mo_pair_small {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1/2) (hb' : b ≤ 1/2) :
    (1+p/2)/2*(a+b) ≤ mo_pair p a b := by
  have H := mul_nonneg hb (sub_nonneg.mpr ha')
  have J := mul_nonneg ha (sub_nonneg.mpr hb')
  have K := mul_nonneg hp (show 0 ≤ (a+b)/4-a*b by linarith)
  unfold mo_pair
  nlinarith

lemma mo_uniform {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ mo_u p x := by
  obtain ⟨R, hR⟩ := exists_nat_gt (4/p)
  have P : 0 < (R:ℝ) := lt_trans (by positivity) hR
  have PR : 0 < R := by exact_mod_cast P
  let L := (1+p/2)*(1-1/(R:ℝ))
  have HL : 1 < L := by
    have H := (div_lt_iff₀ hp).mp hR
    dsimp [L]
    rw [show (1+p/2)*(1-1/(R:ℝ)) = ((1+p/2)*(R-1))/R by field_simp]
    apply (lt_div_iff₀ P).2
    nlinarith
  let D := 3 * R + 1
  let B : ℝ := 6^D
  have HB : 0 < B := by dsimp [B]; positivity
  refine ⟨1/(2*B), by positivity, ?_⟩
  intro c
  by_contra! hc
  have Hnear (z : Point) (hz : mo_dist z ≤ D) : mo_u p (c+z) ≤ 1/2 := by
    have Hpow : (6:ℝ)^mo_dist z ≤ B := pow_le_pow_right₀ (by norm_num) hz
    have H := (mo_growth hp.le hp' c z).trans (mul_le_mul_of_nonneg_right Hpow
      (mo_ubounds hp.le hp' c).1)
    have J := (lt_div_iff₀ (show 0 < 2*B by positivity)).mp hc
    nlinarith
  let a := mo_u p c / (B * (R:ℝ)^3)
  have ha : 0 < a := div_pos (mo_upos hp.le hp' _) (by positivity)
  have Hiter (m : ℕ) (z : Point) : a * L^m * mo_test R z ≤ mo_u p (c+z) := by
    induction m generalizing z with
    | zero =>
      by_cases hz : 0 < mo_test R z
      · have hd : mo_dist z ≤ D := by have := mo_test_pos_dist hz; dsimp [D]; omega
        have K := mo_growth hp.le hp' (c+z) (-z)
        rw [mo_dist_neg, add_assoc, add_neg_cancel, add_zero] at K
        have Hpow : (6:ℝ)^mo_dist z ≤ B := pow_le_pow_right₀ (by norm_num) hd
        have J := K.trans (mul_le_mul_of_nonneg_right Hpow (mo_ubounds hp.le hp' _).1)
        have E : a * (B * (R:ℝ)^3) = mo_u p c := div_mul_cancel₀ _ (by positivity)
        have S := mul_le_mul_of_nonneg_left (mo_test_bound R z) ha.le
        have T : a * mo_test R z ≤ mo_u p (c+z) := by
          apply (le_of_mul_le_mul_left ?_ HB)
          calc
            B * (a * mo_test R z) ≤ B * (a * (R:ℝ)^3) := mul_le_mul_of_nonneg_left S HB.le
            _ = mo_u p c := by rw [← E]; ring
            _ ≤ _ := J
        simpa using T
      · have h := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hz)
        simpa using h.trans (mo_ubounds hp.le hp' (c+z)).1
    | succ m ih =>
      have A : 0 ≤ a * L^m := mul_nonneg ha.le (pow_nonneg (by linarith) _)
      by_cases hz : 0 < mo_test R z
      · have hd := mo_test_pos_dist hz
        have near (k : Fin 3) : mo_u p (c+z+mo_step k) ≤ 1/2 ∧
            mo_u p (c+z-mo_step k) ≤ 1/2 := by
          constructor
          · rw [add_assoc]
            apply Hnear
            have H := mo_dist_sum z (mo_step k)
            rw [mo_dist_step] at H
            dsimp [D]; omega
          · rw [sub_eq_add_neg, add_assoc]
            apply Hnear
            have H := mo_dist_sum z (-mo_step k)
            rw [mo_dist_neg, mo_dist_step] at H
            dsimp [D]; omega
        have K (k : Fin 3) : a * L^(m+1) * mo_test R z ≤
            mo_pair p (mo_u p (c+z+mo_step k)) (mo_u p (c+z-mo_step k)) := by
          have H := mul_le_mul_of_nonneg_left (mo_test_avg R PR z k) A
          have J := ih (z+mo_step k)
          have T := ih (z-mo_step k)
          rw [← add_assoc] at J
          rw [← add_sub_assoc] at T
          have S := mo_pair_small hp.le (mo_ubounds hp.le hp' _).1
            (mo_ubounds hp.le hp' _).1 (near k).1 (near k).2
          have G := mul_le_mul_of_nonneg_left
            (show 2*(a*L^m)*((1-1/(R:ℝ))*mo_test R z) ≤
                mo_u p (c+z+mo_step k) + mo_u p (c+z-mo_step k) by linarith)
            (show 0 ≤ (1+p/2)/2 by positivity)
          rw [pow_succ]
          dsimp [L]
          nlinarith only [G, S]
        apply le_trans _ (mo_ulaw hp.le hp' (c+z))
        unfold mo_op
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).2
        have H := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => K k)
        simpa [mul_comm] using H
      · exact (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg ha.le (pow_nonneg (by linarith) _)) (le_of_not_gt hz)).trans
            (mo_ubounds hp.le hp' _).1
  have E : mo_test R 0 = (R:ℝ)^3 := by simp [mo_test, mo_tent, max_eq_right (show 0 ≤ (R:ℝ) by positivity)]
  have Hpos : 0 < a * (R:ℝ)^3 := by positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1/(a*(R:ℝ)^3)) HL
  have J := Hiter m 0
  rw [E, add_zero] at J
  have K := (div_lt_iff₀ Hpos).mp hm
  nlinarith only [J, K, (mo_ubounds hp.le hp' c).2]

lemma mo_u_one {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (x : Point) :
    mo_u p x = 1 := by
  obtain ⟨ε, hε, Hε⟩ := mo_uniform hp hp'
  let A := Set.range (mo_u p)
  let m := sInf A
  have hn : A.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hb : BddBelow A := ⟨ε, by rintro _ ⟨y, rfl⟩; exact Hε y⟩
  have hm (y : Point) : m ≤ mo_u p y := csInf_le hb ⟨y, rfl⟩
  have hmpos : 0 < m := hε.trans_le (le_csInf hn (by rintro _ ⟨y, rfl⟩; exact Hε y))
  have hmone : m ≤ 1 := (hm 0).trans (mo_ubounds hp.le hp' 0).2
  have H : mo_pair p m m ≤ m := by
    apply le_csInf hn
    rintro _ ⟨y, rfl⟩
    refine le_trans ?_ (mo_ulaw hp.le hp' y)
    unfold mo_op
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).2
    have J (k : Fin 3) : mo_pair p m m ≤
        mo_pair p (mo_u p (y + mo_step k)) (mo_u p (y - mo_step k)) :=
      mo_pair_mono hp.le hp' (hm _) (hm _) (mo_ubounds hp.le hp' _).2 hmone
    have K := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => J k)
    simpa [mul_comm] using K
  have E : m = 1 := by
    by_contra h
    have J : 0 < p*m*(1-m) := mul_pos (mul_pos hp hmpos) (sub_pos.mpr (lt_of_le_of_ne hmone h))
    unfold mo_pair at H
    nlinarith
  exact le_antisymm (mo_ubounds hp.le hp' x).2 (E ▸ hm x)

lemma mo_recurrence {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    Tendsto (fun n => avoid p n 0) atTop (𝓝 0) := by
  have H : Tendsto (fun n => 1 - mo_op p (mo_q p n) 0) atTop (𝓝 (1 - mo_op p (mo_u p) 0)) :=
    tendsto_const_nhds.sub (mo_op_limit hp.le hp' 0)
  have E : mo_op p (mo_u p) 0 = 1 := by
    have J : mo_pair p 1 1 = 1 := by unfold mo_pair; ring
    simp [mo_op, mo_u_one hp hp', J]
  have K : Tendsto (fun n => avoid p (n+1) 0) atTop (𝓝 0) := by
    simpa only [← mo_succ, sub_sub_cancel, E, sub_self] using
      (H : Tendsto (fun n => 1 - mo_op p (mo_q p n) 0) atTop (𝓝 (1 - mo_op p (mo_u p) 0)))
  rw [Metric.tendsto_atTop] at K ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := K ε hε
  refine ⟨N+1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  exact hN k (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_244828.main := by
  intro p hp hp'
  exact ⟨mo_dual p, mo_transition p, mo_recurrence hp hp'.le⟩
