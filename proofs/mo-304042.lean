import OMAStatements.S_mo_304042

namespace OMA.P_mo_304042

open Finset
open OMA.S_mo_304042

private noncomputable def continuant (s : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - s
  | n + 2 => (1 - s) * continuant s d (n + 1) + (1 + d n) * s * continuant s d n

private noncomputable def base (s : ℝ) (n : ℕ) : ℝ := continuant s (fun _ => 0) n

private lemma base_step (s : ℝ) (n : ℕ) :
    base s (n + 2) = (1 - s) * base s (n + 1) + s * base s n := by
  simp [base, continuant]

private lemma continuant_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {d : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) (n : ℕ) : 0 ≤ continuant s d n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [continuant]
  | one => simpa [continuant] using sub_nonneg.mpr hs'
  | more n ih ih' =>
    rw [continuant]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs') ih')
      (mul_nonneg (mul_nonneg (by linarith [hd n]) hs) ih)

private lemma base_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    0 ≤ base s n ∧ base s n ≤ 1 := by
  refine ⟨continuant_nonneg hs hs' (fun _ => le_rfl) n, ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => simp [base, continuant]
  | one => simpa [base, continuant] using hs
  | more n ih ih' =>
    rw [base_step]
    calc
      _ ≤ (1 - s) * 1 + s * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hs'))
          (mul_le_mul_of_nonneg_left ih hs)
      _ = 1 := by ring

private lemma base_identity (s : ℝ) (n : ℕ) :
    (1 + s) * base s n = 1 - (-s) ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [base, continuant]
  | one => simp [base, continuant]; ring
  | more n ih ih' =>
    rw [base_step, mul_add, mul_left_comm (1 + s) (1 - s), mul_left_comm (1 + s) s, ih, ih']
    simp only [pow_succ (-s) (n + 2), pow_succ (-s) (n + 1)]
    ring

private lemma base_odd_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {j n : ℕ} (hj : Odd j) (hn : Odd n) (hjn : j ≤ n) : base s j ≤ base s n := by
  have hj' : Even (j + 1) := by
    rcases hj with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hn' : Even (n + 1) := by
    rcases hn with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  apply (mul_le_mul_iff_right₀ (show 0 < 1 + s by linarith)).mp
  rw [base_identity, base_identity, hj'.neg_pow, hn'.neg_pow, sub_le_sub_iff_left]
  exact pow_le_pow_of_le_one hs hs' (by omega)

private lemma base_even_lower {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : Even n) :
    1 ≤ (1 + s) * base s n := by
  have hn' : Odd (n + 1) := by
    rcases hn with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  rw [base_identity, hn'.neg_pow]
  have := pow_nonneg hs (n + 1)
  linarith

-- Expanding in the perturbations at their last occurrence gives a sum of products
-- of an initial continuant and an unperturbed final continuant.
private lemma continuant_expansion (s : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    continuant s d (n + 1) = base s (n + 1) +
      ∑ j ∈ range n, d j * s * continuant s d j * base s (n - 1 - j) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [base, continuant]
  | one =>
    rw [continuant, base_step]
    simp [base, continuant]
    ring
  | more n ih ih' =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, continuant, base_step, ih', ih]
    rw [sum_range_succ (n := n + 1), sum_range_succ (n := n),
      sum_range_succ (n := n)]
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    have hsum :
        (∑ j ∈ range n, d j * s * continuant s d j * base s (n + 1 - j)) =
          (1 - s) * (∑ j ∈ range n, d j * s * continuant s d j * base s (n - j)) +
          s * (∑ j ∈ range n, d j * s * continuant s d j * base s (n - 1 - j)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [show n + 1 - j = (n - 1 - j) + 2 by omega, base_step,
        show n - 1 - j + 1 = n - j by omega]
      ring
    rw [show n + 1 + 1 - 1 = n + 1 by omega, hsum, ih]
    simp [base, continuant]
    ring

private noncomputable def perturbation (δ : ℝ) (j : ℕ) : ℝ :=
  δ / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3))

private lemma perturbation_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    0 ≤ perturbation δ j := by
  unfold perturbation
  positivity

private lemma sum_perturbation (δ : ℝ) (m n : ℕ) :
    (∑ j ∈ range n, perturbation δ (m + j)) =
      δ / 2 * (1 / (2 * (m : ℝ) + 1) - 1 / (2 * ((m + n : ℕ) : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, perturbation]
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    field_simp [show (2 * (m : ℝ) + 1) ≠ 0 by positivity,
      show (2 * ((m : ℝ) + n) + 1) ≠ 0 by positivity,
      show (2 * ((m : ℝ) + n) + 3) ≠ 0 by positivity,
      show (2 * ((m : ℝ) + (n + 1)) + 1) ≠ 0 by positivity]
    ring

private lemma sum_perturbation_le {δ : ℝ} (hδ : 0 ≤ δ) (m n : ℕ) :
    (∑ j ∈ range n, perturbation δ (m + j)) ≤ δ / 2 / (2 * (m : ℝ) + 1) := by
  rw [sum_perturbation, mul_sub, mul_one_div]
  exact sub_le_self _ (by positivity)

private lemma continuant_bounds {s D : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hD : 0 ≤ D) (hDs : D * s < 1) {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hds : ∀ n, (∑ j ∈ range n, d j) ≤ D) (n : ℕ) :
    let M := 1 / (1 - D * s)
    continuant s d n ≤ base s n + D * s * M ∧
      (Odd n → continuant s d n ≤ M * base s n) := by
  dsimp only
  let M := 1 / (1 - D * s)
  change continuant s d n ≤ base s n + D * s * M ∧
    (Odd n → continuant s d n ≤ M * base s n)
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hM : 1 + D * s * M = M := by
    have h := (div_mul_cancel₀ (1 : ℝ) (show 1 - D * s ≠ 0 by linarith))
    change M * (1 - D * s) = 1 at h
    linarith only [show M * (1 - D * s) = M - D * s * M by ring, h]
  have hprefix : ∀ {j : ℕ}, continuant s d j ≤ base s j + D * s * M →
      continuant s d j ≤ M := by
    intro j hj
    calc
      _ ≤ base s j + D * s * M := hj
      _ ≤ 1 + D * s * M := add_le_add_left (base_bounds hs hs' j).2 _
      _ = M := hM
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa [continuant, base] using (show 0 ≤ D * s * M by positivity)
    | succ n =>
      rw [continuant_expansion]
      have hsum (c : ℝ) (hc : 0 ≤ c)
          (hc' : ∀ j ∈ range n, continuant s d j * base s (n - 1 - j) ≤ M * c) :
          (∑ j ∈ range n, d j * s * continuant s d j * base s (n - 1 - j)) ≤
            D * s * M * c := by
        calc
          _ ≤ ∑ j ∈ range n, d j * (s * (M * c)) := by
            apply sum_le_sum
            intro j hj
            rw [mul_assoc (d j * s), ← mul_assoc (d j)]
            exact mul_le_mul_of_nonneg_left (hc' j hj) (mul_nonneg (hd j) hs)
          _ = (∑ j ∈ range n, d j) * (s * (M * c)) := by rw [sum_mul]
          _ ≤ D * (s * (M * c)) := mul_le_mul_of_nonneg_right (hds n) (by positivity)
          _ = _ := by ring
      constructor
      · have h := hsum 1 zero_le_one (fun j hj => by
          have hj' := mem_range.mp hj
          simpa using mul_le_mul (hprefix (ih j (by omega)).1)
            (base_bounds hs hs' (n - 1 - j)).2 (base_bounds hs hs' (n - 1 - j)).1 hMpos.le)
        simpa using add_le_add_right h (base s (n + 1))
      · intro hn
        have h := hsum (base s (n + 1)) (base_bounds hs hs' _).1 (fun j hj => by
          have hj' := mem_range.mp hj
          rcases Nat.even_or_odd j with he | ho
          · have ht : Odd (n - 1 - j) := by
              rw [Nat.odd_iff] at hn ⊢
              rw [Nat.even_iff] at he
              omega
            exact mul_le_mul (hprefix (ih j (by omega)).1)
              (base_odd_le hs hs' ht hn (by omega)) (base_bounds hs hs' _).1 hMpos.le
          · calc
              _ ≤ (M * base s j) * 1 :=
                mul_le_mul ((ih j (by omega)).2 ho) (base_bounds hs hs' _).2
                  (base_bounds hs hs' _).1 (mul_nonneg hMpos.le (base_bounds hs hs' j).1)
              _ ≤ M * base s (n + 1) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_left (base_odd_le hs hs' ho hn (by omega)) hMpos.le)
        calc
          _ ≤ base s (n + 1) + D * s * M * base s (n + 1) := add_le_add_right h _
          _ = (1 + D * s * M) * base s (n + 1) := by ring
          _ = M * base s (n + 1) := by rw [hM]

private lemma base_balance (s : ℝ) (n : ℕ) : base s (n + 1) + s * base s n = 1 := by
  induction n with
  | zero => simp [base, continuant]
  | succ n ih =>
    rw [base_step]
    linear_combination ih

-- The quadratic in the unperturbed even continuant is bounded at both ends
-- of its interval, [1 / (1 + s), 1].
private lemma quadratic_bound {s δ c : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hδ' : δ ≤ 1) (hc : 1 ≤ (1 + s) * c) (hc' : c ≤ 1) :
    (1 - s * c) ^ 2 + (1 - δ) * s * c ^ 2 ≤ (1 - δ * s / 2) ^ 2 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  let L := 1 / (1 + s)
  let g (x : ℝ) := (1 - s * x) ^ 2 + (1 - δ) * s * x ^ 2
  let T := (1 - δ * s / 2) ^ 2
  have hpos : 0 < 1 + s := by linarith
  have hLc : L ≤ c := (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hc)
  have hL1 : L < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  have hLs : L * (1 + s) = 1 := div_mul_cancel₀ _ hpos.ne'
  have hδs : δ * s ≤ 1 := by simpa using mul_le_mul hδ' hs' hs zero_le_one
  have hlow : g L ≤ T := by
    apply (mul_le_mul_iff_left₀ (pow_pos hpos 2)).mp
    have hleft : 1 - s * L = L := by linarith only [hLs, show L * (1 + s) = L + s * L by ring]
    have hright : L ^ 2 * (1 + s) ^ 2 = 1 := by rw [← mul_pow, hLs, one_pow]
    rw [show g L = (1 + (1 - δ) * s) * L ^ 2 by unfold g; rw [hleft]; ring,
      mul_assoc, hright, mul_one]
    dsimp [T]
    nlinarith only [sq_nonneg ((1 - δ * s / 2) * (1 + s) - 1),
      mul_nonneg hs (sub_nonneg.mpr hδs)]
  have hhigh : g 1 ≤ T := by
    dsimp [g, T]
    nlinarith only [sq_nonneg (δ * s / 2), mul_nonneg hs (sub_nonneg.mpr hs')]
  change g c ≤ T
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hL1)).mp
  have hcurv : 0 ≤ s ^ 2 + (1 - δ) * s :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hδ') hs)
  have hchord := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hL1.le)
      (mul_nonneg (sub_nonneg.mpr hLc) (sub_nonneg.mpr hc'))) hcurv
  have hleft := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hlow)
  have hright := mul_nonneg (sub_nonneg.mpr hLc) (sub_nonneg.mpr hhigh)
  dsimp only [g] at hleft hright ⊢
  linarith only [show g c * (1 - L) = g L * (1 - c) + g 1 * (c - L) -
    (1 - L) * ((c - L) * (1 - c)) * (s ^ 2 + (1 - δ) * s) by dsimp [g]; ring,
    hchord, hleft, hright, show T * (1 - L) = (1 - c) * T + (c - L) * T by ring]

private lemma odd_square_bound {s δ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (n : ℕ) (hn : Even n) :
    continuant s (perturbation δ) (n + 1) ^ 2 +
      (1 - δ) * s * continuant s (fun j => perturbation δ (j + 1)) n ^ 2 ≤ 1 := by
  let M := 1 / (1 - δ * s / 2)
  let c := base s n
  have hc0 : 0 ≤ c := (base_bounds hs hs' n).1
  have hc1 : c ≤ 1 := (base_bounds hs hs' n).2
  have hc := base_even_lower hs n hn
  have hcHalf : 1 / 2 ≤ c := by
    nlinarith only [hc, mul_nonneg (sub_nonneg.mpr hs') hc0]
  have hδs : δ * s ≤ 1 := by simpa using mul_le_mul hδ' hs' hs zero_le_one
  have hpos : 0 < 1 - δ * s / 2 := by linarith
  have hM : M * (1 - δ * s / 2) = 1 := div_mul_cancel₀ _ hpos.ne'
  have hodd : Odd (n + 1) := by
    rcases hn with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hsum0 (k : ℕ) : (∑ j ∈ range k, perturbation δ j) ≤ δ / 2 := by
    simpa using sum_perturbation_le hδ 0 k
  have hsum1 (k : ℕ) : (∑ j ∈ range k, perturbation δ (j + 1)) ≤ δ / 6 := by
    convert sum_perturbation_le hδ 1 k using 1
    · apply sum_congr rfl
      intro j _
      rw [Nat.add_comm]
    · norm_num
      ring
  have hA : continuant s (perturbation δ) (n + 1) ≤ M * base s (n + 1) := by
    have hDs : δ / 2 * s < 1 := by nlinarith only [hδs]
    simpa [M, div_mul_eq_mul_div] using
      (continuant_bounds hs hs' (by positivity) hDs (perturbation_nonneg hδ) hsum0 (n + 1)).2 hodd
  have hB : continuant s (fun j => perturbation δ (j + 1)) n ≤ M * c := by
    have hDs : δ / 6 * s < 1 := by nlinarith only [hδs]
    have hcomp : 1 / (1 - δ / 6 * s) ≤ M := by
      apply one_div_le_one_div_of_le hpos
      nlinarith only [mul_nonneg hδ hs]
    have hsmall : δ / 6 * s ≤ δ * s / 2 * c := by
      nlinarith only [mul_nonneg (mul_nonneg hδ hs) (show 0 ≤ c / 2 - 1 / 6 by linarith)]
    calc
      _ ≤ c + δ / 6 * s * (1 / (1 - δ / 6 * s)) :=
        (continuant_bounds hs hs' (by positivity) hDs (fun j => perturbation_nonneg hδ (j + 1))
          hsum1 n).1
      _ ≤ c + (δ * s / 2 * c) * M :=
        add_le_add_right (mul_le_mul hsmall hcomp (by positivity) (by positivity)) c
      _ = _ := by linear_combination -c * hM
  have hA0 := continuant_nonneg hs hs' (perturbation_nonneg hδ) (n + 1)
  have hB0 := continuant_nonneg hs hs' (fun j => perturbation_nonneg hδ (j + 1)) n
  have hcoef := mul_nonneg (sub_nonneg.mpr hδ') hs
  have hbalance : base s (n + 1) = 1 - s * c :=
    eq_sub_of_add_eq (base_balance s n)
  calc
    _ ≤ (M * base s (n + 1)) ^ 2 + (1 - δ) * s * (M * c) ^ 2 :=
      add_le_add (pow_le_pow_left₀ hA0 hA 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 2) hcoef)
    _ = M ^ 2 * ((1 - s * c) ^ 2 + (1 - δ) * s * c ^ 2) := by rw [hbalance]; ring
    _ ≤ M ^ 2 * (1 - δ * s / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (quadratic_bound hs hs' hδ' hc hc1) (sq_nonneg M)
    _ = 1 := by rw [← mul_pow, hM, one_pow]

private lemma poch_right (x : ℂ) (n : ℕ) :
    poch x (n + 1) = poch x n * (x + n) := by
  simp [poch, prod_range_succ]

private lemma poch_left (x : ℂ) (n : ℕ) :
    poch x (n + 1) = x * poch (x + 1) n := by
  rw [poch, prod_range_succ', poch]
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

private lemma poch_one (n : ℕ) : poch 1 n = (n.factorial : ℂ) := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [poch_right, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

private lemma poch_neg_mul (a : ℂ) (i j : ℕ) :
    poch (-((i + j : ℕ) : ℂ) - a) i * poch (1 + a) j =
      (-1 : ℂ) ^ i * poch (1 + a) (i + j) := by
  induction i with
  | zero => simp [poch]
  | succ i ih =>
    rw [poch_left, mul_assoc,
      show -((i + 1 + j : ℕ) : ℂ) - a + 1 = -((i + j : ℕ) : ℂ) - a by push_cast; ring,
      ih, show i + 1 + j = (i + j) + 1 by omega, poch_right, pow_succ]
    push_cast
    ring

private lemma nat_sub_nonzero {a : ℝ} (ha : a < 1) (n : ℕ) :
    (n : ℂ) + 1 - (a : ℂ) ≠ 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact_mod_cast (show (n : ℝ) + 1 - a ≠ 0 by linarith)

private lemma poch_nonzero {a : ℝ} (ha : a < 1) (n : ℕ) :
    poch (1 - (a : ℂ)) n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _
  convert nat_sub_nonzero ha j using 1; ring

private noncomputable def weight (a : ℝ) (n : ℕ) : ℂ :=
  (poch (1 - (a : ℂ)) n * (n.factorial : ℂ))⁻¹

private lemma weight_step {a : ℝ} (ha : a < 1) (n : ℕ) :
    ((n : ℂ) + 1) * ((n : ℂ) + 1 - (a : ℂ)) * weight a (n + 1) = weight a n := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have ha' := nat_sub_nonzero ha n
  have harg : 1 - (a : ℂ) + (n : ℂ) = (n : ℂ) + 1 - (a : ℂ) := by ring
  simp only [weight, poch_right, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, harg]
  rw [show poch (1 - (a : ℂ)) n * ((n : ℂ) + 1 - (a : ℂ)) * ((↑n + 1) * n.factorial) =
    ((n : ℂ) + 1) * ((n : ℂ) + 1 - (a : ℂ)) * (poch (1 - (a : ℂ)) n * n.factorial) by ring]
  rw [mul_inv_rev, ← mul_assoc, mul_comm (((n : ℂ) + 1) * ((n : ℂ) + 1 - (a : ℂ))),
    mul_assoc, mul_inv_cancel₀ (mul_ne_zero hn ha'), mul_one]

private noncomputable def diagonal (a : ℝ) (x y : ℂ) (n : ℕ) (g : ℂ → ℂ → ℂ) : ℂ :=
  ∑ ij ∈ antidiagonal n,
    g ij.1 ij.2 * (weight a ij.1 * weight (-a) ij.2 * x ^ ij.1 * y ^ ij.2)

-- Raising a diagonal index introduces the factor i(i - a) or j(j + a).
private lemma diagonal_x {a : ℝ} (ha : a < 1) (x y : ℂ) (n : ℕ) (g : ℂ → ℂ → ℂ) :
    x * diagonal a x y n g =
      diagonal a x y (n + 1) (fun i j => i * (i - a) * g (i - 1) j) := by
  unfold diagonal
  rw [Nat.sum_antidiagonal_succ, mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, add_sub_cancel_right, pow_succ]
  apply sum_congr rfl
  intro ij _
  calc
    _ = ((ij.1 : ℂ) + 1) * ((ij.1 : ℂ) + 1 - (a : ℂ)) * weight a (ij.1 + 1) *
        (g ij.1 ij.2 * weight (-a) ij.2 * x ^ ij.1 * x * y ^ ij.2) := by
          rw [weight_step ha]
          ring
    _ = _ := by ring

private lemma diagonal_y {a : ℝ} (ha : -a < 1) (x y : ℂ) (n : ℕ) (g : ℂ → ℂ → ℂ) :
    y * diagonal a x y n g =
      diagonal a x y (n + 1) (fun i j => j * (j + a) * g i (j - 1)) := by
  unfold diagonal
  rw [Nat.sum_antidiagonal_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, add_sub_cancel_right, pow_succ]
  apply sum_congr rfl
  intro ij _
  calc
    _ = ((ij.2 : ℂ) + 1) * ((ij.2 : ℂ) + 1 - ((-a : ℝ) : ℂ)) * weight (-a) (ij.2 + 1) *
        (g ij.1 ij.2 * weight a ij.1 * x ^ ij.1 * y ^ ij.2 * y) := by
          rw [weight_step ha]
          ring
    _ = _ := by push_cast; ring

private lemma diagonal_diff {a : ℝ} (ha : a < 1) (ha' : -a < 1)
    (x y : ℂ) (n : ℕ) (g : ℂ → ℂ → ℂ) :
    (x - y) * diagonal a x y n g =
      diagonal a x y (n + 1)
        (fun i j => i * (i - a) * g (i - 1) j - j * (j + a) * g i (j - 1)) := by
  rw [sub_mul, diagonal_x ha, diagonal_y ha']
  simp only [diagonal, sub_mul, sum_sub_distrib]

private lemma diagonal_recurrence {a : ℝ} (ha : a < 1) (ha' : -a < 1)
    (x y : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * ((n : ℂ) + 2) * (((n : ℂ) + 2) ^ 2 - (a : ℂ) ^ 2) *
        diagonal a x y (n + 2) (fun _ _ => 1) =
      ((n : ℂ) + 1) * (2 * (n : ℂ) + 3) *
        ((x + y) * diagonal a x y (n + 1) (fun _ _ => 1)) -
      (x - y) ^ 2 * diagonal a x y n (fun _ _ => 1) := by
  rw [add_mul x y, diagonal_x ha, diagonal_y ha', pow_two (x - y), mul_assoc (x - y),
    diagonal_diff ha ha', diagonal_diff ha ha']
  simp only [diagonal, mul_one, mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hij' : (i : ℂ) + j = (n : ℂ) + 2 := by exact_mod_cast (mem_antidiagonal.mp hij)
  rw [show (n : ℂ) = (i : ℂ) + j - 2 by linear_combination -hij']
  ring

private noncomputable def scale (a : ℝ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2) /
      (2 * (2 * (n : ℂ) + 1)) * scale a n

private lemma scale_step (a : ℝ) (n : ℕ) :
    scale a (n + 1) = ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2) /
      (2 * (2 * (n : ℂ) + 1)) * scale a n := rfl

private noncomputable def normalized (a : ℝ) (x y : ℂ) (n : ℕ) : ℂ :=
  scale a n * diagonal a x y n (fun _ _ => 1)

private lemma normalized_recurrence {a : ℝ} (ha : a < 1) (ha' : -a < 1) (x y : ℂ) (n : ℕ) :
    normalized a x y (n + 2) =
      ((x + y) / 2) * normalized a x y (n + 1) -
      (((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2) / (4 * (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 3)) *
        (x - y) ^ 2 * normalized a x y n := by
  let c := (((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2) /
    (4 * (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 3)) * scale a n
  have h1 : (2 : ℂ) * n + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  have h3 : (2 : ℂ) * n + 3 ≠ 0 := by exact_mod_cast (show 2 * n + 3 ≠ 0 by omega)
  have hleft :
      scale a (n + 2) =
        c * (((n : ℂ) + 1) * ((n : ℂ) + 2) * (((n : ℂ) + 2) ^ 2 - (a : ℂ) ^ 2)) := by
    rw [scale_step a (n + 1), scale_step a n, Nat.cast_succ]
    rw [show (2 : ℂ) * ((n : ℂ) + 1) + 1 = 2 * (n : ℂ) + 3 by ring,
      show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
    dsimp [c]
    field_simp [h1, h3]
    ring
  have hright :
      scale a (n + 1) / 2 = c * (((n : ℂ) + 1) * (2 * (n : ℂ) + 3)) := by
    rw [scale_step]
    dsimp [c]
    simp only [div_eq_mul_inv, mul_inv_rev]
    linear_combination
      -(((n : ℂ) + 1) * (((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2) * scale a n *
        (2 * (n : ℂ) + 1)⁻¹ / 4) * (mul_inv_cancel₀ h3)
  unfold normalized
  rw [hleft, mul_assoc, diagonal_recurrence ha ha', mul_sub, ← mul_assoc c, ← hright]
  dsimp [c]
  ring

private lemma scale_nonzero {a : ℝ} (ha : a < 1) (ha' : -a < 1) (n : ℕ) :
    scale a n ≠ 0 := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [scale]
    have h1 : (2 : ℂ) * n + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    have hh : ((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero (by simpa using nat_sub_nonzero ha' n) (nat_sub_nonzero ha n)
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hn hh) (mul_ne_zero (by norm_num) h1)) ih

private lemma F_eq_diagonal {a : ℝ} (ha : a < 1) (ha' : -a < 1) (z : ℂ) (n : ℕ) :
    F n a z = ((n.factorial : ℂ) * poch (1 + (a : ℂ)) n) *
      diagonal a z 1 n (fun _ _ => 1) := by
  unfold F diagonal
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij => (1 : ℂ) * (weight a ij.1 * weight (-a) ij.2 * z ^ ij.1 * (1 : ℂ) ^ ij.2)) n, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
  let j := n - i
  have hj : i + j = n := by omega
  have hpos := poch_neg_mul (a : ℂ) i j
  have hzero := poch_neg_mul (0 : ℂ) i j
  rw [hj] at hpos hzero
  simp only [sub_zero, add_zero, poch_one] at hzero
  have hp : poch (1 + (a : ℂ)) j ≠ 0 := by simpa using poch_nonzero ha' j
  have hm := poch_nonzero ha i
  have hi' : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj' : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hpos' := (eq_div_iff hp).2 hpos
  have hzero' := (eq_div_iff hj').2 hzero
  change _ = _ * (1 * (weight a i * weight (-a) j * z ^ i * (1 : ℂ) ^ j))
  rw [hpos', hzero']
  simp only [weight, Complex.ofReal_neg, sub_neg_eq_add, one_pow, one_mul, mul_one]
  have hsign : ((-1 : ℂ) ^ i) * (-1 : ℂ) ^ i = 1 := by rw [← mul_pow]; norm_num
  field_simp [hm, hp, hi', hj']
  linear_combination ((n.factorial : ℂ) * poch (1 + (a : ℂ)) n * z ^ i) * hsign

private lemma normalized_zero (a : ℝ) (x y : ℂ) : normalized a x y 0 = 1 := by
  simp [normalized, scale, diagonal, weight, poch]

private lemma normalized_one {a : ℝ} (ha : a < 1) (ha' : -a < 1) (x y : ℂ) :
    normalized a x y 1 = ((1 + (a : ℂ)) * x + (1 - (a : ℂ)) * y) / 2 := by
  have hm : 1 - (a : ℂ) ≠ 0 := by simpa using nat_sub_nonzero ha 0
  have hp : 1 + (a : ℂ) ≠ 0 := by simpa using nat_sub_nonzero ha' 0
  rw [normalized, scale_step]
  unfold diagonal
  rw [Nat.sum_antidiagonal_succ]
  norm_num [scale, weight, poch]
  field_simp [hm, hp]
  ring

private lemma normalized_homogeneous (a : ℝ) (x y c : ℂ) (n : ℕ) :
    normalized a (c * x) (c * y) n = c ^ n * normalized a x y n := by
  simp only [normalized, diagonal, mul_sum]
  apply sum_congr rfl
  intro ij hij
  rw [mul_pow, mul_pow, ← mem_antidiagonal.mp hij, pow_add]
  ring

private noncomputable def delta (a : ℝ) : ℝ := 1 - (2 * a) ^ 2

private lemma delta_bounds {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    0 ≤ delta a ∧ delta a ≤ 1 := by
  unfold delta
  have h := pow_le_pow_left₀ (show 0 ≤ 2 * a by linarith) (show 2 * a ≤ 1 by linarith) 2
  constructor <;> nlinarith only [h, sq_nonneg (2 * a)]

private noncomputable def onCayley (a t : ℝ) (n : ℕ) : ℂ :=
  normalized a ((1 + (t : ℂ) * Complex.I) ^ 2) ((1 - (t : ℂ) * Complex.I) ^ 2) n

private lemma cayley_zero (a t : ℝ) : onCayley a t 0 = 1 := normalized_zero _ _ _

private lemma cayley_one {a : ℝ} (ha : a < 1) (ha' : -a < 1) (t : ℝ) :
    onCayley a t 1 = ((1 - t ^ 2 : ℝ) : ℂ) + ((2 * a * t : ℝ) : ℂ) * Complex.I := by
  rw [onCayley, normalized_one ha ha']
  push_cast
  linear_combination (t : ℂ) ^ 2 * Complex.I_sq

-- The Cayley parameter t gives the recurrence with coefficients 1 - t²
-- and t² times 1 + (1 - 4a²) / ((2n + 1)(2n + 3)).
private lemma cayley_step {a : ℝ} (ha : a < 1) (ha' : -a < 1) (t : ℝ) (n : ℕ) :
    onCayley a t (n + 2) =
      ((1 - t ^ 2 : ℝ) : ℂ) * onCayley a t (n + 1) +
      (((1 + perturbation (delta a) n) * t ^ 2 : ℝ) : ℂ) * onCayley a t n := by
  let x : ℂ := (1 + (t : ℂ) * Complex.I) ^ 2
  let y : ℂ := (1 - (t : ℂ) * Complex.I) ^ 2
  have hsum : (x + y) / 2 = ((1 - t ^ 2 : ℝ) : ℂ) := by
    dsimp [x, y]
    push_cast
    linear_combination (t : ℂ) ^ 2 * Complex.I_sq
  have hdiff : (x - y) ^ 2 = -16 * (t : ℂ) ^ 2 := by
    rw [show x - y = 4 * (t : ℂ) * Complex.I by dsimp [x, y]; ring]
    linear_combination 16 * (t : ℂ) ^ 2 * Complex.I_sq
  have hcoef :
      (((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2) / (4 * (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 3)) *
        16 = ((1 + perturbation (delta a) n : ℝ) : ℂ) := by
    unfold perturbation delta
    push_cast
    have h1 : (2 : ℂ) * n + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
    have h3 : (2 : ℂ) * n + 3 ≠ 0 := by exact_mod_cast (show 2 * n + 3 ≠ 0 by omega)
    rw [mul_assoc (4 : ℂ)]
    set D : ℂ := (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 3) with hD
    have hD0 : D ≠ 0 := mul_ne_zero h1 h3
    field_simp [hD0]
    rw [hD]
    ring
  change normalized a x y (n + 2) = _
  rw [normalized_recurrence ha ha', hsum, hdiff]
  change _ * onCayley a t (n + 1) - _ * _ * onCayley a t n = _
  rw [show -16 * (t : ℂ) ^ 2 = -(16 * (t : ℂ) ^ 2) by ring,
    mul_neg, neg_mul, sub_neg_eq_add, ← mul_assoc, hcoef]
  push_cast
  rfl

private lemma cayley_re {a : ℝ} (ha : a < 1) (ha' : -a < 1) (t : ℝ) (n : ℕ) :
    (onCayley a t n).re = continuant (t ^ 2) (perturbation (delta a)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cayley_zero, continuant]
  | one =>
    rw [cayley_one ha ha', Complex.add_re, Complex.mul_I_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, continuant]
  | more n ih ih' =>
    rw [cayley_step ha ha' t n, Complex.add_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ih, ih', continuant]

private lemma cayley_im {a : ℝ} (ha : a < 1) (ha' : -a < 1) (t : ℝ) (n : ℕ) :
    (onCayley a t (n + 1)).im =
      2 * a * t * continuant (t ^ 2) (fun j => perturbation (delta a) (j + 1)) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [cayley_one ha ha', Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add, continuant, mul_one]
  | one =>
    simp only [cayley_step ha ha' t 0, cayley_zero, cayley_one ha ha', Complex.add_im,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, zero_mul, add_zero, zero_add, continuant]
    ring
  | more n ih ih' =>
    rw [cayley_step ha ha' t (n + 1), Complex.add_im, Complex.mul_im, Complex.mul_im]
    simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, ih, ih', continuant]
    ring

private lemma cayley_at_zero {a : ℝ} (ha : a < 1) (ha' : -a < 1) (n : ℕ) :
    onCayley a 0 n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact cayley_zero a 0
  | one => simp [cayley_one ha ha']
  | more n _ ih' => simp [cayley_step ha ha' 0 n, ih']

private lemma cayley_odd_le {a t : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) (ht : t ^ 2 ≤ 1)
    (n : ℕ) (hn : Odd n) : ‖onCayley a t n‖ ≤ 1 := by
  have ha1 : a < 1 := by linarith
  have ha2 : -a < 1 := by linarith
  obtain ⟨hδ, hδ'⟩ := delta_bounds ha ha'
  cases n with
  | zero => simp at hn
  | succ n =>
    have hn' : Even n := by
      rw [Nat.odd_iff] at hn
      rw [Nat.even_iff]
      omega
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq,
      cayley_re ha1 ha2, cayley_im ha1 ha2,
      show (2 * a * t * continuant (t ^ 2) (fun j => perturbation (delta a) (j + 1)) n) ^ 2 =
        (1 - delta a) * t ^ 2 *
          continuant (t ^ 2) (fun j => perturbation (delta a) (j + 1)) n ^ 2 by unfold delta; ring]
    exact odd_square_bound (sq_nonneg t) ht hδ hδ' n hn'

private lemma cayley_even_le {a t : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) (ht : t ^ 2 ≤ 1)
    (n : ℕ) : Even n → 1 ≤ ‖onCayley a 1 n‖ ∧ ‖onCayley a t n‖ ≤ ‖onCayley a 1 n‖ := by
  have ha1 : a < 1 := by linarith
  have ha2 : -a < 1 := by linarith
  have hδ := (delta_bounds ha ha').1
  induction n using Nat.twoStepInduction with
  | zero => simp [cayley_zero]
  | one => simp
  | more n ih _ =>
    intro he
    have he' : Even n := by rw [Nat.even_iff] at he ⊢; omega
    have ho : Odd (n + 1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he'; omega
    let b := 1 + perturbation (delta a) n
    have hb : 1 ≤ b := by dsimp [b]; linarith [perturbation_nonneg hδ n]
    have hb0 : 0 ≤ b := zero_le_one.trans hb
    obtain ⟨hprev, hcomp⟩ := ih he'
    have hodd := cayley_odd_le ha ha' ht (n + 1) ho
    have hend : ‖onCayley a 1 (n + 2)‖ = b * ‖onCayley a 1 n‖ := by
      rw [cayley_step ha1 ha2 1 n]
      simp only [one_pow, sub_self, Complex.ofReal_zero, zero_mul, zero_add, mul_one, norm_mul]
      rw [Complex.norm_of_nonneg hb0]
    have hend1 : 1 ≤ b * ‖onCayley a 1 n‖ :=
      one_le_mul_of_one_le_of_one_le hb hprev
    refine ⟨hend.symm ▸ hend1, ?_⟩
    rw [cayley_step ha1 ha2 t n, hend]
    change ‖((1 - t ^ 2 : ℝ) : ℂ) * onCayley a t (n + 1) +
      ((b * t ^ 2 : ℝ) : ℂ) * onCayley a t n‖ ≤ _
    calc
      _ ≤ ‖((1 - t ^ 2 : ℝ) : ℂ) * onCayley a t (n + 1)‖ +
          ‖((b * t ^ 2 : ℝ) : ℂ) * onCayley a t n‖ := norm_add_le _ _
      _ = (1 - t ^ 2) * ‖onCayley a t (n + 1)‖ + (b * t ^ 2) * ‖onCayley a t n‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht),
          Complex.norm_of_nonneg (mul_nonneg hb0 (sq_nonneg t))]
      _ ≤ (1 - t ^ 2) * 1 + (b * t ^ 2) * ‖onCayley a 1 n‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hodd (sub_nonneg.mpr ht))
          (mul_le_mul_of_nonneg_left hcomp (mul_nonneg hb0 (sq_nonneg t)))
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hend1)]

private lemma principal_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  simp [one_div]

private lemma principal_neg_one : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (show (-1 : ℂ) ≠ 0 by norm_num), Complex.log_neg_one]
  calc
    _ = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) := congrArg Complex.exp (by ring)
    _ = _ := Complex.exp_pi_div_two_mul_I

private lemma principal_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_ofReal_re, hz, Real.one_rpow, one_mul]
  exact Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩

private lemma add_one_ne_zero {w : ℂ} (hw : 0 ≤ w.re) : 1 + w ≠ 0 := by
  intro he
  have he' := congrArg Complex.re he
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he'
  linarith

private lemma cayley_parameter {w : ℂ} (hw : ‖w‖ = 1) (hw' : 0 ≤ w.re) :
    ∃ t : ℝ, t ^ 2 ≤ 1 ∧ (t : ℂ) * Complex.I * (1 + w) = w - 1 := by
  let t := w.im / (1 + w.re)
  have hp : 0 < 1 + w.re := by linarith
  have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using
      (show Complex.normSq w = 1 by rw [Complex.normSq_eq_norm_sq, hw, one_pow])
  refine ⟨t, ?_, ?_⟩
  · dsimp [t]
    rw [div_pow, div_le_one (pow_pos hp 2)]
    nlinarith only [hn, hw', sq_nonneg w.re]
  · apply Complex.ext
    · rw [Complex.mul_re, Complex.mul_I_re, Complex.mul_I_im]
      simp only [Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_mul, zero_sub,
        Complex.add_im, Complex.one_im, zero_add, Complex.sub_re, Complex.one_re]
      dsimp [t]
      field_simp [hp.ne']
      nlinarith only [hn]
    · rw [Complex.mul_im, Complex.mul_I_re, Complex.mul_I_im]
      simp only [Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_mul, zero_add,
        Complex.add_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      exact div_mul_cancel₀ _ hp.ne'

-- The Cayley polynomial differs from the expression under the norm by a
-- scalar whose modulus is independent of the point on the unit circle.
private lemma cayley_ratio {a : ℝ} (ha : a < 1) (ha' : -a < 1) (n : ℕ)
    {z w : ℂ} {t : ℝ} (hw : z ^ (1 / 2 : ℂ) = w) (hw0 : 1 + w ≠ 0)
    (ht : (t : ℂ) * Complex.I * (1 + w) = w - 1) :
    ‖(n.factorial : ℂ) * poch (1 + (a : ℂ)) n‖ * ‖onCayley a t n‖ =
      (‖scale a n‖ * (2 : ℝ) ^ (2 * n)) * ratio n a z := by
  let c : ℂ := 2 / (1 + w)
  have hwsq : w ^ (2 : ℕ) = z := hw ▸ principal_sq z
  have hy : 1 - (t : ℂ) * Complex.I = c := by
    apply (eq_div_iff hw0).mpr
    rw [sub_mul, one_mul, ht]
    ring
  have hx : 1 + (t : ℂ) * Complex.I = c * w := by
    have he : 1 + (t : ℂ) * Complex.I = 2 * w / (1 + w) := by
      apply (eq_div_iff hw0).mpr
      rw [add_mul, one_mul, ht]
      ring
    rw [he, div_mul_eq_mul_div]
  have hQ : onCayley a t n = c ^ (2 * n) * normalized a z 1 n := by
    unfold onCayley
    rw [hx, hy, mul_pow, hwsq]
    calc
      _ = normalized a (c ^ 2 * z) (c ^ 2 * 1) n := by rw [mul_one]
      _ = _ := by rw [normalized_homogeneous, ← pow_mul]
  have hpoly : ((n.factorial : ℂ) * poch (1 + (a : ℂ)) n) * onCayley a t n =
      c ^ (2 * n) * scale a n * F n a z := by
    rw [hQ, F_eq_diagonal ha ha' z n, normalized]
    ring
  have h := congrArg norm hpoly
  dsimp only [c] at h
  simp only [norm_mul, norm_pow, norm_div, Complex.norm_two] at h
  simp only [norm_mul, ratio, hw]
  rw [h, div_pow]
  ring

private lemma main_proof : type_of% @OMA.S_mo_304042.main := by
  intro n a _ ha ha' z hz
  have ha1 : a < 1 := by linarith
  have ha2 : -a < 1 := by linarith
  let w := z ^ (1 / 2 : ℂ)
  have hw' : 0 ≤ w.re := principal_re_nonneg hz
  have hwn : ‖w‖ = 1 := by
    have h := congrArg norm (principal_sq z)
    rw [norm_pow, hz] at h
    exact (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (by simpa only [one_pow] using h)
  obtain ⟨t, ht, ht'⟩ := cayley_parameter hwn hw'
  have hratio := cayley_ratio ha1 ha2 n rfl (add_one_ne_zero hw') ht'
  have hpos : 0 < ‖scale a n‖ * (2 : ℝ) ^ (2 * n) :=
    mul_pos (norm_pos_iff.mpr (scale_nonzero ha1 ha2 n)) (by positivity)
  apply (mul_le_mul_iff_right₀ hpos).mp
  by_cases hn : n % 2 = 1
  · have hone := cayley_ratio ha1 ha2 n (z := 1) (w := 1) (t := 0)
      (by simp) (by norm_num) (by simp)
    rw [if_pos hn, ← hratio, ← hone]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [cayley_at_zero ha1 ha2] using cayley_odd_le ha ha' ht n (Nat.odd_iff.mpr hn)
  · have hI : 1 + Complex.I ≠ 0 := add_one_ne_zero (by simp)
    have hminus := cayley_ratio ha1 ha2 n (t := 1) principal_neg_one hI (by
      simp only [Complex.ofReal_one, one_mul]
      linear_combination Complex.I_mul_I)
    rw [if_neg hn, ← hratio, ← hminus]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (cayley_even_le ha ha' ht n (Nat.not_odd_iff_even.mp (hn ∘ Nat.odd_iff.mp))).2

end OMA.P_mo_304042

theorem OMA.solution : type_of% @OMA.S_mo_304042.main :=
  OMA.P_mo_304042.main_proof
