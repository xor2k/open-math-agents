import OMAStatements.S_mo_186546

namespace OMA.S_mo_186546

/-!
# Proof of mo-186546 (Dimension and Structure of CM Cusp Form Spaces)

All auxiliary definitions and lemmas are private and constructive (zero
Classical.choice).
-/

/-! ## Section 1: Quadratic Characters chi4 and chi3 -/

private theorem chi4_mul (m n : Nat) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  rw [Nat.mul_mod]
  have hm : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  revert hm hn
  generalize m % 4 = a
  generalize n % 4 = b
  intro ha hb
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

private theorem chi4_range (n : Nat) : chi4 n = -1 ∨ chi4 n = 0 ∨ chi4 n = 1 := by
  unfold chi4
  have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
  revert hn
  generalize n % 4 = a
  intro ha
  match a with
  | 0 => exact Or.inr (Or.inl rfl)
  | 1 => exact Or.inr (Or.inr rfl)
  | 2 => exact Or.inr (Or.inl rfl)
  | 3 => exact Or.inl rfl

private theorem chi3_mul (m n : Nat) : chi3 (m * n) = chi3 m * chi3 n := by
  unfold chi3
  rw [Nat.mul_mod]
  have hm : m % 3 < 3 := Nat.mod_lt m (by decide)
  have hn : n % 3 < 3 := Nat.mod_lt n (by decide)
  revert hm hn
  generalize m % 3 = a
  generalize n % 3 = b
  intro ha hb
  match a, b with
  | 0, 0 | 0, 1 | 0, 2
  | 1, 0 | 1, 1 | 1, 2
  | 2, 0 | 2, 1 | 2, 2 => rfl

private theorem chi3_range (n : Nat) : chi3 n = -1 ∨ chi3 n = 0 ∨ chi3 n = 1 := by
  unfold chi3
  have hn : n % 3 < 3 := Nat.mod_lt n (by decide)
  revert hn
  generalize n % 3 = a
  intro ha
  match a with
  | 0 => exact Or.inr (Or.inl rfl)
  | 1 => exact Or.inr (Or.inr rfl)
  | 2 => exact Or.inl rfl

private theorem hasCMBy_iff_twist (χ : QuadChar) (f : QSeries) :
    HasCMBy χ.val f ↔ (f 0 = 0 ∧ ∀ n : Nat, χ.val n ≠ 0 → twistOp χ.val f n = f n) := by
  constructor
  · rintro ⟨h0, hcm⟩
    refine ⟨h0, fun n hne => ?_⟩
    unfold twistOp
    rcases χ.val_range n with h | h | h
    · rw [h, hcm n h]; omega
    · exact absurd h hne
    · rw [h]; omega
  · rintro ⟨h0, htw⟩
    refine ⟨h0, fun n hm => ?_⟩
    have hne : χ.val n ≠ 0 := by omega
    have h := htw n hne
    unfold twistOp at h
    rw [hm] at h
    omega

private theorem hasCMBy_linComb2 (χ : QuadChar) (f g : QSeries) (c₁ c₂ : Int)
    (hf : HasCMBy χ.val f) (hg : HasCMBy χ.val g) :
    HasCMBy χ.val (fun n => c₁ * f n + c₂ * g n) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [hf.1, hg.1]
    omega
  · intro n hm
    dsimp only
    rw [hf.2 n hm, hg.2 n hm]
    omega

/-! ## Section 2: Finite Sums and Pair Sums -/

private theorem natSum_eq_zero (n : Nat) (g : Nat → Int)
    (hg : ∀ j : Nat, j < n → g j = 0) : natSum n g = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)), hg k (Nat.lt_succ_self k)]
    omega

private theorem natSum_single_nonzero (r m : Nat) (g : Nat → Int) (hm : m < r)
    (hz : ∀ j : Nat, j < r → j ≠ m → g j = 0) : natSum r g = g m := by
  induction r with
  | zero => omega
  | succ k ih =>
    simp only [natSum]
    by_cases hkm : k = m
    · subst hkm
      rw [natSum_eq_zero k g (fun j hj => hz j (Nat.lt_succ_of_lt hj) (by omega))]
      omega
    · have hm' : m < k := by omega
      rw [ih hm' (fun j hj hne => hz j (Nat.lt_succ_of_lt hj) hne),
          hz k (Nat.lt_succ_self k) hkm]
      omega

private def pairAdd (p q : Int × Int) : Int × Int :=
  (p.1 + q.1, p.2 + q.2)

private theorem pairAdd_comm (p q : Int × Int) : pairAdd p q = pairAdd q p := by
  cases p; cases q; simp only [pairAdd]; exact Prod.ext (by omega) (by omega)

private theorem pairAdd_assoc (p q r : Int × Int) :
    pairAdd (pairAdd p q) r = pairAdd p (pairAdd q r) := by
  cases p; cases q; cases r; simp only [pairAdd]; exact Prod.ext (by omega) (by omega)

private theorem pairAdd_zero_left (p : Int × Int) : pairAdd (0, 0) p = p := by
  cases p; simp only [pairAdd]; exact Prod.ext (by omega) (by omega)

private theorem pairAdd_zero_right (p : Int × Int) : pairAdd p (0, 0) = p := by
  cases p; simp only [pairAdd]; exact Prod.ext (by omega) (by omega)

private def natSumPair : Nat → (Nat → Int × Int) → Int × Int
  | 0, _ => (0, 0)
  | n + 1, g => pairAdd (natSumPair n g) (g n)

private theorem natSumPair_fst (n : Nat) (g : Nat → Int × Int) :
    (natSumPair n g).1 = natSum n (fun j => (g j).1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSumPair, natSum, pairAdd]
    rw [ih]

private theorem natSumPair_congr (n : Nat) (g h : Nat → Int × Int)
    (heq : ∀ j : Nat, j < n → g j = h j) : natSumPair n g = natSumPair n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSumPair]
    rw [ih (fun j hj => heq j (Nat.lt_succ_of_lt hj)), heq k (Nat.lt_succ_self k)]

private theorem natSumPair_zero (n : Nat) : natSumPair n (fun _ => (0, 0)) = (0, 0) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natSumPair, ih, pairAdd_zero_left]

private theorem natSumPair_add (n : Nat) (g h : Nat → Int × Int) :
    natSumPair n (fun j => pairAdd (g j) (h j)) = pairAdd (natSumPair n g) (natSumPair n h) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSumPair]
    rw [ih]
    cases natSumPair k g; cases natSumPair k h; cases g k; cases h k
    simp only [pairAdd]
    exact Prod.ext (by omega) (by omega)

private theorem natSumPair_succ_left (n : Nat) (g : Nat → Int × Int) :
    natSumPair (n + 1) g = pairAdd (g 0) (natSumPair n (fun j => g (j + 1))) := by
  induction n with
  | zero => simp only [natSumPair, pairAdd_zero_left, pairAdd_zero_right]
  | succ k ih =>
    change pairAdd (natSumPair (k + 1) g) (g (k + 1)) =
      pairAdd (g 0) (pairAdd (natSumPair k (fun j => g (j + 1))) (g (k + 1)))
    rw [ih, pairAdd_assoc]

private theorem natSumPair_rev (n : Nat) (g : Nat → Int × Int) :
    natSumPair n (fun j => g (n - 1 - j)) = natSumPair n g := by
  induction n generalizing g with
  | zero => rfl
  | succ k ih =>
    change pairAdd (natSumPair k (fun j => g (k + 1 - 1 - j))) (g (k + 1 - 1 - k)) =
      natSumPair (k + 1) g
    have hcongr : natSumPair k (fun j => g (k + 1 - 1 - j)) =
        natSumPair k (fun j => g ((k - 1 - j) + 1)) := by
      apply natSumPair_congr
      intro j hj
      have hidx : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hidx]
    rw [hcongr]
    have h0 : k + 1 - 1 - k = 0 := by omega
    rw [h0]
    have hih := ih (fun j => g (j + 1))
    rw [hih, pairAdd_comm, ← natSumPair_succ_left]

private theorem natSumPair_swap (m n : Nat) (f : Nat → Nat → Int × Int) :
    natSumPair m (fun i => natSumPair n (fun j => f i j)) =
      natSumPair n (fun j => natSumPair m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [natSumPair]
    symm
    exact natSumPair_zero n
  | succ k ih =>
    simp only [natSumPair]
    rw [ih, ← natSumPair_add]

private def intRangeSumPair (B : Nat) (g : Int → Int × Int) : Int × Int :=
  natSumPair (2 * B + 1) (fun j => g ((j : Int) - (B : Int)))

private theorem intRangeSumPair_fst (B : Nat) (g : Int → Int × Int) :
    (intRangeSumPair B g).1 = intRangeSum B (fun x => (g x).1) := by
  unfold intRangeSumPair intRangeSum
  exact natSumPair_fst (2 * B + 1) (fun j => g ((j : Int) - (B : Int)))

private theorem intRangeSumPair_neg (B : Nat) (g : Int → Int × Int) :
    intRangeSumPair B (fun x => g (-x)) = intRangeSumPair B g := by
  unfold intRangeSumPair
  have hcongr :
      natSumPair (2 * B + 1) (fun j => g (-((j : Int) - (B : Int)))) =
        natSumPair (2 * B + 1) (fun j => g ((((2 * B + 1 - 1 - j : Nat) : Int)) - (B : Int))) := by
    apply natSumPair_congr
    intro j hj
    have harg : -((j : Int) - (B : Int)) = (((2 * B + 1 - 1 - j : Nat) : Int)) - (B : Int) := by
      omega
    rw [harg]
  rw [hcongr]
  exact natSumPair_rev (2 * B + 1) (fun j => g ((j : Int) - (B : Int)))

private theorem intRangeSumPair_swap (A B : Nat) (F : Int → Int → Int × Int) :
    intRangeSumPair A (fun a => intRangeSumPair B (fun b => F a b)) =
      intRangeSumPair B (fun b => intRangeSumPair A (fun a => F a b)) := by
  unfold intRangeSumPair
  exact natSumPair_swap (2 * A + 1) (2 * B + 1)
    (fun i j => F ((i : Int) - (A : Int)) ((j : Int) - (B : Int)))

private theorem intRangeSumPair_congr (B : Nat) (g h : Int → Int × Int)
    (heq : ∀ x : Int, -(B : Int) ≤ x → x ≤ (B : Int) → g x = h x) :
    intRangeSumPair B g = intRangeSumPair B h := by
  unfold intRangeSumPair
  apply natSumPair_congr
  intro j hj
  exact heq ((j : Int) - (B : Int)) (by omega) (by omega)

private def intIntervalSumPair (L : Int) : Nat → (Int → Int × Int) → Int × Int
  | 0, _ => (0, 0)
  | k + 1, g => pairAdd (intIntervalSumPair L k g) (g (L + (k : Int)))

private theorem intRangeSumPair_eq_interval (B : Nat) (g : Int → Int × Int) :
    intRangeSumPair B g = intIntervalSumPair (-(B : Int)) (2 * B + 1) g := by
  unfold intRangeSumPair
  suffices h : ∀ n : Nat,
      natSumPair n (fun j => g ((j : Int) - (B : Int))) =
        intIntervalSumPair (-(B : Int)) n g from h (2 * B + 1)
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSumPair, intIntervalSumPair]
    rw [ih]
    have harg : (k : Int) - (B : Int) = -(B : Int) + (k : Int) := by omega
    rw [harg]

private theorem intIntervalSumPair_shift (L s : Int) (k : Nat) (g : Int → Int × Int) :
    intIntervalSumPair L k (fun x => g (x + s)) = intIntervalSumPair (L + s) k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [intIntervalSumPair]
    rw [ih]
    have harg : L + (m : Int) + s = L + s + (m : Int) := by omega
    rw [harg]

private theorem intIntervalSumPair_succ_left (L : Int) (k : Nat) (g : Int → Int × Int) :
    intIntervalSumPair L (k + 1) g = pairAdd (g L) (intIntervalSumPair (L + 1) k g) := by
  induction k with
  | zero =>
    simp only [intIntervalSumPair, pairAdd_zero_left, pairAdd_zero_right]
    have h0 : L + ((0 : Nat) : Int) = L := by omega
    rw [h0]
  | succ m ih =>
    change pairAdd (intIntervalSumPair L (m + 1) g) (g (L + ((m + 1 : Nat) : Int))) =
      pairAdd (g L) (pairAdd (intIntervalSumPair (L + 1) m g) (g (L + 1 + (m : Int))))
    rw [ih, pairAdd_assoc]
    have harg : L + 1 + (m : Int) = L + ((m + 1 : Nat) : Int) := by omega
    rw [harg]

private theorem intIntervalSumPair_trim_right (L : Int) (k r : Nat) (g : Int → Int × Int)
    (hz : ∀ j : Nat, j < r → g (L + ((k + j : Nat) : Int)) = (0, 0)) :
    intIntervalSumPair L (k + r) g = intIntervalSumPair L k g := by
  induction r with
  | zero => rfl
  | succ m ih =>
    have hstep : k + (m + 1) = (k + m) + 1 := by omega
    rw [hstep]
    simp only [intIntervalSumPair]
    rw [hz m (Nat.lt_succ_self m), pairAdd_zero_right]
    exact ih (fun j hj => hz j (Nat.lt_succ_of_lt hj))

private theorem intIntervalSumPair_trim_left (L : Int) (l k : Nat) (g : Int → Int × Int)
    (hz : ∀ j : Nat, j < l → g (L + (j : Int)) = (0, 0)) :
    intIntervalSumPair L (l + k) g = intIntervalSumPair (L + (l : Int)) k g := by
  induction l generalizing L with
  | zero =>
    simp only [Nat.zero_add]
    have h0 : L + ((0 : Nat) : Int) = L := by omega
    rw [h0]
  | succ m ih =>
    have hstep : m + 1 + k = (m + k) + 1 := by omega
    rw [hstep, intIntervalSumPair_succ_left]
    have h0 : g L = (0, 0) := by
      have := hz 0 (Nat.zero_lt_succ m)
      have ha : L + ((0 : Nat) : Int) = L := by omega
      rw [ha] at this
      exact this
    rw [h0, pairAdd_zero_left]
    have hih := ih (L + 1) (fun j hj => by
      have := hz (j + 1) (Nat.succ_lt_succ hj)
      have ha : L + 1 + (j : Int) = L + ((j + 1 : Nat) : Int) := by omega
      rw [ha]
      exact this)
    rw [hih]
    have harg : L + 1 + (m : Int) = L + ((m + 1 : Nat) : Int) := by omega
    rw [harg]

private theorem intIntervalSumPair_eq_range_of_support (B : Nat) (L : Int) (len : Nat)
    (g : Int → Int × Int)
    (hsupp : ∀ x : Int, x < -(B : Int) ∨ (B : Int) < x → g x = (0, 0))
    (hL : L ≤ -(B : Int)) (hR : (B : Int) < L + (len : Int)) :
    intIntervalSumPair L len g = intRangeSumPair B g := by
  rw [intRangeSumPair_eq_interval]
  let l : Nat := Int.toNat (-(B : Int) - L)
  let r : Nat := Int.toNat (L + (len : Int) - (B : Int) - 1)
  have hl : (l : Int) = -(B : Int) - L := Int.toNat_of_nonneg (by omega)
  have hr : (r : Int) = L + (len : Int) - (B : Int) - 1 := Int.toNat_of_nonneg (by omega)
  have hlen : len = l + ((2 * B + 1) + r) := by omega
  rw [hlen]
  rw [intIntervalSumPair_trim_left L l ((2 * B + 1) + r) g (fun j hj => hsupp _ (Or.inl (by omega)))]
  have hbase : L + (l : Int) = -(B : Int) := by omega
  rw [hbase]
  exact intIntervalSumPair_trim_right (-(B : Int)) (2 * B + 1) r g
    (fun j hj => hsupp _ (Or.inr (by omega)))

private theorem intRangeSumPair_shear (B : Nat) (s : Int) (g : Int → Int × Int)
    (hs1 : -(B : Int) ≤ s) (hs2 : s ≤ (B : Int))
    (hsupp : ∀ x : Int, x < -(B : Int) ∨ (B : Int) < x → g x = (0, 0)) :
    intRangeSumPair (2 * B) (fun x => g (x + s)) = intRangeSumPair B g := by
  rw [intRangeSumPair_eq_interval, intIntervalSumPair_shift]
  exact intIntervalSumPair_eq_range_of_support B (-(2 * B : Nat) + s) (2 * (2 * B) + 1) g
    hsupp (by omega) (by omega)

/-! ## Section 3: Gaussian Ring Z[i] and theta4 -/

private theorem gaussMul_comm (a b c d : Int) : gaussMul a b c d = gaussMul c d a b := by
  unfold gaussMul
  apply Prod.ext
  · rw [Int.mul_comm a c, Int.mul_comm b d]
  · rw [Int.mul_comm a d, Int.mul_comm b c, Int.add_comm]

private theorem gaussMul_assoc (a b c d e f : Int) :
    let p := gaussMul a b c d
    let q := gaussMul c d e f
    gaussMul p.1 p.2 e f = gaussMul a b q.1 q.2 := by
  simp only [gaussMul]
  apply Prod.ext
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have h1 : b * (c * f) = b * (f * c) := by rw [Int.mul_comm c f]
    omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega

private theorem gaussMul_pairAdd (u v : Int) (p q : Int × Int) :
    gaussMul u v (pairAdd p q).1 (pairAdd p q).2 =
      pairAdd (gaussMul u v p.1 p.2) (gaussMul u v q.1 q.2) := by
  cases p; cases q
  simp only [gaussMul, pairAdd, Int.mul_add]
  exact Prod.ext (by omega) (by omega)

private theorem gaussMul_natSumPair (u v : Int) (n : Nat) (g : Nat → Int × Int) :
    let S := natSumPair n g
    gaussMul u v S.1 S.2 = natSumPair n (fun j => gaussMul u v (g j).1 (g j).2) := by
  induction n with
  | zero =>
    simp only [natSumPair, gaussMul]
    exact Prod.ext (by omega) (by omega)
  | succ k ih =>
    simp only [natSumPair]
    rw [gaussMul_pairAdd, ih]

private theorem gaussMul_intRangeSumPair (u v : Int) (B : Nat) (g : Int → Int × Int) :
    let S := intRangeSumPair B g
    gaussMul u v S.1 S.2 = intRangeSumPair B (fun x => gaussMul u v (g x).1 (g x).2) := by
  unfold intRangeSumPair
  exact gaussMul_natSumPair u v (2 * B + 1) (fun j => g ((j : Int) - (B : Int)))

private theorem gaussPow_mul (a b c d : Int) (m : Nat) :
    let p := gaussMul a b c d
    let pa := gaussPow a b m
    let pc := gaussPow c d m
    gaussPow p.1 p.2 m = gaussMul pa.1 pa.2 pc.1 pc.2 := by
  induction m with
  | zero =>
    simp only [gaussPow, gaussMul]
    exact Prod.ext (by omega) (by omega)
  | succ k ih =>
    simp only [gaussPow]
    rw [ih]
    have h1 := gaussMul_assoc (gaussPow a b k).1 (gaussPow a b k).2
      (gaussPow c d k).1 (gaussPow c d k).2 (gaussMul a b c d).1 (gaussMul a b c d).2
    have h2 := gaussMul_assoc (gaussPow c d k).1 (gaussPow c d k).2 a b c d
    have h3 : gaussMul (gaussPow c d k).1 (gaussPow c d k).2 a b =
        gaussMul a b (gaussPow c d k).1 (gaussPow c d k).2 := gaussMul_comm _ _ _ _
    have h4 := gaussMul_assoc (gaussPow a b k).1 (gaussPow a b k).2 a b
      (gaussMul (gaussPow c d k).1 (gaussPow c d k).2 c d).1
      (gaussMul (gaussPow c d k).1 (gaussPow c d k).2 c d).2
    have h5 := gaussMul_assoc a b (gaussPow c d k).1 (gaussPow c d k).2 c d
    rw [h1, ← h2, h3, h5, ← h4]

private theorem gaussPow_add (a b : Int) (n1 n2 : Nat) :
    gaussPow a b (n1 + n2) =
      gaussMul (gaussPow a b n1).1 (gaussPow a b n1).2 (gaussPow a b n2).1 (gaussPow a b n2).2 := by
  induction n2 with
  | zero =>
    simp only [Nat.add_zero, gaussPow, gaussMul]
    exact Prod.ext (by omega) (by omega)
  | succ t iht =>
    have ha : n1 + (t + 1) = (n1 + t) + 1 := by omega
    rw [ha]
    simp only [gaussPow]
    rw [iht, gaussMul_assoc]

private theorem gaussPow_i_mod4 (m : Nat) :
    gaussPow 0 1 m =
      match m % 4 with
      | 0 => (1, 0)
      | 1 => (0, 1)
      | 2 => (-1, 0)
      | _ => (0, -1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [gaussPow]
    rw [ih]
    have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hmod : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    rw [hmod]
    revert hk
    generalize k % 4 = r
    intro hr
    match r with
    | 0 | 1 | 2 | 3 => rfl

private theorem sq_add_sq_mod4_ne3 (a b : Int) : (a * a + b * b) % 4 ≠ 3 := by
  have ha := Int.mul_ediv_add_emod a 4
  have hb := Int.mul_ediv_add_emod b 4
  have ha1 : 0 ≤ a % 4 := Int.emod_nonneg a (by omega)
  have ha2 : a % 4 < 4 := Int.emod_lt_of_pos a (by omega)
  have hb1 : 0 ≤ b % 4 := Int.emod_nonneg b (by omega)
  have hb2 : b % 4 < 4 := Int.emod_lt_of_pos b (by omega)
  let qa := a / 4
  let ra := a % 4
  let qb := b / 4
  let rb := b % 4
  have hsq : a * a + b * b =
      4 * (qa * (4 * qa) + 2 * (qa * ra) + qb * (4 * qb) + 2 * (qb * rb)) + (ra * ra + rb * rb) := by
    have ha' : a = 4 * qa + ra := by omega
    have hb' : b = 4 * qb + rb := by omega
    rw [ha', hb']
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : ra * (4 * qa) = 4 * (qa * ra) := by
      rw [Int.mul_comm ra (4 * qa), Int.mul_assoc]
    have h2 : rb * (4 * qb) = 4 * (qb * rb) := by
      rw [Int.mul_comm rb (4 * qb), Int.mul_assoc]
    omega
  rw [hsq, Int.mul_add_emod_self_left]
  have hra : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 := by omega
  have hrb : rb = 0 ∨ rb = 1 ∨ rb = 2 ∨ rb = 3 := by omega
  rcases hra with h1 | h1 | h1 | h1 <;>
    rcases hrb with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> decide

private theorem theta4_hasCMBy (k : Nat) : HasCMBy chi4 (theta4 k) := by
  refine ⟨by simp [theta4], ?_⟩
  intro n hchi
  have hmod : n % 4 = 3 := by
    unfold chi4 at hchi
    have hn : n % 4 < 4 := Nat.mod_lt n (by decide)
    revert hchi hn
    generalize n % 4 = r
    intro hchi hr
    match r with
    | 0 | 1 | 2 => simp at hchi
    | 3 => rfl
  have hn0 : n ≠ 0 := by omega
  unfold theta4
  simp only [hn0, ↓reduceIte, intRangeSum]
  apply natSum_eq_zero
  intro i _
  apply natSum_eq_zero
  intro j _
  split
  · rename_i heq
    exfalso
    have hne := sq_add_sq_mod4_ne3 ((i : Int) - (n : Int)) ((j : Int) - (n : Int))
    rw [heq] at hne
    have hm : ((n : Int)) % 4 = 3 := by omega
    exact hne hm
  · rfl

private theorem theta4_vanish_of_not_dvd4 (k n : Nat) (hnd : (k - 1) % 4 ≠ 0) :
    theta4 k n = 0 := by
  by_cases hn0 : n = 0
  · simp [theta4, hn0]
  let F : Int → Int → Int × Int := fun a b =>
    if a * a + b * b = (n : Int) then gaussPow a b (k - 1) else (0, 0)
  let S : Int × Int := intRangeSumPair n (fun a => intRangeSumPair n (fun b => F a b))
  have htheta : theta4 k n = S.1 := by
    unfold theta4
    simp only [hn0, ↓reduceIte]
    have hinner : ∀ a : Int,
        intRangeSum n (fun b =>
          if a * a + b * b = (n : Int) then (gaussPow a b (k - 1)).1 else 0) =
        (intRangeSumPair n (fun b => F a b)).1 := by
      intro a
      rw [intRangeSumPair_fst]
      congr 1
      funext b
      dsimp only [F]
      split <;> rfl
    simp only [hinner]
    exact (intRangeSumPair_fst n (fun a => intRangeSumPair n (fun b => F a b))).symm
  let w := gaussPow 0 1 (k - 1)
  have hinv : gaussMul w.1 w.2 S.1 S.2 = S := by
    show gaussMul w.1 w.2 S.1 S.2 = intRangeSumPair n (fun a => intRangeSumPair n (fun b => F a b))
    rw [gaussMul_intRangeSumPair]
    have h1 :
        intRangeSumPair n (fun a =>
          gaussMul w.1 w.2 (intRangeSumPair n (fun b => F a b)).1
            (intRangeSumPair n (fun b => F a b)).2) =
        intRangeSumPair n (fun a =>
          intRangeSumPair n (fun b => F (-b) a)) := by
      apply intRangeSumPair_congr
      intro a _ _
      rw [gaussMul_intRangeSumPair]
      apply intRangeSumPair_congr
      intro b _ _
      show gaussMul w.1 w.2 (F a b).1 (F a b).2 = F (-b) a
      dsimp only [F]
      have hnorm : (-b) * (-b) + a * a = a * a + b * b := by
        have hsq : (-b) * (-b) = b * b := by rw [Int.neg_mul_neg]
        omega
      rw [hnorm]
      split
      · have hpair : (-b, a) = gaussMul 0 1 a b := by
          simp only [gaussMul]
          exact Prod.ext (by omega) (by omega)
        have hpow := gaussPow_mul 0 1 a b (k - 1)
        simp only [← hpair] at hpow
        exact hpow.symm
      · simp only [gaussMul]
        exact Prod.ext (by omega) (by omega)
    rw [h1, intRangeSumPair_swap]
    exact intRangeSumPair_neg n (fun b => intRangeSumPair n (fun a => F b a))
  rw [htheta]
  have hw := gaussPow_i_mod4 (k - 1)
  have hmod : (k - 1) % 4 < 4 := Nat.mod_lt (k - 1) (by decide)
  dsimp only [w] at hinv
  rw [hw] at hinv
  have hcases : (k - 1) % 4 = 1 ∨ (k - 1) % 4 = 2 ∨ (k - 1) % 4 = 3 := by omega
  rcases hcases with hr | hr | hr <;> (
    rw [hr] at hinv
    unfold gaussMul at hinv
    have h1 := congrArg Prod.fst hinv
    have h2 := congrArg Prod.snd hinv
    simp only at h1 h2
    omega)

/-! ## Section 4: Eisenstein Ring Z[omega] and theta3 -/

private theorem eisMul_comm (a b c d : Int) : eisMul a b c d = eisMul c d a b := by
  unfold eisMul
  apply Prod.ext
  · rw [Int.mul_comm a c, Int.mul_comm b d]
  · rw [Int.mul_comm a d, Int.mul_comm b c, Int.mul_comm b d]
    omega

private theorem eisMul_assoc (a b c d e f : Int) :
    let p := eisMul a b c d
    let q := eisMul c d e f
    eisMul p.1 p.2 e f = eisMul a b q.1 q.2 := by
  simp only [eisMul]
  apply Prod.ext
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have h1 : b * (c * f) = b * (f * c) := by rw [Int.mul_comm c f]
    have h2 : a * (d * f) = d * (a * f) := by
      rw [← Int.mul_assoc, Int.mul_comm a d, Int.mul_assoc]
    omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have h1 : b * (c * f) = b * (f * c) := by rw [Int.mul_comm c f]
    have h2 : a * (d * f) = d * (a * f) := by
      rw [← Int.mul_assoc, Int.mul_comm a d, Int.mul_assoc]
    omega

private theorem eisMul_pairAdd (u v : Int) (p q : Int × Int) :
    eisMul u v (pairAdd p q).1 (pairAdd p q).2 =
      pairAdd (eisMul u v p.1 p.2) (eisMul u v q.1 q.2) := by
  cases p; cases q
  simp only [eisMul, pairAdd, Int.mul_add]
  exact Prod.ext (by omega) (by omega)

private theorem eisMul_natSumPair (u v : Int) (n : Nat) (g : Nat → Int × Int) :
    let S := natSumPair n g
    eisMul u v S.1 S.2 = natSumPair n (fun j => eisMul u v (g j).1 (g j).2) := by
  induction n with
  | zero =>
    simp only [natSumPair, eisMul]
    exact Prod.ext (by omega) (by omega)
  | succ k ih =>
    simp only [natSumPair]
    rw [eisMul_pairAdd, ih]

private theorem eisMul_intRangeSumPair (u v : Int) (B : Nat) (g : Int → Int × Int) :
    let S := intRangeSumPair B g
    eisMul u v S.1 S.2 = intRangeSumPair B (fun x => eisMul u v (g x).1 (g x).2) := by
  unfold intRangeSumPair
  exact eisMul_natSumPair u v (2 * B + 1) (fun j => g ((j : Int) - (B : Int)))

private theorem eisPow_mul (a b c d : Int) (m : Nat) :
    let p := eisMul a b c d
    let pa := eisPow a b m
    let pc := eisPow c d m
    eisPow p.1 p.2 m = eisMul pa.1 pa.2 pc.1 pc.2 := by
  induction m with
  | zero =>
    simp only [eisPow, eisMul]
    exact Prod.ext (by omega) (by omega)
  | succ k ih =>
    simp only [eisPow]
    rw [ih]
    have h1 := eisMul_assoc (eisPow a b k).1 (eisPow a b k).2
      (eisPow c d k).1 (eisPow c d k).2 (eisMul a b c d).1 (eisMul a b c d).2
    have h2 := eisMul_assoc (eisPow c d k).1 (eisPow c d k).2 a b c d
    have h3 : eisMul (eisPow c d k).1 (eisPow c d k).2 a b =
        eisMul a b (eisPow c d k).1 (eisPow c d k).2 := eisMul_comm _ _ _ _
    have h4 := eisMul_assoc (eisPow a b k).1 (eisPow a b k).2 a b
      (eisMul (eisPow c d k).1 (eisPow c d k).2 c d).1
      (eisMul (eisPow c d k).1 (eisPow c d k).2 c d).2
    have h5 := eisMul_assoc a b (eisPow c d k).1 (eisPow c d k).2 c d
    rw [h1, ← h2, h3, h5, ← h4]

private theorem eisPow_add (a b : Int) (n1 n2 : Nat) :
    eisPow a b (n1 + n2) =
      eisMul (eisPow a b n1).1 (eisPow a b n1).2 (eisPow a b n2).1 (eisPow a b n2).2 := by
  induction n2 with
  | zero =>
    simp only [Nat.add_zero, eisPow, eisMul]
    exact Prod.ext (by omega) (by omega)
  | succ t iht =>
    have ha : n1 + (t + 1) = (n1 + t) + 1 := by omega
    rw [ha]
    simp only [eisPow]
    rw [iht, eisMul_assoc]

private theorem eisPow_w_mod6 (m : Nat) :
    eisPow 0 1 m =
      match m % 6 with
      | 0 => (1, 0)
      | 1 => (0, 1)
      | 2 => (-1, 1)
      | 3 => (-1, 0)
      | 4 => (0, -1)
      | _ => (1, -1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [eisPow]
    rw [ih]
    have hk : k % 6 < 6 := Nat.mod_lt k (by decide)
    have hmod : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
    rw [hmod]
    revert hk
    generalize k % 6 = r
    intro hr
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private theorem eisNorm_mod3_ne2 (a b : Int) : (a * a + a * b + b * b) % 3 ≠ 2 := by
  have ha := Int.mul_ediv_add_emod a 3
  have hb := Int.mul_ediv_add_emod b 3
  have ha1 : 0 ≤ a % 3 := Int.emod_nonneg a (by omega)
  have ha2 : a % 3 < 3 := Int.emod_lt_of_pos a (by omega)
  have hb1 : 0 ≤ b % 3 := Int.emod_nonneg b (by omega)
  have hb2 : b % 3 < 3 := Int.emod_lt_of_pos b (by omega)
  let qa := a / 3
  let ra := a % 3
  let qb := b / 3
  let rb := b % 3
  have hnorm : a * a + a * b + b * b =
      3 * (qa * (3 * qa) + 2 * (qa * ra) + qa * (3 * qb) + qa * rb + qb * ra +
           qb * (3 * qb) + 2 * (qb * rb)) +
      (ra * ra + ra * rb + rb * rb) := by
    have ha' : a = 3 * qa + ra := by omega
    have hb' : b = 3 * qb + rb := by omega
    rw [ha', hb']
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : ra * (3 * qa) = 3 * (qa * ra) := by
      rw [Int.mul_comm ra (3 * qa), Int.mul_assoc]
    have h2 : ra * (3 * qb) = 3 * (qb * ra) := by
      rw [Int.mul_comm ra (3 * qb), Int.mul_assoc]
    have h3 : rb * (3 * qb) = 3 * (qb * rb) := by
      rw [Int.mul_comm rb (3 * qb), Int.mul_assoc]
    omega
  rw [hnorm, Int.mul_add_emod_self_left]
  have hra : ra = 0 ∨ ra = 1 ∨ ra = 2 := by omega
  have hrb : rb = 0 ∨ rb = 1 ∨ rb = 2 := by omega
  rcases hra with h1 | h1 | h1 <;>
    rcases hrb with h2 | h2 | h2 <;>
    rw [h1, h2] <;> decide

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem eisNorm_bounds (n : Nat) (a b : Int)
    (h : a * a + a * b + b * b = (n : Int)) :
    -(n : Int) ≤ a ∧ a ≤ (n : Int) ∧ -(n : Int) ≤ b ∧ b ≤ (n : Int) := by
  have h1 : 0 ≤ (2 * a + b) * (2 * a + b) := sq_nonneg (2 * a + b)
  have h2 : 0 ≤ (a + 2 * b) * (a + 2 * b) := sq_nonneg (a + 2 * b)
  have hid1 : (2 * a + b) * (2 * a + b) + 3 * (b * b) = 4 * (a * a + a * b + b * b) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have ha2 : a * (2 * a) = 2 * (a * a) := by
      rw [Int.mul_comm a (2 * a), Int.mul_assoc]
    have h2ba : b * (2 * a) = 2 * (a * b) := by
      rw [Int.mul_comm b (2 * a), Int.mul_assoc]
    omega
  have hid2 : (a + 2 * b) * (a + 2 * b) + 3 * (a * a) = 4 * (a * a + a * b + b * b) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have hb2 : b * (2 * b) = 2 * (b * b) := by
      rw [Int.mul_comm b (2 * b), Int.mul_assoc]
    have h2ba : b * a = a * b := Int.mul_comm b a
    have hab2 : a * (2 * b) = 2 * (a * b) := by
      rw [Int.mul_comm a (2 * b), Int.mul_assoc, Int.mul_comm b a]
    omega
  have hb_sq : 3 * (b * b) ≤ 4 * (n : Int) := by omega
  have ha_sq : 3 * (a * a) ≤ 4 * (n : Int) := by omega
  have hbound : ∀ x : Int, 3 * (x * x) ≤ 4 * (n : Int) → -(n : Int) ≤ x ∧ x ≤ (n : Int) := by
    intro x hx
    constructor
    · by_cases hlt : x < -(n : Int)
      · exfalso
        have hpos : (n : Int) + 1 ≤ -x := by omega
        have hsq : ((n : Int) + 1) * ((n : Int) + 1) ≤ (-x) * (-x) :=
          Int.mul_le_mul hpos hpos (by omega) (by omega)
        rw [Int.neg_mul_neg] at hsq
        have hnn : 0 ≤ (n : Int) * (n : Int) := sq_nonneg (n : Int)
        have hexp : ((n : Int) + 1) * ((n : Int) + 1) = (n : Int) * (n : Int) + 2 * (n : Int) + 1 := by
          simp only [Int.add_mul, Int.mul_add]
          omega
        omega
      · omega
    · by_cases hgt : (n : Int) < x
      · exfalso
        have hpos : (n : Int) + 1 ≤ x := by omega
        have hsq : ((n : Int) + 1) * ((n : Int) + 1) ≤ x * x :=
          Int.mul_le_mul hpos hpos (by omega) (by omega)
        have hnn : 0 ≤ (n : Int) * (n : Int) := sq_nonneg (n : Int)
        have hexp : ((n : Int) + 1) * ((n : Int) + 1) = (n : Int) * (n : Int) + 2 * (n : Int) + 1 := by
          simp only [Int.add_mul, Int.mul_add]
          omega
        omega
      · omega
  exact ⟨(hbound a ha_sq).1, (hbound a ha_sq).2, (hbound b hb_sq).1, (hbound b hb_sq).2⟩

private theorem theta3_hasCMBy (k : Nat) : HasCMBy chi3 (theta3 k) := by
  refine ⟨by simp [theta3], ?_⟩
  intro n hchi
  have hmod : n % 3 = 2 := by
    unfold chi3 at hchi
    have hn : n % 3 < 3 := Nat.mod_lt n (by decide)
    revert hchi hn
    generalize n % 3 = r
    intro hchi hr
    match r with
    | 0 | 1 => simp at hchi
    | 2 => rfl
  have hn0 : n ≠ 0 := by omega
  unfold theta3
  simp only [hn0, ↓reduceIte, intRangeSum]
  apply natSum_eq_zero
  intro i _
  apply natSum_eq_zero
  intro j _
  split
  · rename_i heq
    exfalso
    have hne := eisNorm_mod3_ne2 ((i : Int) - (n : Int)) ((j : Int) - (n : Int))
    rw [heq] at hne
    have hm : ((n : Int)) % 3 = 2 := by omega
    exact hne hm
  · rfl

private theorem theta3_vanish_of_not_dvd6 (k n : Nat) (hnd : (k - 1) % 6 ≠ 0) :
    theta3 k n = 0 := by
  by_cases hn0 : n = 0
  · simp [theta3, hn0]
  let F : Int → Int → Int × Int := fun a b =>
    if a * a + a * b + b * b = (n : Int) then eisPow a b (k - 1) else (0, 0)
  let S : Int × Int := intRangeSumPair n (fun a => intRangeSumPair n (fun b => F a b))
  have htheta : theta3 k n = 2 * S.1 + S.2 := by
    unfold theta3
    simp only [hn0, ↓reduceIte]
    have hsum_tr : ∀ (m : Nat) (g : Nat → Int × Int),
        natSum m (fun j => 2 * (g j).1 + (g j).2) =
          2 * (natSumPair m g).1 + (natSumPair m g).2 := by
      intro m g
      induction m with
      | zero => rfl
      | succ r ih =>
        simp only [natSum, natSumPair, pairAdd]
        omega
    have hrange_tr : ∀ (B : Nat) (g : Int → Int × Int),
        intRangeSum B (fun x => 2 * (g x).1 + (g x).2) =
          2 * (intRangeSumPair B g).1 + (intRangeSumPair B g).2 := by
      intro B g
      unfold intRangeSum intRangeSumPair
      exact hsum_tr (2 * B + 1) (fun j => g ((j : Int) - (B : Int)))
    have hinner : ∀ a : Int,
        intRangeSum n (fun b =>
          if a * a + a * b + b * b = (n : Int) then
            let p := eisPow a b (k - 1); 2 * p.1 + p.2
          else 0) =
        2 * (intRangeSumPair n (fun b => F a b)).1 + (intRangeSumPair n (fun b => F a b)).2 := by
      intro a
      rw [← hrange_tr n (fun b => F a b)]
      congr 1
      funext b
      dsimp only [F]
      split <;> rfl
    simp only [hinner]
    exact hrange_tr n (fun a => intRangeSumPair n (fun b => F a b))
  let w := eisPow 0 1 (k - 1)
  have hnorm_rot : ∀ a b : Int,
      (-b) * (-b) + (-b) * (a + b) + (a + b) * (a + b) = a * a + a * b + b * b := by
    intro a b
    have h1 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
    have h2 : (-b) * (a + b) = -(b * a) + -(b * b) := by
      rw [Int.neg_mul, Int.mul_add, Int.neg_add]
    have h3 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
      simp only [Int.add_mul, Int.mul_add]
      omega
    have hba : b * a = a * b := Int.mul_comm b a
    omega
  have hinv : eisMul w.1 w.2 S.1 S.2 = S := by
    show eisMul w.1 w.2 S.1 S.2 = intRangeSumPair n (fun a => intRangeSumPair n (fun b => F a b))
    rw [eisMul_intRangeSumPair]
    have h1 :
        intRangeSumPair n (fun a =>
          eisMul w.1 w.2 (intRangeSumPair n (fun b => F a b)).1
            (intRangeSumPair n (fun b => F a b)).2) =
        intRangeSumPair n (fun a =>
          intRangeSumPair n (fun b => F (-b) (a + b))) := by
      apply intRangeSumPair_congr
      intro a _ _
      rw [eisMul_intRangeSumPair]
      apply intRangeSumPair_congr
      intro b _ _
      show eisMul w.1 w.2 (F a b).1 (F a b).2 = F (-b) (a + b)
      dsimp only [F]
      rw [hnorm_rot a b]
      split
      · have hpair : (-b, a + b) = eisMul 0 1 a b := by
          simp only [eisMul]
          exact Prod.ext (by omega) (by omega)
        have hpow := eisPow_mul 0 1 a b (k - 1)
        simp only [← hpair] at hpow
        exact hpow.symm
      · simp only [eisMul]
        exact Prod.ext (by omega) (by omega)
    rw [h1, intRangeSumPair_swap]
    have h2 :
        intRangeSumPair n (fun b => intRangeSumPair n (fun a => F (-b) (a + b))) =
        intRangeSumPair n (fun b => intRangeSumPair n (fun c => F (-b) c)) := by
      apply intRangeSumPair_congr
      intro b hb1 hb2
      have hpad :
          intRangeSumPair n (fun a => F (-b) (a + b)) =
          intRangeSumPair (2 * n) (fun a => F (-b) (a + b)) := by
        symm
        rw [intRangeSumPair_eq_interval]
        exact intIntervalSumPair_eq_range_of_support n (-(2 * n : Nat)) (2 * (2 * n) + 1)
          (fun a => F (-b) (a + b))
          (fun a ha => by
            dsimp only [F]
            split
            · rename_i heq
              rw [hnorm_rot a b] at heq
              have hbd := eisNorm_bounds n a b heq
              omega
            · rfl)
          (by omega) (by omega)
      rw [hpad]
      exact intRangeSumPair_shear n b (fun c => F (-b) c) hb1 hb2 (fun c hc => by
        dsimp only [F]
        split
        · rename_i heq
          have hbd := eisNorm_bounds n (-b) c heq
          omega
        · rfl)
    rw [h2]
    exact intRangeSumPair_neg n (fun b => intRangeSumPair n (fun c => F b c))
  rw [htheta]
  have hw := eisPow_w_mod6 (k - 1)
  have hmod : (k - 1) % 6 < 6 := Nat.mod_lt (k - 1) (by decide)
  dsimp only [w] at hinv
  rw [hw] at hinv
  have hcases : (k - 1) % 6 = 1 ∨ (k - 1) % 6 = 2 ∨ (k - 1) % 6 = 3 ∨
      (k - 1) % 6 = 4 ∨ (k - 1) % 6 = 5 := by omega
  rcases hcases with hr | hr | hr | hr | hr <;> (
    rw [hr] at hinv
    unfold eisMul at hinv
    have h1 := congrArg Prod.fst hinv
    have h2 := congrArg Prod.snd hinv
    simp only at h1 h2
    omega)

/-! ## Section 5: Leading Coefficients and Distinct-Field Linear Independence -/

private theorem gaussPow_unit_4m (a b : Int) (h4 : gaussPow a b 4 = (1, 0)) (m : Nat) :
    gaussPow a b (4 * m) = (1, 0) := by
  induction m with
  | zero => rfl
  | succ r ih =>
    have hstep : 4 * (r + 1) = 4 * r + 4 := by omega
    rw [hstep, gaussPow_add, ih, h4]
    rfl

private theorem eisPow_unit_6m (a b : Int) (h6 : eisPow a b 6 = (1, 0)) (m : Nat) :
    eisPow a b (6 * m) = (1, 0) := by
  induction m with
  | zero => rfl
  | succ r ih =>
    have hstep : 6 * (r + 1) = 6 * r + 6 := by omega
    rw [hstep, eisPow_add, ih, h6]
    rfl

private theorem theta4_one (m : Nat) : theta4 (4 * m + 1) 1 = 4 := by
  unfold theta4 intRangeSum
  simp only [Nat.add_sub_cancel, natSum]
  have h1 : gaussPow (-1) 0 (4 * m) = (1, 0) := gaussPow_unit_4m (-1) 0 rfl m
  have h2 : gaussPow 0 (-1) (4 * m) = (1, 0) := gaussPow_unit_4m 0 (-1) rfl m
  have h3 : gaussPow 0 1 (4 * m) = (1, 0) := gaussPow_unit_4m 0 1 rfl m
  have h4 : gaussPow 1 0 (4 * m) = (1, 0) := gaussPow_unit_4m 1 0 rfl m
  simp [h1, h2, h3, h4]

private theorem theta3_one (m : Nat) : theta3 (6 * m + 1) 1 = 12 := by
  unfold theta3 intRangeSum
  simp only [Nat.add_sub_cancel, natSum]
  have h1 : eisPow (-1) 0 (6 * m) = (1, 0) := eisPow_unit_6m (-1) 0 rfl m
  have h2 : eisPow (-1) 1 (6 * m) = (1, 0) := eisPow_unit_6m (-1) 1 rfl m
  have h3 : eisPow 0 (-1) (6 * m) = (1, 0) := eisPow_unit_6m 0 (-1) rfl m
  have h4 : eisPow 0 1 (6 * m) = (1, 0) := eisPow_unit_6m 0 1 rfl m
  have h5 : eisPow 1 (-1) (6 * m) = (1, 0) := eisPow_unit_6m 1 (-1) rfl m
  have h6 : eisPow 1 0 (6 * m) = (1, 0) := eisPow_unit_6m 1 0 rfl m
  simp [h1, h2, h3, h4, h5, h6]

private theorem gaussPow_scale_4m (a b c : Int) (h4 : gaussPow a b 4 = (c, 0)) (r : Nat) :
    gaussPow a b (4 * r) = (c ^ r, 0) := by
  induction r with
  | zero =>
    simp only [gaussPow, Int.pow_zero]
  | succ k ih =>
    have hstep : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [hstep, gaussPow_add, ih, h4]
    simp only [gaussMul, Int.pow_succ]
    exact Prod.ext (by omega) (by omega)

private theorem eisPow_scale_6m (a b c : Int) (h6 : eisPow a b 6 = (c, 0)) (r : Nat) :
    eisPow a b (6 * r) = (c ^ r, 0) := by
  induction r with
  | zero =>
    simp only [eisPow, Int.pow_zero]
  | succ k ih =>
    have hstep : 6 * (k + 1) = 6 * k + 6 := by omega
    rw [hstep, eisPow_add, ih, h6]
    simp only [eisMul, Int.pow_succ]
    exact Prod.ext (by omega) (by omega)

private theorem int_pow_ne_zero (c : Int) (hc : c ≠ 0) (r : Nat) : c ^ r ≠ 0 := by
  induction r with
  | zero =>
    simp only [Int.pow_zero]
    decide
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_ne_zero ih hc

private theorem theta4_two_ne_zero (m : Nat) : theta4 (12 * m + 1) 2 ≠ 0 := by
  have hval : theta4 (12 * m + 1) 2 = 4 * (-4 : Int) ^ (3 * m) := by
    have hk : 12 * m + 1 - 1 = 4 * (3 * m) := by omega
    unfold theta4 intRangeSum
    rw [hk]
    simp only [natSum]
    have h1 : gaussPow (-1) (-1) (4 * (3 * m)) = ((-4 : Int) ^ (3 * m), 0) :=
      gaussPow_scale_4m (-1) (-1) (-4) rfl (3 * m)
    have h2 : gaussPow (-1) 1 (4 * (3 * m)) = ((-4 : Int) ^ (3 * m), 0) :=
      gaussPow_scale_4m (-1) 1 (-4) rfl (3 * m)
    have h3 : gaussPow 1 (-1) (4 * (3 * m)) = ((-4 : Int) ^ (3 * m), 0) :=
      gaussPow_scale_4m 1 (-1) (-4) rfl (3 * m)
    have h4 : gaussPow 1 1 (4 * (3 * m)) = ((-4 : Int) ^ (3 * m), 0) :=
      gaussPow_scale_4m 1 1 (-4) rfl (3 * m)
    simp [h1, h2, h3, h4]
    omega
  rw [hval]
  exact Int.mul_ne_zero (by decide) (int_pow_ne_zero (-4) (by decide) (3 * m))

private theorem theta3_three_ne_zero (m : Nat) : theta3 (12 * m + 1) 3 ≠ 0 := by
  have hval : theta3 (12 * m + 1) 3 = 12 * (-27 : Int) ^ (2 * m) := by
    have hk : 12 * m + 1 - 1 = 6 * (2 * m) := by omega
    unfold theta3 intRangeSum
    rw [hk]
    simp only [natSum]
    have h1 : eisPow (-2) 1 (6 * (2 * m)) = ((-27 : Int) ^ (2 * m), 0) :=
      eisPow_scale_6m (-2) 1 (-27) rfl (2 * m)
    have h2 : eisPow (-1) (-1) (6 * (2 * m)) = ((-27 : Int) ^ (2 * m), 0) :=
      eisPow_scale_6m (-1) (-1) (-27) rfl (2 * m)
    have h3 : eisPow (-1) 2 (6 * (2 * m)) = ((-27 : Int) ^ (2 * m), 0) :=
      eisPow_scale_6m (-1) 2 (-27) rfl (2 * m)
    have h4 : eisPow 1 (-2) (6 * (2 * m)) = ((-27 : Int) ^ (2 * m), 0) :=
      eisPow_scale_6m 1 (-2) (-27) rfl (2 * m)
    have h5 : eisPow 1 1 (6 * (2 * m)) = ((-27 : Int) ^ (2 * m), 0) :=
      eisPow_scale_6m 1 1 (-27) rfl (2 * m)
    have h6 : eisPow 2 (-1) (6 * (2 * m)) = ((-27 : Int) ^ (2 * m), 0) :=
      eisPow_scale_6m 2 (-1) (-27) rfl (2 * m)
    simp [h1, h2, h3, h4, h5, h6]
    omega
  rw [hval]
  exact Int.mul_ne_zero (by decide) (int_pow_ne_zero (-27) (by decide) (2 * m))

private theorem distinct_field_linIndep (m : Nat) (c₁ c₂ : Int)
    (h : ∀ n : Nat, c₁ * theta4 (12 * m + 1) n + c₂ * theta3 (12 * m + 1) n = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h2 := h 2
  have ht3_2 : theta3 (12 * m + 1) 2 = 0 := (theta3_hasCMBy (12 * m + 1)).2 2 rfl
  rw [ht3_2] at h2
  have hc1_mul : c₁ * theta4 (12 * m + 1) 2 = 0 := by omega
  have hc1 : c₁ = 0 := by
    rcases Int.mul_eq_zero.mp hc1_mul with h0 | h0
    · exact h0
    · exact absurd h0 (theta4_two_ne_zero m)
  have h3 := h 3
  have ht4_3 : theta4 (12 * m + 1) 3 = 0 := (theta4_hasCMBy (12 * m + 1)).2 3 rfl
  rw [ht4_3] at h3
  have hc2_mul : c₂ * theta3 (12 * m + 1) 3 = 0 := by omega
  have hc2 : c₂ = 0 := by
    rcases Int.mul_eq_zero.mp hc2_mul with h0 | h0
    · exact h0
    · exact absurd h0 (theta3_three_ne_zero m)
  exact ⟨hc1, hc2⟩

/-! ## Section 6: Oldform Level-Raising and Dimension Lower Bound -/

private theorem oldformShift_hasCMBy (χ : QuadChar) (d : Nat) (f : QSeries)
    (hd : 0 < d) (hchi_d : χ.val d = 1) (hf : HasCMBy χ.val f) :
    HasCMBy χ.val (oldformShift d f) := by
  refine ⟨?_, ?_⟩
  · unfold oldformShift
    simp only [Nat.dvd_zero, ↓reduceIte, Nat.zero_div, hf.1]
  · intro n hchi_n
    unfold oldformShift
    split
    · rename_i hdvd
      rcases hdvd with ⟨q, hq⟩
      have hdiv : n / d = q := by
        rw [hq, Nat.mul_div_cancel_left q hd]
      rw [hdiv]
      have hchi_q : χ.val q = -1 := by
        have hmul := χ.val_mul d q
        rw [← hq, hchi_n, hchi_d] at hmul
        omega
      exact hf.2 q hchi_q
    · rfl

private theorem oldform_linIndep (r : Nat) (d : Fin r → Nat) (f : QSeries)
    (hpos : ∀ i : Fin r, 0 < d i)
    (hinc : ∀ i j : Fin r, i.val < j.val → d i < d j)
    (_hf0 : f 0 = 0) (hf1 : f 1 ≠ 0)
    (c : Fin r → Int)
    (hzero : ∀ n : Nat, linComb r c (fun i => oldformShift (d i) f) n = 0) :
    ∀ i : Fin r, c i = 0 := by
  have hprefix : ∀ m : Nat, ∀ k : Nat, k < m → (hk : k < r) → c ⟨k, hk⟩ = 0 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ t ih =>
      intro k hk hkr
      by_cases hlt : k < t
      · exact ih k hlt hkr
      · have hkt : k = t := by omega
        subst hkt
        have heval := hzero (d ⟨k, hkr⟩)
        unfold linComb at heval
        have hsingle := natSum_single_nonzero r k
          (fun i => if h : i < r then c ⟨i, h⟩ * oldformShift (d ⟨i, h⟩) f (d ⟨k, hkr⟩) else 0)
          hkr
          (fun j hj hne => by
            simp only [hj, ↓reduceDIte]
            by_cases hjk : j < k
            · rw [ih j hjk hj]; omega
            · have hkj : k < j := by omega
              have hdlt : d ⟨k, hkr⟩ < d ⟨j, hj⟩ := hinc ⟨k, hkr⟩ ⟨j, hj⟩ hkj
              have hndvd : ¬ (d ⟨j, hj⟩ ∣ d ⟨k, hkr⟩) := by
                intro hdvd
                have hle := Nat.le_of_dvd (hpos ⟨k, hkr⟩) hdvd
                omega
              unfold oldformShift
              simp only [hndvd, ↓reduceIte]
              omega)
        rw [hsingle] at heval
        simp only [hkr, ↓reduceDIte] at heval
        unfold oldformShift at heval
        have hdvd_self : d ⟨k, hkr⟩ ∣ d ⟨k, hkr⟩ := Nat.dvd_refl _
        have hdiv_self : d ⟨k, hkr⟩ / d ⟨k, hkr⟩ = 1 := Nat.div_self (hpos ⟨k, hkr⟩)
        simp only [hdvd_self, ↓reduceIte, hdiv_self] at heval
        rcases Int.mul_eq_zero.mp heval with h0 | h0
        · exact h0
        · exact absurd h0 hf1
  intro i
  exact hprefix r i.val i.isLt i.isLt

/-! ## Section 7: Exact Truncated Fourier-Support Dimension Counts -/

private theorem supp4_mod4 (n : Nat) : supp4 n = supp4 (n % 4) := by
  unfold supp4 chi4
  rw [Nat.mod_mod]

private theorem supp3_mod3 (n : Nat) : supp3 n = supp3 (n % 3) := by
  unfold supp3 chi3
  rw [Nat.mod_mod]

private theorem suppBoth_mod12 (n : Nat) : suppBoth n = suppBoth (n % 12) := by
  unfold suppBoth supp4 supp3 chi4 chi3
  have h4 : (n % 12) % 4 = n % 4 := by omega
  have h3 : (n % 12) % 3 = n % 3 := by omega
  rw [h4, h3]

private theorem countPred_supp4 (t : Nat) : countPred (4 * t) supp4 = 3 * t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hstep : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by omega
    rw [hstep]
    simp only [countPred]
    rw [ih]
    have h1 : supp4 (4 * k + 1) = true := by
      rw [supp4_mod4]; have hm : (4 * k + 1) % 4 = 1 := (by omega); rw [hm]; rfl
    have h2 : supp4 (4 * k + 1 + 1) = true := by
      rw [supp4_mod4]; have hm : (4 * k + 1 + 1) % 4 = 2 := (by omega); rw [hm]; rfl
    have h3 : supp4 (4 * k + 1 + 1 + 1) = false := by
      rw [supp4_mod4]; have hm : (4 * k + 1 + 1 + 1) % 4 = 3 := (by omega); rw [hm]; rfl
    have h4 : supp4 (4 * k + 1 + 1 + 1 + 1) = true := by
      rw [supp4_mod4]; have hm : (4 * k + 1 + 1 + 1 + 1) % 4 = 0 := (by omega); rw [hm]; rfl
    simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]
    omega

private theorem countPred_supp3 (t : Nat) : countPred (3 * t) supp3 = 2 * t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hstep : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [hstep]
    simp only [countPred]
    rw [ih]
    have h1 : supp3 (3 * k + 1) = true := by
      rw [supp3_mod3]; have hm : (3 * k + 1) % 3 = 1 := (by omega); rw [hm]; rfl
    have h2 : supp3 (3 * k + 1 + 1) = false := by
      rw [supp3_mod3]; have hm : (3 * k + 1 + 1) % 3 = 2 := (by omega); rw [hm]; rfl
    have h3 : supp3 (3 * k + 1 + 1 + 1) = true := by
      rw [supp3_mod3]; have hm : (3 * k + 1 + 1 + 1) % 3 = 0 := (by omega); rw [hm]; rfl
    simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
    omega

private theorem countPred_suppBoth (t : Nat) : countPred (12 * t) suppBoth = 6 * t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hstep : 12 * (k + 1) =
        (((((((((((12 * k + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by omega
    rw [hstep]
    simp only [countPred]
    rw [ih]
    have h1 : suppBoth (12 * k + 1) = true := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1) % 12 = 1 := (by omega); rw [hm]; rfl
    have h2 : suppBoth (12 * k + 1 + 1) = false := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1) % 12 = 2 := (by omega); rw [hm]; rfl
    have h3 : suppBoth (12 * k + 1 + 1 + 1) = false := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1) % 12 = 3 := (by omega); rw [hm]; rfl
    have h4 : suppBoth (12 * k + 1 + 1 + 1 + 1) = true := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1) % 12 = 4 := (by omega); rw [hm]; rfl
    have h5 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1) = false := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1) % 12 = 5 := (by omega); rw [hm]; rfl
    have h6 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1 + 1) = true := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1 + 1) % 12 = 6 := (by omega); rw [hm]; rfl
    have h7 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) = false := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 12 = 7 := (by omega); rw [hm]; rfl
    have h8 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = false := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 12 = 8 := (by omega); rw [hm]; rfl
    have h9 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = true := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 12 = 9 := (by omega); rw [hm]; rfl
    have h10 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = true := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 12 = 10 := (by omega); rw [hm]; rfl
    have h11 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = false := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 12 = 11 := (by omega); rw [hm]; rfl
    have h12 : suppBoth (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = true := by
      rw [suppBoth_mod12]; have hm : (12 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 12 = 0 := (by omega); rw [hm]; rfl
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte, Bool.false_eq_true]
    omega

end OMA.S_mo_186546

theorem OMA.solution : type_of% @OMA.S_mo_186546.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨OMA.S_mo_186546.chi4, rfl, OMA.S_mo_186546.chi4_mul, OMA.S_mo_186546.chi4_range⟩, rfl⟩
  · exact ⟨⟨OMA.S_mo_186546.chi3, rfl, OMA.S_mo_186546.chi3_mul, OMA.S_mo_186546.chi3_range⟩, rfl⟩
  · exact OMA.S_mo_186546.hasCMBy_iff_twist
  · exact OMA.S_mo_186546.hasCMBy_linComb2
  · exact fun k => ⟨OMA.S_mo_186546.theta4_hasCMBy k, OMA.S_mo_186546.theta3_hasCMBy k⟩
  · exact OMA.S_mo_186546.theta4_vanish_of_not_dvd4
  · exact OMA.S_mo_186546.theta3_vanish_of_not_dvd6
  · exact fun m => ⟨OMA.S_mo_186546.theta4_one m, OMA.S_mo_186546.theta3_one m⟩
  · exact OMA.S_mo_186546.distinct_field_linIndep
  · exact OMA.S_mo_186546.oldformShift_hasCMBy
  · exact OMA.S_mo_186546.oldform_linIndep
  · exact fun t =>
      ⟨OMA.S_mo_186546.countPred_supp4 t,
       OMA.S_mo_186546.countPred_supp3 t,
       OMA.S_mo_186546.countPred_suppBoth t⟩
