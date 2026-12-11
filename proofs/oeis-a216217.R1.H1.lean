import OMAReductions.R_oeis_a216217_R1

/-!
Proof of `oeis-a216217.R1.H1`: for `2 ≤ n ≤ 40`, `(¬ ∃ k ≥ 1, IsTwinPair n k) ↔ n = 5`.
For `n ∈ [2..40] \ {5}`, explicit witnesses `k` yield `M = (2^n - 2k) * 3^n` with `M - 1`
certified prime by single-prime (`3^n`) Morrison `N + 1` and `M + 1` certified prime by
single-prime (`3^n`) Pocklington `N - 1`. For `n = 5`, all `1 ≤ k ≤ 15` have explicit small factors.
-/

private lemma pow3_dvd_of_not_dvd_div3 {d M n : ℕ} (hdM : d ∣ M) (h3M : 3 ^ n ∣ M)
    (hnd : ¬ d ∣ M / 3) : 3 ^ n ∣ d := by
  obtain ⟨t, ht⟩ := hdM
  have h3t : ¬ 3 ∣ t := by
    intro ⟨s, hs⟩
    apply hnd
    refine ⟨s, ?_⟩
    have hM : M = 3 * (d * s) := by rw [ht, hs]; ring
    rw [hM, Nat.mul_div_right _ (by decide)]
  have hcop : Nat.Coprime (3 ^ n) t :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3t).pow_left n
  rw [ht] at h3M
  exact hcop.dvd_of_dvd_mul_right h3M

private structure QExt (q : ℕ) (D : ZMod q) where
  re : ZMod q
  im : ZMod q

private lemma QExt.mk_eq {q : ℕ} {D : ZMod q} {x y : QExt q D}
    (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance {q : ℕ} {D : ZMod q} : Zero (QExt q D) := ⟨⟨0, 0⟩⟩
private instance {q : ℕ} {D : ZMod q} : One (QExt q D) := ⟨⟨1, 0⟩⟩
private instance {q : ℕ} {D : ZMod q} : Add (QExt q D) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance {q : ℕ} {D : ZMod q} : Neg (QExt q D) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance {q : ℕ} {D : ZMod q} : Sub (QExt q D) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance {q : ℕ} {D : ZMod q} : Mul (QExt q D) :=
  ⟨fun x y => ⟨x.re * y.re + D * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance {q : ℕ} {D : ZMod q} : NatCast (QExt q D) := ⟨fun n => ⟨(n : ZMod q), 0⟩⟩
private instance {q : ℕ} {D : ZMod q} : IntCast (QExt q D) := ⟨fun n => ⟨(n : ZMod q), 0⟩⟩

@[simp] private lemma QExt.zero_re {q : ℕ} {D : ZMod q} : (0 : QExt q D).re = 0 := rfl
@[simp] private lemma QExt.zero_im {q : ℕ} {D : ZMod q} : (0 : QExt q D).im = 0 := rfl
@[simp] private lemma QExt.one_re {q : ℕ} {D : ZMod q} : (1 : QExt q D).re = 1 := rfl
@[simp] private lemma QExt.one_im {q : ℕ} {D : ZMod q} : (1 : QExt q D).im = 0 := rfl
@[simp] private lemma QExt.add_re {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma QExt.add_im {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma QExt.neg_re {q : ℕ} {D : ZMod q} (x : QExt q D) : (-x).re = -x.re := rfl
@[simp] private lemma QExt.neg_im {q : ℕ} {D : ZMod q} (x : QExt q D) : (-x).im = -x.im := rfl
@[simp] private lemma QExt.sub_re {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma QExt.sub_im {q : ℕ} {D : ZMod q} (x y : QExt q D) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma QExt.mul_re {q : ℕ} {D : ZMod q} (x y : QExt q D) :
    (x * y).re = x.re * y.re + D * x.im * y.im := rfl
@[simp] private lemma QExt.mul_im {q : ℕ} {D : ZMod q} (x y : QExt q D) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] private lemma QExt.natCast_re {q : ℕ} {D : ZMod q} (n : ℕ) : ((n : QExt q D)).re = (n : ZMod q) := rfl
@[simp] private lemma QExt.natCast_im {q : ℕ} {D : ZMod q} (n : ℕ) : ((n : QExt q D)).im = 0 := rfl
@[simp] private lemma QExt.intCast_re {q : ℕ} {D : ZMod q} (n : ℤ) : ((n : QExt q D)).re = (n : ZMod q) := rfl
@[simp] private lemma QExt.intCast_im {q : ℕ} {D : ZMod q} (n : ℤ) : ((n : QExt q D)).im = 0 := rfl

private instance {q : ℕ} {D : ZMod q} : CommRing (QExt q D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  zero_add := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  add_zero := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  add_comm := fun ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  neg_add_cancel := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  sub_eq_add_neg := fun ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  left_distrib := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  right_distrib := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  zero_mul := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_zero := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  one_mul := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_one := fun ⟨_, _⟩ => QExt.mk_eq (by simp) (by simp)
  mul_comm := fun ⟨_, _⟩ ⟨_, _⟩ => QExt.mk_eq (by simp; ring) (by simp; ring)
  natCast_zero := QExt.mk_eq (by simp) (by simp)
  natCast_succ := fun _ => QExt.mk_eq (by simp) (by simp)
  intCast_ofNat := fun _ => QExt.mk_eq (by simp) (by simp)
  intCast_negSucc := fun _ => QExt.mk_eq (by simp) (by simp)

private instance {q : ℕ} {D : ZMod q} : CharP (QExt q D) q where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : ZMod q) = 0 := by simpa using congrArg QExt.re h
      exact (ZMod.natCast_eq_zero_iff n q).mp hre
    · intro h
      exact QExt.mk_eq (by simp [(ZMod.natCast_eq_zero_iff n q).mpr h]) (by simp)

private lemma qext_re_pow {q : ℕ} {D : ZMod q} (x : ZMod q) :
    ∀ n : ℕ, (⟨x, 0⟩ : QExt q D) ^ n = ⟨x ^ n, 0⟩
  | 0 => QExt.mk_eq (by simp) (by simp)
  | n + 1 => by
    rw [pow_succ, qext_re_pow x n, pow_succ]
    exact QExt.mk_eq (by simp) (by simp)

private lemma qext_im_pow_two_mul {q : ℕ} {D : ZMod q} :
    ∀ k : ℕ, (⟨0, 1⟩ : QExt q D) ^ (2 * k) = ⟨D ^ k, 0⟩
  | 0 => QExt.mk_eq (by simp) (by simp)
  | k + 1 => by
    have hsq : (⟨0, 1⟩ : QExt q D) ^ 2 = ⟨D, 0⟩ := by
      rw [sq]; exact QExt.mk_eq (by simp) (by simp)
    rw [Nat.mul_succ, pow_add, qext_im_pow_two_mul k, hsq, pow_succ]
    exact QExt.mk_eq (by simp) (by simp)

private def qMulMod (D N : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % N, (x.1 * y.2 + x.2 * y.1) % N)

private def qPowBits (a D N e : ℕ) : ℕ × ℕ :=
  e.bits.foldr
    (fun b r =>
      let r2 := qMulMod D N r r
      if b then qMulMod D N r2 (a, 1) else r2)
    (1 % N, 0)

private def toQExt {q : ℕ} (D : ZMod q) (x : ℕ × ℕ) : QExt q D :=
  ⟨(x.1 : ZMod q), (x.2 : ZMod q)⟩

private lemma zmod_cast_mod {q N z : ℕ} (hqN : q ∣ N) : ((z % N : ℕ) : ZMod q) = (z : ZMod q) :=
  (ZMod.natCast_eq_natCast_iff (z % N) z q).mpr ((Nat.mod_modEq z N).of_dvd hqN)

private lemma toQExt_qMulMod {q D N : ℕ} (hqN : q ∣ N) (x y : ℕ × ℕ) :
    toQExt (D : ZMod q) (qMulMod D N x y) = toQExt (D : ZMod q) x * toQExt (D : ZMod q) y := by
  apply QExt.mk_eq
  · dsimp only [toQExt, qMulMod]; rw [zmod_cast_mod hqN]; push_cast; rfl
  · dsimp only [toQExt, qMulMod]; rw [zmod_cast_mod hqN]; push_cast; rfl

private lemma qPowBits_spec {q a D N : ℕ} (hqN : q ∣ N) (e : ℕ) :
    toQExt (D : ZMod q) (qPowBits a D N e) = (⟨(a : ZMod q), 1⟩ : QExt q (D : ZMod q)) ^ e := by
  unfold qPowBits
  induction e using Nat.binaryRec' with
  | zero =>
    have h0 : Nat.bits 0 = [] := by simp
    rw [h0, List.foldr_nil, pow_zero]
    apply QExt.mk_eq
    · simp [toQExt, zmod_cast_mod hqN]
    · simp [toQExt]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.foldr_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toQExt_qMulMod hqN, ih]
      simp only [Nat.bit_false, two_mul, pow_add]
    · simp only [↓reduceIte]
      rw [toQExt_qMulMod hqN, toQExt_qMulMod hqN, ih]
      have hbase : toQExt (D : ZMod q) (a, 1) = ⟨(a : ZMod q), 1⟩ := by
        apply QExt.mk_eq <;> simp [toQExt]
      rw [hbase]
      simp only [Nat.bit_true, two_mul, pow_succ, pow_add]

private def checkMorrison3 (N n a : ℕ) : Bool :=
  let D := a * a - 1
  let F := 3 ^ n
  3 ≤ N && N % 2 == 1 && 2 ≤ a &&
  Nat.gcd D N == 1 &&
  (N + 1) % F == 0 &&
  N < F * F &&
  (let p1 := qPowBits a D N (N + 1); p1.1 == 1 && p1.2 == 0) &&
  (let pr := qPowBits a D N ((N + 1) / 3);
    Nat.gcd (pr.1 + N - 1) N == 1 || Nat.gcd pr.2 N == 1)

private lemma prime_of_checkMorrison3 {N n a : ℕ}
    (hc : checkMorrison3 N n a = true) : N.Prime := by
  simp only [checkMorrison3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hN3, hNodd⟩, ha2⟩, hgcdD⟩, hFdiv⟩, hNF⟩, ⟨hp1_1, hp1_2⟩⟩, hsub⟩
  set D := a * a - 1
  set q := N.minFac
  have hqPrime : q.Prime := Nat.minFac_prime (by omega)
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hqOdd : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by
      intro h2; rw [h2] at hqN; have : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hqN; omega
    have := hqPrime.eq_two_or_odd; omega
  have : Fact q.Prime := ⟨hqPrime⟩
  have hD_cast : (D : ZMod q) = (a : ZMod q) ^ 2 - 1 := by
    have h1 : D + 1 = a * a := by
      dsimp only [D]; have : 1 ≤ a * a := by nlinarith
      omega
    have h2 : ((D + 1 : ℕ) : ZMod q) = ((a * a : ℕ) : ZMod q) := by rw [h1]
    push_cast at h2; linear_combination h2
  have hD_ne0 : (D : ZMod q) ≠ 0 := by
    intro h0
    have hqD : q ∣ D := (ZMod.natCast_eq_zero_iff D q).mp h0
    have hqg : q ∣ Nat.gcd D N := Nat.dvd_gcd hqD hqN
    rw [hgcdD] at hqg; exact hqPrime.not_dvd_one hqg
  set α : QExt q (D : ZMod q) := ⟨(a : ZMod q), 1⟩
  set β : QExt q (D : ZMod q) := ⟨(a : ZMod q), -1⟩
  have hαβ : α * β = 1 := by
    apply QExt.mk_eq
    · change (a : ZMod q) * (a : ZMod q) + (D : ZMod q) * 1 * (-1) = 1
      rw [hD_cast]; ring
    · change (a : ZMod q) * (-1) + 1 * (a : ZMod q) = 0; ring
  let u : (QExt q (D : ZMod q))ˣ := ⟨α, β, hαβ, by rw [mul_comm]; exact hαβ⟩
  have hα_frob : α ^ q = ⟨(a : ZMod q), (D : ZMod q) ^ ((q - 1) / 2)⟩ := by
    have hsplit : α = ⟨(a : ZMod q), 0⟩ + ⟨0, 1⟩ :=
      QExt.mk_eq (by change (a : ZMod q) = (a : ZMod q) + 0; ring) (by change (1 : ZMod q) = 0 + 1; ring)
    rw [hsplit, add_pow_char, qext_re_pow, ZMod.pow_card]
    have hqeq : q = 2 * ((q - 1) / 2) + 1 := by omega
    have hpowi : (⟨0, 1⟩ : QExt q (D : ZMod q)) ^ q = ⟨0, (D : ZMod q) ^ ((q - 1) / 2)⟩ := by
      rw [show (⟨0, 1⟩ : QExt q (D : ZMod q)) ^ q = (⟨0, 1⟩ : QExt q (D : ZMod q)) ^ (2 * ((q - 1) / 2) + 1) from congrArg (HPow.hPow _) hqeq]
      rw [pow_succ, qext_im_pow_two_mul]
      exact QExt.mk_eq
        (by change (D : ZMod q) ^ ((q - 1) / 2) * 0 + (D : ZMod q) * 0 * 1 = 0; ring)
        (by change (D : ZMod q) ^ ((q - 1) / 2) * 1 + 0 * 0 = (D : ZMod q) ^ ((q - 1) / 2); ring)
    rw [hpowi]
    exact QExt.mk_eq
      (by change (a : ZMod q) + 0 = (a : ZMod q); ring)
      (by change 0 + (D : ZMod q) ^ ((q - 1) / 2) = (D : ZMod q) ^ ((q - 1) / 2); ring)
  have hD_sq : ((D : ZMod q) ^ ((q - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (q - 1) / 2 * 2 = q - 1 := by omega
    rw [h2]; exact ZMod.pow_card_sub_one_eq_one hD_ne0
  have hu_pow_pm : u ^ (q - 1) = 1 ∨ u ^ (q + 1) = 1 := by
    rcases sq_eq_one_iff.mp hD_sq with hpos | hneg
    · left
      have hαq : α ^ q = α := by rw [hα_frob, hpos]
      have h1 : α ^ (q - 1) * α = α := by rw [← pow_succ, Nat.sub_add_cancel hqPrime.one_le, hαq]
      have h2 : α ^ (q - 1) = 1 := by
        calc α ^ (q - 1) = α ^ (q - 1) * (α * β) := by rw [hαβ, mul_one]
          _ = (α ^ (q - 1) * α) * β := by ring
          _ = α * β := by rw [h1]
          _ = 1 := hαβ
      exact Units.ext (by simpa [u] using h2)
    · right
      have hαq : α ^ q = β := by rw [hα_frob, hneg]
      have h2 : α ^ (q + 1) = 1 := by rw [pow_succ, hαq, mul_comm, hαβ]
      exact Units.ext (by simpa [u] using h2)
  have hu_Np1 : u ^ (N + 1) = 1 := by
    apply Units.ext
    change α ^ (N + 1) = 1
    rw [← qPowBits_spec hqN (N + 1)]
    apply QExt.mk_eq
    · change ((qPowBits a D N (N + 1)).1 : ZMod q) = 1; rw [hp1_1]; simp
    · change ((qPowBits a D N (N + 1)).2 : ZMod q) = 0; rw [hp1_2]; simp
  set d := orderOf u
  have hd_dvd : d ∣ N + 1 := orderOf_dvd_of_pow_eq_one hu_Np1
  have hnd : ¬ d ∣ (N + 1) / 3 := by
    intro hdiv
    have hu_sub : u ^ ((N + 1) / 3) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
    have hα_sub : toQExt (D : ZMod q) (qPowBits a D N ((N + 1) / 3)) = 1 := by
      rw [qPowBits_spec hqN]; simpa [u] using congrArg Units.val hu_sub
    have hre1 : ((qPowBits a D N ((N + 1) / 3)).1 : ZMod q) = 1 := congrArg QExt.re hα_sub
    have him0 : ((qPowBits a D N ((N + 1) / 3)).2 : ZMod q) = 0 := congrArg QExt.im hα_sub
    have hq_dvd_re : q ∣ (qPowBits a D N ((N + 1) / 3)).1 + N - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hge1 : 1 ≤ (qPowBits a D N ((N + 1) / 3)).1 + N := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, hre1, (ZMod.natCast_eq_zero_iff N q).mpr hqN]; ring
    have hq_dvd_im : q ∣ (qPowBits a D N ((N + 1) / 3)).2 := (ZMod.natCast_eq_zero_iff _ _).mp him0
    rcases hsub with hg1 | hg2
    · have hqg : q ∣ Nat.gcd ((qPowBits a D N ((N + 1) / 3)).1 + N - 1) N := Nat.dvd_gcd hq_dvd_re hqN
      rw [hg1] at hqg; exact hqPrime.not_dvd_one hqg
    · have hqg : q ∣ Nat.gcd (qPowBits a D N ((N + 1) / 3)).2 N := Nat.dvd_gcd hq_dvd_im hqN
      rw [hg2] at hqg; exact hqPrime.not_dvd_one hqg
  have h3d : 3 ^ n ∣ d := pow3_dvd_of_not_dvd_div3 hd_dvd (Nat.dvd_of_mod_eq_zero hFdiv) hnd
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N + 1, by omega, hu_Np1⟩)
  have h3_le_d : 3 ^ n ≤ d := Nat.le_of_dvd hd_pos h3d
  have hd_le : d ≤ q + 1 := by
    rcases hu_pow_pm with h1 | h2
    · have hle := Nat.le_of_dvd (by have := hqPrime.two_le; omega) (orderOf_dvd_of_pow_eq_one h1); omega
    · exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)
  have h3odd : 3 ^ n % 2 = 1 := by
    have : Odd (3 ^ n) := Odd.pow (by decide)
    exact Nat.odd_iff.mp this
  have hq_ge : 3 ^ n ≤ q := by omega
  by_contra hcomp
  have hsq : q * q ≤ N := by
    have h1 := Nat.minFac_sq_le_self (by omega) hcomp
    simpa [sq] using h1
  have : 3 ^ n * 3 ^ n ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
  omega

private def powModBits (a m e : ℕ) : ℕ :=
  e.bits.foldr (fun b r => if b then (r * r * a) % m else (r * r) % m) (1 % m)

private lemma powModBits_eq (a m e : ℕ) : powModBits a m e = a ^ e % m := by
  unfold powModBits
  induction e using Nat.binaryRec' with
  | zero => simp
  | bit b e h ih =>
    rw [Nat.bits_append_bit e b h, List.foldr_cons, ih]
    cases b <;> simp [Nat.bit, two_mul, pow_add, pow_succ, Nat.mul_mod]

private def checkPocklington3 (N n g : ℕ) : Bool :=
  let F := 3 ^ n
  3 ≤ N &&
  (N - 1) % F == 0 &&
  N < F * F &&
  powModBits g N (N - 1) == 1 &&
  Nat.gcd (powModBits g N ((N - 1) / 3) + N - 1) N == 1

private lemma prime_of_checkPocklington3 {N n g : ℕ}
    (hc : checkPocklington3 N n g = true) : N.Prime := by
  simp only [checkPocklington3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨hN3, hFdiv⟩, hNF⟩, hpow1⟩, hgcd⟩
  set q := N.minFac
  have hqPrime : q.Prime := Nat.minFac_prime (by omega)
  have hqN : q ∣ N := Nat.minFac_dvd N
  have : Fact q.Prime := ⟨hqPrime⟩
  have hpowN : g ^ (N - 1) % N = 1 := (powModBits_eq _ _ _).symm.trans hpow1
  have hgq_pow : (g : ZMod q) ^ (N - 1) = 1 := by
    have hmodN : g ^ (N - 1) ≡ 1 [MOD N] := by
      change g ^ (N - 1) % N = 1 % N
      rw [hpowN, Nat.mod_eq_of_lt (by omega)]
    have hmodq : g ^ (N - 1) ≡ 1 [MOD q] := hmodN.of_dvd hqN
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodq
  have hg_ne0 : (g : ZMod q) ≠ 0 := by
    intro h0
    have h1 : ((0 : ZMod q) ^ (N - 1)) = 1 := by rwa [h0] at hgq_pow
    rw [zero_pow (by omega)] at h1
    exact zero_ne_one h1
  set d := orderOf (g : ZMod q)
  have hd_dvd : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hgq_pow
  have hnd : ¬ d ∣ (N - 1) / 3 := by
    intro hdiv
    have hsub : (g : ZMod q) ^ ((N - 1) / 3) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
    have hcast : ((powModBits g N ((N - 1) / 3) : ℕ) : ZMod q) = 1 := by
      rw [powModBits_eq, zmod_cast_mod hqN]; push_cast; exact hsub
    have hq_dvd_sub : q ∣ powModBits g N ((N - 1) / 3) + N - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hge1 : 1 ≤ powModBits g N ((N - 1) / 3) + N := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, hcast, (ZMod.natCast_eq_zero_iff N q).mpr hqN]; ring
    have hqg : q ∣ Nat.gcd (powModBits g N ((N - 1) / 3) + N - 1) N := Nat.dvd_gcd hq_dvd_sub hqN
    rw [hgcd] at hqg; exact hqPrime.not_dvd_one hqg
  have h3d : 3 ^ n ∣ d := pow3_dvd_of_not_dvd_div3 hd_dvd (Nat.dvd_of_mod_eq_zero hFdiv) hnd
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, by omega, hgq_pow⟩)
  have h3_le_d : 3 ^ n ≤ d := Nat.le_of_dvd hd_pos h3d
  have hd_le : d ≤ q - 1 :=
    Nat.le_of_dvd (by have := hqPrime.two_le; omega)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hg_ne0))
  have hq_ge : 3 ^ n ≤ q := by omega
  by_contra hcomp
  have hsq : q * q ≤ N := by
    have h1 := Nat.minFac_sq_le_self (by omega) hcomp
    simpa [sq] using h1
  have : 3 ^ n * 3 ^ n ≤ q * q := Nat.mul_le_mul hq_ge hq_ge
  omega

private def checkRow (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let n := t.1; let k := t.2.1; let a := t.2.2.1; let g := t.2.2.2
  1 ≤ k &&
  checkMorrison3 (6 ^ n - 2 * k * 3 ^ n - 1) n a &&
  checkPocklington3 (6 ^ n - 2 * k * 3 ^ n + 1) n g

private def blk0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2, 1, 2, 2),
  (3, 2, 3, 3),
  (4, 3, 2, 3),
  (6, 3, 4, 2),
  (7, 11, 2, 3),
  (8, 33, 2, 2),
  (9, 9, 2, 2),
  (10, 26, 3, 5)
]
private lemma blk0_ok : blk0.all checkRow = true := by decide +kernel

private def blk1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (11, 6, 3, 7),
  (12, 34, 3, 3),
  (13, 138, 4, 3),
  (14, 51, 2, 2),
  (15, 19, 3, 2),
  (16, 33, 3, 2),
  (17, 246, 3, 2),
  (18, 66, 3, 2)
]
private lemma blk1_ok : blk1.all checkRow = true := by decide +kernel

private def blk2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (19, 31, 2, 2),
  (20, 167, 2, 2),
  (21, 73, 2, 2),
  (22, 13, 2, 2),
  (23, 716, 12, 3),
  (24, 138, 5, 2),
  (25, 148, 11, 3),
  (26, 138, 3, 2)
]
private lemma blk2_ok : blk2.all checkRow = true := by decide +kernel

private def blk3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (27, 339, 3, 2),
  (28, 447, 2, 2),
  (29, 41, 2, 5),
  (30, 131, 2, 2),
  (31, 41, 4, 3),
  (32, 9, 3, 2),
  (33, 178, 3, 2),
  (34, 778, 5, 2)
]
private lemma blk3_ok : blk3.all checkRow = true := by decide +kernel

private def blk4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (35, 337, 2, 2),
  (36, 543, 2, 3),
  (37, 2154, 3, 2),
  (38, 213, 2, 2),
  (39, 1216, 6, 2),
  (40, 454, 3, 5)
]
private lemma blk4_ok : blk4.all checkRow = true := by decide +kernel


private def allRows : List (ℕ × ℕ × ℕ × ℕ) := blk0 ++ blk1 ++ blk2 ++ blk3 ++ blk4

private lemma allRows_ok : allRows.all checkRow = true := by
  simp only [allRows, List.all_append, blk0_ok, blk1_ok, blk2_ok, blk3_ok, blk4_ok, Bool.and_self]

private lemma cover_rows : ∀ n : ℕ, 2 ≤ n → n ≤ 40 → n ≠ 5 →
    ∃ t ∈ allRows, t.1 = n := by
  have hcov : (List.range 39).all (fun i =>
      let n := i + 2
      (n == 5) || allRows.any (fun t => t.1 == n)) = true := by decide +kernel
  intro n h1 h2 hne5
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
  have h := hcov (n - 2) (List.mem_range.mpr (by omega))
  have hne : n - 2 + 2 ≠ 5 := by omega
  rcases h with h5 | ⟨t, ht, htn⟩
  · exact absurd h5 hne
  · exact ⟨t, ht, by omega⟩

private def n5Certs : List (ℕ × Bool × ℕ) := [(1, false, 37), (2, true, 5), (3, true, 71), (4, false, 7), (5, false, 5), (6, false, 43), (7, true, 5), (8, false, 13), (9, false, 19), (10, false, 5), (11, false, 7), (12, false, 29), (13, false, 31), (14, true, 7), (15, false, 5)]

private def checkN5Cert (c : ℕ × Bool × ℕ) : Bool :=
  let k := c.1; let isR := c.2.1; let d := c.2.2
  let v := if isR then 6 ^ 5 - 2 * k * 3 ^ 5 + 1 else 6 ^ 5 - 2 * k * 3 ^ 5 - 1
  2 ≤ d && d < v && v % d == 0

private lemma n5_no_twin : ¬ ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a216217.IsTwinPair 5 k := by
  have hc : n5Certs.all checkN5Cert = true := by decide +kernel
  have hcov : (List.range 15).all (fun i => n5Certs.any (fun c => c.1 == i + 1)) = true := by decide +kernel
  rintro ⟨k, hk1, hp1, hp2⟩
  by_cases hk15 : k ≤ 15
  · simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcov
    obtain ⟨c, hcmem, hck⟩ := hcov (k - 1) (List.mem_range.mpr (by omega))
    have hck' : c.1 = k := by omega
    have hcc := List.all_eq_true.mp hc c hcmem
    simp only [checkN5Cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcc
    rcases hcc with ⟨⟨hd2, hdlt⟩, hdmod⟩
    rw [hck'] at hdlt hdmod
    cases hR : c.2.1
    · rw [hR] at hdlt hdmod
      simp only [Bool.false_eq_true, ↓reduceIte] at hdlt hdmod
      rcases hp1.eq_one_or_self_of_dvd c.2.2 (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h2 <;> omega
    · rw [hR] at hdlt hdmod
      simp only [↓reduceIte] at hdlt hdmod
      rcases hp2.eq_one_or_self_of_dvd c.2.2 (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h2 <;> omega
  · have hzero : 6 ^ 5 - 2 * k * 3 ^ 5 - 1 = 0 := by omega
    rw [hzero] at hp1
    exact Nat.not_prime_zero hp1

theorem OMA.solution : OMA.R_oeis_a216217_R1.H1 := by
  intro n h1 h2
  by_cases h5 : n = 5
  · subst h5
    exact ⟨fun _ => rfl, fun _ => n5_no_twin⟩
  · obtain ⟨t, ht, htn⟩ := cover_rows n h1 h2 h5
    have hok := List.all_eq_true.mp allRows_ok t ht
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hk1, hm⟩, hp⟩
    rw [htn] at hm hp
    have hex : ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a216217.IsTwinPair n k :=
      ⟨t.2.1, hk1, prime_of_checkMorrison3 hm, prime_of_checkPocklington3 hp⟩
    exact ⟨fun hnot => absurd hex hnot, fun heq => absurd heq h5⟩
