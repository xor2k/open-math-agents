import OMAStatements.S_mo_265546
import Mathlib

open OMA.S_mo_265546

namespace CobhamProof

private theorem bit_pos (n : Nat) (h : 0 < n) :
    bitLen n = bitLen (n / 2) + 1 := by
  cases n with
  | zero => omega
  | succ n => rw [bitLen]

private theorem bit_lt (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [bitLen]
    · rw [bit_pos n (by omega), pow_succ]
      have h := ih (n / 2) (by omega)
      omega

private theorem bit_mono (m n : Nat) (h : m ≤ n) : bitLen m ≤ bitLen n := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hm : m = 0
    · simp [hm, bitLen]
    · rw [bit_pos m (by omega), bit_pos n (by omega)]
      exact Nat.add_le_add_right (ih (n / 2) (by omega) (m / 2) (by omega)) 1

private theorem bit_s1 (n : Nat) : bitLen (2 * n + 1) = bitLen n + 1 := by
  rw [bit_pos _ (by omega), show (2 * n + 1) / 2 = n by omega]

private theorem bit_pow (n : Nat) : bitLen (2 ^ n) = n + 1 := by
  induction n with
  | zero =>
    change bitLen 1 = 1
    simp [bitLen]
  | succ n ih =>
    rw [pow_succ, bit_pos _ (by positivity), show (2 ^ n * 2) / 2 = 2 ^ n by omega, ih]

private theorem bit_smash (x y : Nat) :
    bitLen (smashHF x y) = bitLen x * bitLen y + 1 :=
  bit_pow _

private theorem tuple_le {k : Nat} (v : Fin k → Nat) (i : Fin k) :
    v i ≤ maxNatTuple v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [maxNatTuple]
    by_cases h : i.val < k
    · exact le_trans (ih (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, h⟩)
        (Nat.le_max_left ..)
    · have he : i = ⟨k, Nat.lt_succ_self k⟩ :=
        Fin.ext (by change i.val = k; have := i.isLt; omega)
      rw [he]
      exact Nat.le_max_right ..

private theorem tuple_max {k : Nat} (v : Fin k → Nat) (b : Nat)
    (h : ∀ i, v i ≤ b) : maxNatTuple v ≤ b := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [maxNatTuple]
    exact max_le (ih _ (fun i => h _)) (h _)

private theorem tuple_sum {k : Nat} (v : Fin k → Nat) (b : Nat)
    (h : ∀ i, v i ≤ b) : sumNatTuple v ≤ k * b := by
  induction k with
  | zero => simp [sumNatTuple]
  | succ k ih =>
    rw [sumNatTuple, Nat.succ_mul]
    exact Nat.add_le_add (ih _ (fun i => h _)) (h _)

private theorem tuple_bits {k : Nat} (v : Fin k → Nat) (b : Nat) (hb : 1 ≤ b)
    (h : ∀ i, bitLen (v i) + 1 ≤ b) : maxBitLen v + 1 ≤ b := by
  have hh : maxBitLen v ≤ b - 1 :=
    tuple_max _ _ (fun i => by have := h i; omega)
  omega

private theorem grow {n c a b : Nat} (hn : 1 ≤ n) (h : a ≤ b) :
    c * n ^ a ≤ c * n ^ b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn h)

private theorem power_bound {x c n d e : Nat} (h : x ≤ c * n ^ d) :
    x ^ e ≤ c ^ e * n ^ (d * e) := by
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h _

private theorem power_one (n d : Nat) (hn : 1 ≤ n) : 1 ≤ n ^ d := by
  simpa using Nat.pow_le_pow_left hn d

private theorem product_bound {x y a b n d e : Nat}
    (hx : x ≤ a * n ^ d) (hy : y ≤ b * n ^ e) :
    x * y ≤ (a * b) * n ^ (d + e) := by
  rw [pow_add]
  simpa only [mul_mul_mul_comm] using Nat.mul_le_mul hx hy

private theorem add_bound {x y a b p : Nat}
    (hx : x ≤ a * p) (hy : y ≤ b * p) :
    x + y ≤ (a + b) * p := by
  rw [add_mul]
  exact Nat.add_le_add hx hy

private def Good {k : Nat} (f : Cobham k) (c : Nat) : Prop :=
  ∀ v, bitLen (evalCobham f v) + 1 ≤ c * (maxBitLen v + 1) ^ lenDeg f ∧
    cobhamTime f v ≤ c * (maxBitLen v + 1) ^ timeDeg f

private theorem good_mono {k : Nat} {f : Cobham k} {a b : Nat}
    (h : Good f a) (hab : a ≤ b) : Good f b :=
  fun v => ⟨(h v).1.trans (Nat.mul_le_mul_right _ hab),
    (h v).2.trans (Nat.mul_le_mul_right _ hab)⟩

private theorem good_family {k m : Nat} (hs : Fin m → Cobham k)
    (ih : ∀ i, ∃ c, Good (hs i) c) : ∃ c, 1 ≤ c ∧ ∀ i, Good (hs i) c := by
  classical
  choose cs hcs using ih
  exact ⟨maxNatTuple cs + 1, by omega, fun i =>
    good_mono (hcs i) ((tuple_le cs i).trans (Nat.le_succ _))⟩

private def bdArgs {k : Nat} (u : Fin k → Nat) (z : Nat) : Fin (k + 1) → Nat :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else z

private def stepArgs {k : Nat} (u : Fin k → Nat) (z p : Nat) : Fin (k + 2) → Nat :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else if i.val = k then z else p

private theorem good_brn {k : Nat} (base : Cobham k) (s t : Cobham (k + 2))
    (q : Cobham (k + 1)) {a b c e : Nat}
    (ha : Good base a) (hb : Good s b) (hc : Good t c) (he : Good q e) :
    ∃ B, Good (Cobham.brn base s t q) B := by
  let L := max (lenDeg base) (lenDeg q)
  let D := max 1 L
  let E := max (timeDeg q) (max (lenDeg q) (D * max (timeDeg s) (timeDeg t)))
  let T := max (timeDeg base) (E + 1)
  let A := a + e + 1
  let K := b * A ^ timeDeg s + c * A ^ timeDeg t + e + e + 1
  refine ⟨a + K + e, ?_⟩
  intro v
  let N := maxBitLen v + 1
  let u : Fin k → Nat := fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let y := v ⟨k, Nat.lt_succ_self k⟩
  let out := evalBrnRec (evalCobham base) (evalCobham s) (evalCobham t) (evalCobham q) u
  let cost := evalBrnTime (evalCobham base) (evalCobham s) (evalCobham t) (evalCobham q)
    (cobhamTime base) (cobhamTime s) (cobhamTime t) (cobhamTime q) u
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hu : ∀ i, bitLen (u i) + 1 ≤ N :=
    fun i => Nat.add_le_add_right (tuple_le (fun j => bitLen (v j)) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) 1
  have hy : bitLen y + 1 ≤ N :=
    Nat.add_le_add_right (tuple_le (fun j => bitLen (v j)) ⟨k, Nat.lt_succ_self k⟩) 1
  have hbase := tuple_bits u N hn hu
  have hbd (z : Nat) (hz : bitLen z + 1 ≤ N) : maxBitLen (bdArgs u z) + 1 ≤ N := by
    apply tuple_bits _ _ hn
    intro i
    unfold bdArgs
    split
    · exact hu _
    · exact hz
  have out_le (z : Nat) (hz : bitLen z + 1 ≤ N) :
      bitLen (out z) + 1 ≤ (a + e) * N ^ L := by
    cases z with
    | zero =>
      have h := (ha u).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      have hh := h.trans (grow hn (Nat.le_max_left (lenDeg base) (lenDeg q)))
      simpa only [out, evalBrnRec] using
        hh.trans (Nat.mul_le_mul_right (N ^ L) (by omega : a ≤ a + e))
    | succ z =>
      have h := (he (bdArgs u (z + 1))).1.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hbd _ hz) _))
      have hh := h.trans (grow hn (Nat.le_max_right (lenDeg base) (lenDeg q)))
      unfold out
      rw [evalBrnRec]
      exact (Nat.add_le_add_right (bit_mono _ _ (Nat.min_le_right ..)) 1).trans
        (hh.trans (Nat.mul_le_mul_right (N ^ L) (by omega : e ≤ a + e)))
  have hN : N ≤ A * N ^ D := by
    have h := grow (c := 1) hn (Nat.le_max_left 1 L)
    simp only [one_mul, pow_one] at h
    have hA : 1 ≤ A := by dsimp [A]; omega
    exact h.trans (by simpa using Nat.mul_le_mul_right (N ^ D) hA)
  have hstep (z : Nat) (hz : bitLen z + 1 ≤ N) (hp : bitLen (out (z / 2)) + 1 ≤ N ^ D * A) :
      maxBitLen (stepArgs u z (out (z / 2))) + 1 ≤ A * N ^ D := by
    apply tuple_bits _ _ (hn.trans hN)
    intro i
    unfold stepArgs
    split
    · exact (hu _).trans hN
    · split
      · exact hz.trans hN
      · simpa only [Nat.mul_comm] using hp
  have hcost (z : Nat) (hz : bitLen z + 1 ≤ N) :
      cost z ≤ a * N ^ timeDeg base + bitLen z * (K * N ^ E) := by
    induction z using Nat.strong_induction_on with
    | h z ih =>
      by_cases hz0 : z = 0
      · subst z
        simpa only [cost, evalBrnTime, bitLen, zero_mul, add_zero] using
          (ha u).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      · have hpz : bitLen (z / 2) + 1 ≤ N :=
          (Nat.add_le_add_right (bit_mono _ _ (by omega)) 1).trans hz
        have hprev := ih (z / 2) (by omega) hpz
        have hstep' : maxBitLen (stepArgs u z (out (z / 2))) + 1 ≤ A * N ^ D := by
          apply hstep z hz
          rw [Nat.mul_comm]
          exact ((out_le _ hpz).trans (grow hn (Nat.le_max_right 1 L))).trans
            (Nat.mul_le_mul_right _ (by dsimp [A]; omega))
        let w := stepArgs u z (out (z / 2))
        have hs : cobhamTime s w ≤ (b * A ^ timeDeg s) * N ^ E := by
          have h := (hb w).2.trans
            (Nat.mul_le_mul_left _ (power_bound (e := timeDeg s) hstep'))
          rw [← mul_assoc] at h
          exact h.trans (grow hn (le_trans
            (Nat.mul_le_mul_left D (Nat.le_max_left ..))
            (le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))))
        have ht : cobhamTime t w ≤ (c * A ^ timeDeg t) * N ^ E := by
          have h := (hc w).2.trans
            (Nat.mul_le_mul_left _ (power_bound (e := timeDeg t) hstep'))
          rw [← mul_assoc] at h
          exact h.trans (grow hn (le_trans
            (Nat.mul_le_mul_left D (Nat.le_max_right ..))
            (le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))))
        have hr : (if z % 2 = 0 then cobhamTime s w else cobhamTime t w) ≤
            (b * A ^ timeDeg s + c * A ^ timeDeg t) * N ^ E := by
          rw [add_mul]
          split <;> omega
        have hq := ((he (bdArgs u z)).2.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hbd z hz) _))).trans
          (grow hn (Nat.le_max_left (timeDeg q) (max (lenDeg q) (D * max (timeDeg s) (timeDeg t)))))
        have hl := ((he (bdArgs u z)).1.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hbd z hz) _))).trans
          (grow hn (le_trans (Nat.le_max_left (lenDeg q) (D * max (timeDeg s) (timeDeg t)))
            (Nat.le_max_right (timeDeg q) _)))
        change cobhamTime q (bdArgs u z) ≤ e * N ^ E at hq
        change bitLen (evalCobham q (bdArgs u z)) + 1 ≤ e * N ^ E at hl
        have hunit := power_one N E hn
        have hsum : (if z % 2 = 0 then cobhamTime s w else cobhamTime t w) +
            cobhamTime q (bdArgs u z) + bitLen (evalCobham q (bdArgs u z)) + 1 ≤ K * N ^ E := by
          dsimp only [K]
          simp only [add_mul, one_mul] at hr ⊢
          omega
        have hrec : cost z = cost (z / 2) +
            (if z % 2 = 0 then cobhamTime s w else cobhamTime t w) +
            cobhamTime q (bdArgs u z) + bitLen (evalCobham q (bdArgs u z)) + 1 := by
          cases z with
          | zero => contradiction
          | succ z =>
            unfold cost
            rw [evalBrnTime]
            rfl
        rw [hrec, bit_pos z (by omega), add_mul, one_mul]
        omega
  have hl := (out_le y hy).trans
    (Nat.mul_le_mul_right (N ^ L) (by omega : a + e ≤ a + K + e))
  have hm : bitLen y * (K * N ^ E) ≤ K * N ^ (E + 1) := by
    calc
      _ ≤ N * (K * N ^ E) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [pow_succ]; ac_rfl
  have ht := (hcost y hy).trans (Nat.add_le_add
    (grow hn (Nat.le_max_left (timeDeg base) (E + 1)))
    (hm.trans (grow hn (Nat.le_max_right (timeDeg base) (E + 1)))))
  have ht' : cost y ≤ (a + K + e) * N ^ T := by
    apply ht.trans
    change a * N ^ T + K * N ^ T ≤ _
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  simpa only [evalCobham, lenDeg, cobhamTime, timeDeg] using And.intro hl ht'

private theorem good_comp {k m : Nat} (g : Cobham m) (hs : Fin m → Cobham k)
    {a b : Nat} (ha : Good g a) (hb : ∀ i, Good (hs i) b) (hb1 : 1 ≤ b) :
    ∃ B, Good (Cobham.comp g hs) B := by
  let L := maxNatTuple (fun i => lenDeg (hs i))
  let T := maxNatTuple (fun i => timeDeg (hs i))
  let U := max T (timeDeg g * L)
  let A := a * b ^ lenDeg g
  let B := a * b ^ timeDeg g
  refine ⟨A + (m * b + B), ?_⟩
  intro v
  let N := maxBitLen v + 1
  let w := fun i => evalCobham (hs i) v
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hw : maxBitLen w + 1 ≤ b * N ^ L := by
    apply tuple_bits
    · exact Nat.mul_pos hb1 (power_one N L hn)
    · intro i
      exact ((hb i v).1).trans (grow hn (tuple_le (fun j => lenDeg (hs j)) i))
  have hl := (ha w).1.trans (Nat.mul_le_mul_left _ (power_bound (e := lenDeg g) hw))
  have ht := (ha w).2.trans (Nat.mul_le_mul_left _ (power_bound (e := timeDeg g) hw))
  rw [← mul_assoc, Nat.mul_comm L] at hl ht
  have hsum : sumNatTuple (fun i => cobhamTime (hs i) v) ≤ (m * b) * N ^ T := by
    rw [mul_assoc]
    exact tuple_sum _ _ (fun i => (hb i v).2.trans (grow hn (tuple_le (fun j => timeDeg (hs j)) i)))
  have ht' := add_bound (hsum.trans (grow hn (Nat.le_max_left T (timeDeg g * L))))
    (ht.trans (grow hn (Nat.le_max_right T (timeDeg g * L))))
  simp only [Good, evalCobham, lenDeg, cobhamTime, timeDeg] at *
  exact ⟨hl.trans (Nat.mul_le_mul_right _ (by omega : A ≤ A + (m * b + B))),
    ht'.trans (Nat.mul_le_mul_right (N ^ U) (by omega : m * b + B ≤ A + (m * b + B)))⟩

private theorem good_smash {k : Nat} (f g : Cobham k) {a b : Nat}
    (ha : Good f a) (hb : Good g b) : ∃ B, Good (Cobham.smash f g) B := by
  refine ⟨a + b + (a * b + 1), ?_⟩
  intro v
  let N := maxBitLen v + 1
  let L := lenDeg f + lenDeg g
  let T := max (max (timeDeg f) (timeDeg g)) L
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hp : (bitLen (evalCobham f v) + 1) * (bitLen (evalCobham g v) + 1) ≤
      (a * b) * N ^ L := product_bound (ha v).1 (hb v).1
  have hl : bitLen (evalCobham f v) * bitLen (evalCobham g v) + 2 ≤
      (a * b + 1) * N ^ L := by
    have hu := power_one N L hn
    rw [add_mul, one_mul]
    simp only [add_mul, mul_add, mul_one, one_mul] at hp
    omega
  have hf := (ha v).2.trans (grow hn (le_trans (Nat.le_max_left (timeDeg f) (timeDeg g))
    (Nat.le_max_left (max (timeDeg f) (timeDeg g)) L)))
  have hg := (hb v).2.trans (grow hn (le_trans (Nat.le_max_right (timeDeg f) (timeDeg g))
    (Nat.le_max_left (max (timeDeg f) (timeDeg g)) L)))
  have ht := add_bound (add_bound hf hg) (hp.trans (grow hn (Nat.le_max_right _ L)))
  simp only [evalCobham, lenDeg, cobhamTime, timeDeg, bit_smash]
  exact ⟨hl.trans (Nat.mul_le_mul_right (N ^ L) (by omega)),
    ht.trans (Nat.mul_le_mul_right (N ^ T) (by omega))⟩

private theorem good_all {k : Nat} (f : Cobham k) : ∃ C, Good f C := by
  induction f with
  | zero =>
    exact ⟨1, fun _ => by simp [evalCobham, lenDeg, cobhamTime, timeDeg, bitLen]⟩
  | s0 =>
    refine ⟨2, fun v => ?_⟩
    have h := tuple_le (fun j => bitLen (v j)) (0 : Fin 1)
    have h' := bit_mono (2 * v 0) (2 * v 0 + 1) (by omega)
    rw [bit_s1] at h'
    change bitLen (v 0) ≤ maxBitLen v at h
    simp only [evalCobham, lenDeg, cobhamTime, timeDeg, pow_one]
    change bitLen (2 * v 0) + 1 ≤ 2 * (maxBitLen v + 1) ∧
      bitLen (v 0) + 1 ≤ 2 * (maxBitLen v + 1)
    omega
  | s1 =>
    refine ⟨2, fun v => ?_⟩
    have h : bitLen (v 0) ≤ maxBitLen v := tuple_le (fun j => bitLen (v j)) (0 : Fin 1)
    simp only [evalCobham, lenDeg, cobhamTime, timeDeg, pow_one, bit_s1]
    change bitLen (v 0) + 1 + 1 ≤ 2 * (maxBitLen v + 1) ∧
      bitLen (v 0) + 1 ≤ 2 * (maxBitLen v + 1)
    omega
  | proj i =>
    refine ⟨1, ?_⟩
    intro v
    have h : bitLen (v i) + 1 ≤ maxBitLen v + 1 :=
      Nat.add_le_add_right (tuple_le (fun j => bitLen (v j)) i) 1
    simpa [evalCobham, lenDeg, cobhamTime, timeDeg] using And.intro h h
  | smash f g hf hg =>
    obtain ⟨_, ha⟩ := hf
    obtain ⟨_, hb⟩ := hg
    exact good_smash f g ha hb
  | comp g hs hg hhs =>
    obtain ⟨_, ha⟩ := hg
    obtain ⟨_, hb1, hb⟩ := good_family hs hhs
    exact good_comp g hs ha hb hb1
  | brn base s t q hb hs ht hq =>
    obtain ⟨_, ha⟩ := hb
    obtain ⟨_, hb⟩ := hs
    obtain ⟨_, hc⟩ := ht
    obtain ⟨_, he⟩ := hq
    exact good_brn base s t q ha hb hc he

private theorem unary_max (x : Nat) : maxBitLen (fun _ : Fin 1 => x) = bitLen x := by
  apply Nat.le_antisymm
  · exact tuple_max _ _ (fun _ => le_rfl)
  · exact tuple_le (fun _ : Fin 1 => bitLen x) 0

private def tower : Nat → Cobham 1
  | 0 => Cobham.proj 0
  | d + 1 => Cobham.smash (tower d) (Cobham.proj 0)

private theorem tower_degree (d : Nat) : lenDeg (tower d) = d + 1 := by
  induction d with
  | zero => simp [tower, lenDeg]
  | succ d ih => simp [tower, lenDeg, ih]

private theorem tower_lower (d x : Nat) :
    bitLen x ^ (d + 1) ≤ bitLen (evalCobham (tower d) (fun _ => x)) := by
  induction d with
  | zero => simp [tower, evalCobham]
  | succ d ih =>
    simp only [tower, evalCobham, bit_smash]
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_succ _)

private theorem hierarchy (d : Nat) : ∃ P : Cobham 1, lenDeg P = d + 1 ∧
    ∀ f : Cobham 1, lenDeg f ≤ d →
      ∃ x : Nat, bitLen (evalCobham f (fun _ => x)) <
        bitLen (evalCobham P (fun _ => x)) := by
  refine ⟨tower d, tower_degree d, ?_⟩
  intro f hf
  obtain ⟨C, hC⟩ := good_all f
  let x := 2 ^ (C * 2 ^ d)
  let L := bitLen x
  have hL : L = C * 2 ^ d + 1 := bit_pow _
  have h := (hC (fun _ => x)).1
  rw [unary_max] at h
  change bitLen (evalCobham f (fun _ => x)) + 1 ≤ C * (L + 1) ^ lenDeg f at h
  refine ⟨x, ?_⟩
  apply lt_of_lt_of_le _ (tower_lower d x)
  calc
    _ ≤ C * (L + 1) ^ lenDeg f := (Nat.le_succ _).trans h
    _ ≤ C * (L + 1) ^ d := grow (by omega) hf
    _ ≤ C * (2 * L) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (C * 2 ^ d) * L ^ d := by rw [mul_pow, mul_assoc]
    _ < L ^ (d + 1) := by
      rw [pow_succ, Nat.mul_comm (L ^ d)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

private theorem no_exp : ¬ ∃ f : Cobham 1,
    ∀ n : Nat, evalCobham f (fun _ => n) = 2 ^ n := by
  rintro ⟨f, hf⟩
  obtain ⟨C, hC⟩ := good_all f
  let d := lenDeg f
  let s := C + d + 2
  let t := 2 * s
  let n := 2 ^ (2 ^ t)
  have hc : C ≤ 2 ^ t := by
    exact (show C ≤ t by dsimp [t, s]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hlen : 2 ^ t + 2 ≤ 2 ^ (t + 1) := by
    rw [pow_succ]
    have h : t < 2 ^ t := Nat.lt_two_pow_self
    have ht : 1 ≤ t := by dsimp [t, s]; omega
    omega
  have hdeg : t + (t + 1) * d ≤ 2 ^ t := by
    apply le_trans _ (Nat.two_mul_sq_add_one_le_two_pow_two_mul s)
    have hds : d + 2 ≤ s := by dsimp [s]; omega
    have hmul := Nat.mul_le_mul_left (2 * s + 1) hds
    dsimp [t]
    nlinarith
  have h := (hC (fun _ => n)).1
  rw [hf, bit_pow, unary_max, bit_pow] at h
  change n + 1 + 1 ≤ C * (2 ^ t + 1 + 1) ^ d at h
  have hlarge : C * (2 ^ t + 1 + 1) ^ d ≤ n := by
    calc
      _ ≤ 2 ^ t * (2 ^ (t + 1)) ^ d :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left (by simpa only [Nat.add_assoc] using hlen) d)
      _ = 2 ^ (t + (t + 1) * d) := by simp only [← pow_mul, ← pow_add]
      _ ≤ n := Nat.pow_le_pow_right (by decide) hdeg
  omega

end CobhamProof

open CobhamProof in
theorem OMA.solution : type_of% @OMA.S_mo_265546.main := by
  refine ⟨⟨bit_lt, bit_mono, bit_s1, bit_smash⟩, ?_, hierarchy, no_exp⟩
  intro k f
  obtain ⟨C, hC⟩ := good_all f
  exact ⟨C, fun v => ⟨(Nat.le_succ _).trans (hC v).1, (hC v).2⟩⟩
