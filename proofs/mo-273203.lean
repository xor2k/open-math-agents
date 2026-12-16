import OMAStatements.S_mo_273203
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_273203

namespace SL2Proof

variable (R : CommRingData)

scoped instance ringData : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

private lemma rz : R.zero = (0 : R.carrier) := rfl
private lemma ro : R.one = (1 : R.carrier) := rfl
private lemma ra (x y : R.carrier) : R.add x y = x + y := rfl
private lemma rn (x : R.carrier) : R.neg x = -x := rfl
private lemma rm (x y : R.carrier) : R.mul x y = x * y := rfl
private lemma rs (x y : R.carrier) : ringSub R x y = x - y := rfl

private lemma unitDet (g : SL2 R) : g.mat.a * g.mat.d - g.mat.b * g.mat.c = 1 :=
  g.det_eq_one

private lemma normal (g : SL2 R) : dfSL2 R g (normalVecSL2 R g) = R.one := by
  simp only [dfSL2, normalVecSL2, ra, rs, rm, rz, ro]
  linear_combination unitDet R g

set_option maxHeartbeats 2000000 in
private lemma expansion (g : SL2 R) (n x y z : Mat2 R) :
    dfSL2 R g (normalVecSL2 R g) * det4 R n x y z =
      dfSL2 R g n * omegaSL2 R g x y z - dfSL2 R g x * omegaSL2 R g n y z +
      dfSL2 R g y * omegaSL2 R g n x z - dfSL2 R g z * omegaSL2 R g n x y := by
  simp only [omegaSL2, dfSL2, normalVecSL2, det4, det3, ra, rs, rm, rz, zero_mul,
    mul_zero, add_zero, sub_zero]
  ring

private lemma transverse (g : SL2 R) (n x y z : Mat2 R)
    (hx : IsTangentSL2 R g x) (hy : IsTangentSL2 R g y) (hz : IsTangentSL2 R g z) :
    det4 R n x y z = dfSL2 R g n * omegaSL2 R g x y z := by
  unfold IsTangentSL2 at hx hy hz
  simpa only [normal, hx, hy, hz, ro, rz, zero_mul, one_mul, sub_zero, add_zero]
    using expansion R g n x y z

private lemma leftDf (g h p : SL2 R) (hp : p.mat = (matMul R h.mat g.mat)) (v : Mat2 R) :
    dfSL2 R p (matMul R h.mat v) = dfSL2 R g v := by
  calc
    _ = matDet R h.mat * dfSL2 R g v := by
      simp only [dfSL2, hp, matMul, matDet, ra, rs, rm]
      ring
    _ = _ := by rw [h.det_eq_one, ro, one_mul]

set_option maxHeartbeats 3000000 in
private lemma leftDet (h : SL2 R) (n x y z : Mat2 R) :
    det4 R (matMul R h.mat n) (matMul R h.mat x)
      (matMul R h.mat y) (matMul R h.mat z) = det4 R n x y z := by
  calc
    _ = (matDet R h.mat) ^ 2 * det4 R n x y z := by
      simp only [matMul, matDet, det4, det3, ra, rs, rm]
      ring
    _ = _ := by rw [h.det_eq_one, ro, one_pow, one_mul]

private lemma rightDf (g h p : SL2 R) (hp : p.mat = (matMul R g.mat h.mat)) (v : Mat2 R) :
    dfSL2 R p (matMul R v h.mat) = dfSL2 R g v := by
  calc
    _ = matDet R h.mat * dfSL2 R g v := by
      simp only [dfSL2, hp, matMul, matDet, ra, rs, rm]
      ring
    _ = _ := by rw [h.det_eq_one, ro, one_mul]

set_option maxHeartbeats 3000000 in
private lemma rightDet (h : SL2 R) (n x y z : Mat2 R) :
    det4 R (matMul R n h.mat) (matMul R x h.mat)
      (matMul R y h.mat) (matMul R z h.mat) = det4 R n x y z := by
  calc
    _ = (matDet R h.mat) ^ 2 * det4 R n x y z := by
      simp only [matMul, matDet, det4, det3, ra, rs, rm]
      ring
    _ = _ := by rw [h.det_eq_one, ro, one_pow, one_mul]

private lemma transport (g p : SL2 R) (T : Mat2 R → Mat2 R)
    (hd : ∀ v, dfSL2 R p (T v) = dfSL2 R g v)
    (ht : ∀ n x y z, det4 R (T n) (T x) (T y) (T z) = det4 R n x y z)
    (x y z : Mat2 R) (hx : IsTangentSL2 R g x) (hy : IsTangentSL2 R g y)
    (hz : IsTangentSL2 R g z) :
    omegaSL2 R p (T x) (T y) (T z) = omegaSL2 R g x y z := by
  have e := transverse R p (T (normalVecSL2 R g)) (T x) (T y) (T z)
    ((hd x).trans hx) ((hd y).trans hy) ((hd z).trans hz)
  rw [ht, hd, normal, ro, one_mul] at e
  exact e.symm

private lemma basisValue (g : SL2 R) :
    omegaSL2 R g (matMul R g.mat (sl2E R)) (matMul R g.mat (sl2F R))
      (matMul R g.mat (sl2H R)) = R.neg R.one := by
  calc
    _ = -(matDet R g.mat) ^ 2 := by
      simp only [omegaSL2, normalVecSL2, matMul, sl2E, sl2F, sl2H, matDet,
        det4, det3, ra, rs, rm, rn, rz, ro]
      ring
    _ = _ := by rw [g.det_eq_one, rn, ro, one_pow]

private lemma injectiveOfExact {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C)
    (he : IsExactAt f g) (ha : IsZeroAb A) :
    ∀ x y, g.toFun x = g.toFun y → x = y := by
  intro x y h
  have hz : g.toFun (B.add (B.neg y) x) = C.zero := by
    rw [g.map_add, h, ← g.map_add, B.add_left_neg, g.map_zero]
  obtain ⟨a, e⟩ := (he _).mp hz
  rw [ha a, f.map_zero] at e
  calc
    x = B.add (B.add y (B.neg y)) x := by rw [B.add_comm y, B.add_left_neg, B.zero_add]
    _ = y := by rw [B.add_assoc, ← e, B.add_comm, B.zero_add]

private lemma surjective (L : LocalCohomologyLES) (hs : IsSteinCohomology L)
    (n : Nat) (y : (L.HF (n + 1)).carrier) : ∃ x, (L.delta n).toFun x = y :=
  (L.exact_HF n y).mp (hs (n + 1) (by omega) _)

private lemma complex (i j k : Int) (c : Cech0 R i j k) :
    cechD1 R i j k (cechD0 R i j k c) = R.zero := by
  simp only [cechD1, cechD0, ra, rs, rz]
  ring

private lemma components {i j k : Int} {u v : Cech1 R i j k}
    (h : u.g12 = v.g12) (l : u.g13 = v.g13) (m : u.g23 = v.g23) : u = v := by
  cases u
  cases v
  rw [Cech1.mk.injEq]
  exact ⟨h, l, m⟩

private lemma coboundary (i j k : Int) (c : Cech1 R i j k) (hc : cechD1 R i j k c = R.zero) :
    ∃ b : Cech0 R i j k, cechD0 R i j k b = c := by
  have e : c.g23 - c.g13 + c.g12 = 0 := hc
  by_cases hi : 0 ≤ i
  · refine ⟨⟨0, c.g12, c.g13, fun _ => rfl,
      fun h => c.h12 (fun hk => h ⟨hi, hk⟩),
      fun h => c.h13 (fun hj => h ⟨hi, hj⟩)⟩, ?_⟩
    apply components R
    · exact sub_zero _
    · exact sub_zero _
    · change c.g13 - c.g12 = c.g23
      linear_combination -e
  · have h23 : c.g23 = 0 := c.h23 hi
    have eq : c.g12 = c.g13 := by linear_combination e - h23
    have support : ¬ (0 ≤ j ∧ 0 ≤ k) → -c.g12 = (0 : R.carrier) := by
      intro h
      by_cases hj : 0 ≤ j
      · rw [c.h12 (fun hk => h ⟨hj, hk⟩), rz, neg_zero]
      · rw [eq, c.h13 hj, rz, neg_zero]
    refine ⟨⟨-c.g12, 0, 0, support, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    apply components R
    · change 0 - -c.g12 = c.g12
      ring
    · change 0 - -c.g12 = c.g13
      rw [eq]
      ring
    · exact (sub_self (0 : R.carrier)).trans h23.symm

private lemma negative (i j k : Int) (h : i < 0 ∧ j < 0 ∧ k < 0) :
    (∀ c : Cech1 R i j k, cechD1 R i j k c = R.zero) ∧
    ¬ ∃ c : Cech1 R i j k, cechD1 R i j k c = R.one := by
  have hall (c : Cech1 R i j k) : cechD1 R i j k c = R.zero := by
    rw [cechD1, c.h23 (not_le.mpr h.1), c.h13 (not_le.mpr h.2.1),
      c.h12 (not_le.mpr h.2.2), ra, rs, rz, sub_self, add_zero]
  refine ⟨hall, ?_⟩
  rintro ⟨c, hc⟩
  exact R.one_ne_zero (hc.symm.trans (hall c))

private def integers : CommRingData where
  carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  one_ne_zero := by decide

end SL2Proof

open SL2Proof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_273203.main := by
  refine ⟨?_, ?_, ?_, ⟨integers, ⟨matOne integers, rfl⟩, rfl⟩⟩
  · intro R
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g h
      have e := unitDet R g
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc
          _ = matDet R g.mat * matDet R h.mat := by
            simp only [matDet, matMul, ra, rs, rm]
            ring
          _ = R.one := by rw [g.det_eq_one, h.det_eq_one, ro, one_mul]
      · simp only [matDet, matAdj, rm, rs, rn, ro]
        linear_combination e
      · simp only [matMul, matAdj, matOne, Mat2.mk.injEq, ra, rm, rn, ro, rz]
        exact ⟨by linear_combination e, by ring, by ring, by linear_combination e⟩
      · simp only [matMul, matAdj, matOne, Mat2.mk.injEq, ra, rm, rn, ro, rz]
        exact ⟨by linear_combination e, by ring, by ring, by linear_combination e⟩
    · intro g n x y z hn hx hy hz
      rw [transverse R g n x y z hx hy hz, hn, ro, one_mul]
    · intro g h x y z hx hy hz p hp
      exact transport R g p (matMul R h.mat) (leftDf R g h p hp) (leftDet R h) x y z hx hy hz
    · intro g h x y z hx hy hz p hp
      exact transport R g p (fun v => matMul R v h.mat) (rightDf R g h p hp)
        (rightDet R h) x y z hx hy hz
    · intro g
      refine ⟨?_, ?_, ?_, basisValue R g, ?_⟩
      · simp only [IsTangentSL2, dfSL2, matMul, sl2E, ra, rs, rm, rz, ro]
        ring
      · simp only [IsTangentSL2, dfSL2, matMul, sl2F, ra, rs, rm, rz, ro]
        ring
      · simp only [IsTangentSL2, dfSL2, matMul, sl2H, ra, rs, rm, rz, ro, rn]
        ring
      · exact neg_ne_zero.mpr (show (1 : R.carrier) ≠ 0 from R.one_ne_zero)
    · intro g x y z hx hy hz
      constructor
      · have e := transverse R g ⟨0, 0, 0, 1⟩ x y z hx hy hz
        simpa only [dfSL2, det4, ra, rs, rn, rm, zero_mul, mul_zero, one_mul,
          mul_one, sub_zero, zero_sub, zero_add, add_zero] using e.symm
      · have e := transverse R g ⟨1, 0, 0, 0⟩ x y z hx hy hz
        simpa only [dfSL2, det4, ra, rs, rm, zero_mul, mul_zero, one_mul,
          mul_one, sub_zero, zero_add, add_zero] using e.symm
  · intro L hs
    refine ⟨hs 3 (by decide), ?_, surjective L hs 0, ?_, ?_⟩
    · intro hr x
      apply L.iota0_inj
      rw [(L.iota 0).map_zero]
      apply hr
      rw [(L.restr 0).map_zero]
      exact (L.exact_HG 0 _).mpr ⟨x, rfl⟩
    · intro q hq
      exact ⟨injectiveOfExact _ _ (L.exact_HU (q - 1)) (hs (q - 1) (by omega)),
        surjective L hs (q - 1)⟩
    · intro hu q hq
      cases q with
      | zero => omega
      | succ n =>
        intro y
        obtain ⟨x, rfl⟩ := surjective L hs n y
        rw [hu n (by omega) x, (L.delta n).map_zero]
  · intro R i j k
    refine ⟨complex R i j k, ?_, ?_, ?_, negative R i j k⟩
    · intro c hc
      have h12 : c.f2 - c.f1 = 0 := congrArg Cech1.g12 hc
      have h23 : c.f3 - c.f2 = 0 := congrArg Cech1.g23 hc
      have e := (sub_eq_zero.mp h12).symm
      refine ⟨e, (sub_eq_zero.mp h23).symm, ?_⟩
      intro h
      by_cases hi : 0 ≤ i
      · exact c.h1 (fun hjk => h ⟨hi, hjk⟩)
      · exact e.trans (c.h2 (fun hik => hi hik.1))
    · intro c
      refine ⟨coboundary R i j k c, ?_⟩
      rintro ⟨b, rfl⟩
      exact complex R i j k b
    · constructor
      · intro h
        by_contra hn
        exact (negative R i j k (by omega)).2 (h R.one)
      · rintro (hi | hj | hk) r
        · refine ⟨⟨0, 0, r, fun _ => rfl, fun _ => rfl, fun h => (h hi).elim⟩, ?_⟩
          simp only [cechD1, ra, rs, sub_zero, add_zero]
        · refine ⟨⟨0, -r, 0, fun _ => rfl, fun h => (h hj).elim, fun _ => rfl⟩, ?_⟩
          simp only [cechD1, ra, rs, zero_sub, neg_neg, add_zero]
        · refine ⟨⟨r, 0, 0, fun h => (h hk).elim, fun _ => rfl, fun _ => rfl⟩, ?_⟩
          simp only [cechD1, ra, rs, sub_self, zero_add]
