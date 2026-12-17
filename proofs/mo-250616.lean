import OMAStatements.S_mo_250616
import Mathlib

namespace OMA.S_mo_250616.Proof

private lemma drop_add (R : CommRingData) (x : R.carrier) (h : R.add x x = x) :
    x = R.zero := by
  have e := congrArg (fun y => R.add y (R.neg x)) h
  rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at e
  exact e

private lemma mul_zero_data (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero :=
  drop_add R _ (by rw [← R.left_distrib, R.zero_add])

private def toCommRing (R : CommRingData) : CommRing R.carrier :=
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : Add R.carrier := ⟨R.add⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  { add := R.add
    zero := R.zero
    neg := R.neg
    mul := R.mul
    one := R.one
    add_assoc := R.add_assoc
    zero_add := R.zero_add
    add_zero := R.add_zero
    add_comm := R.add_comm
    neg_add_cancel a := (R.add_comm _ _).trans (R.add_neg_cancel a)
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := R.mul_assoc
    one_mul := R.one_mul
    mul_one := R.mul_one
    mul_comm := R.mul_comm
    left_distrib := R.left_distrib
    right_distrib a b c := by
      change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
      rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    zero_mul a := (R.mul_comm _ _).trans (mul_zero_data R a)
    mul_zero := mul_zero_data R }

private lemma endo_neg {R : CommRingData} (φ : RingEndo R) (x : R.carrier) :
    φ.toFun (R.neg x) = R.neg (φ.toFun x) := by
  have hz : φ.toFun R.zero = R.zero :=
    drop_add R _ (by rw [← φ.map_add, R.zero_add])
  letI := toCommRing R
  apply Eq.symm
  apply neg_eq_of_add_eq_zero_right
  change R.add (φ.toFun x) (φ.toFun (R.neg x)) = R.zero
  rw [← φ.map_add, R.add_neg_cancel, hz]

private lemma map_det {R : CommRingData} (φ : RingEndo R) (X : Mat2 R) :
    φ.toFun (Mat2.det R X) = Mat2.det R (Mat2.map φ X) := by
  dsimp [Mat2.det, Mat2.map]
  rw [φ.map_add, endo_neg, φ.map_mul, φ.map_mul]

private lemma map_tr {R : CommRingData} (φ : RingEndo R) (X : Mat2 R) :
    φ.toFun (Mat2.tr R X) = Mat2.tr R (Mat2.map φ X) :=
  φ.map_add X.a X.d

private lemma map_rpow {R : CommRingData} (φ : RingEndo R) (x : R.carrier) (n : ℕ) :
    φ.toFun (rpow R x n) = rpow R (φ.toFun x) n := by
  induction n with
  | zero => exact φ.map_one
  | succ n ih => rw [rpow, φ.map_mul, ih, rpow]

private lemma det_one (R : CommRingData) : Mat2.det R (Mat2.one R) = R.one := by
  letI := toCommRing R
  change (1 : R.carrier) * 1 + -(0 * 0) = 1
  simp

private lemma det_mul (R : CommRingData) (X Y : Mat2 R) :
    Mat2.det R (Mat2.mul R X Y) = R.mul (Mat2.det R X) (Mat2.det R Y) := by
  letI := toCommRing R
  change (X.a * Y.a + X.b * Y.c) * (X.c * Y.b + X.d * Y.d) +
      -((X.a * Y.b + X.b * Y.d) * (X.c * Y.a + X.d * Y.c)) =
      (X.a * X.d + -(X.b * X.c)) * (Y.a * Y.d + -(Y.b * Y.c))
  ring

private lemma tr_mul_comm (R : CommRingData) (X Y : Mat2 R) :
    Mat2.tr R (Mat2.mul R X Y) = Mat2.tr R (Mat2.mul R Y X) := by
  letI := toCommRing R
  change (X.a * Y.a + X.b * Y.c) + (X.c * Y.b + X.d * Y.d) =
      (Y.a * X.a + Y.b * X.c) + (Y.c * X.b + Y.d * X.d)
  ring

private lemma mat_assoc (R : CommRingData) (X Y Z : Mat2 R) :
    Mat2.mul R (Mat2.mul R X Y) Z = Mat2.mul R X (Mat2.mul R Y Z) := by
  letI := toCommRing R
  have entry (a b c d : R.carrier) :
      (a * Y.a + b * Y.c) * c + (a * Y.b + b * Y.d) * d =
      a * (Y.a * c + Y.b * d) + b * (Y.c * c + Y.d * d) := by ring
  dsimp [Mat2.mul]
  congr 1
  · exact entry X.a X.b Z.a Z.c
  · exact entry X.a X.b Z.b Z.d
  · exact entry X.c X.d Z.a Z.c
  · exact entry X.c X.d Z.b Z.d

private lemma mat_one_mul (R : CommRingData) (X : Mat2 R) :
    Mat2.mul R (Mat2.one R) X = X := by
  have hz (x : R.carrier) : R.mul R.zero x = R.zero := by
    rw [R.mul_comm, mul_zero_data]
  simp only [Mat2.mul, Mat2.one, R.one_mul, hz, R.zero_add, R.add_zero]

private lemma rpow_mul (R : CommRingData) (x y : R.carrier) (n : ℕ) :
    rpow R (R.mul x y) n = R.mul (rpow R x n) (rpow R y n) := by
  induction n with
  | zero => simp only [rpow, R.one_mul]
  | succ n ih =>
    simp only [rpow, ih]
    letI := toCommRing R
    change (rpow R x n * rpow R y n) * (x * y) = (rpow R x n * x) * (rpow R y n * y)
    ring

private lemma rep_pow {I : GroupData} {R : CommRingData} (ρ : GL2Rep I R) (g : I.carrier) (n : ℕ) :
    (ρ.toFun (gpow I g n)).mat = Mat2.pow R (ρ.toFun g).mat n := by
  induction n with
  | zero => exact ρ.map_one
  | succ n ih => rw [gpow, ρ.map_mul, ih, Mat2.pow]

private lemma det_pow (R : CommRingData) (X : Mat2 R) (n : ℕ) :
    Mat2.det R (Mat2.pow R X n) = rpow R (Mat2.det R X) n := by
  induction n with
  | zero => exact det_one R
  | succ n ih => rw [Mat2.pow, det_mul, ih, rpow]

private lemma det_conj {R : CommRingData} (h : GL2 R) (X : Mat2 R) :
    Mat2.det R (Mat2.mul R (Mat2.mul R (GL2.invElem h).mat X) h.mat) = Mat2.det R X := by
  dsimp [GL2.invElem]
  rw [det_mul, det_mul, R.mul_comm (Mat2.det R h.inv) (Mat2.det R X),
      R.mul_assoc, ← det_mul, h.inv_mul, det_one, R.mul_one]

private lemma tr_conj {R : CommRingData} (h : GL2 R) (X : Mat2 R) :
    Mat2.tr R (Mat2.mul R (Mat2.mul R (GL2.invElem h).mat X) h.mat) = Mat2.tr R X := by
  dsimp [GL2.invElem]
  rw [tr_mul_comm, ← mat_assoc, h.mul_inv, mat_one_mul]

private def ringData (A : Type) [CommRing A] : CommRingData where
  carrier := A
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := left_distrib

private def integers : GroupData where
  carrier := ℤ
  one := 0
  mul := (· + ·)
  inv := (- ·)
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  mul_inv_cancel := add_neg_cancel
  inv_mul_cancel := neg_add_cancel

private lemma int_pow (n : ℕ) : gpow integers (1 : ℤ) n = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change integers.mul (gpow integers (1 : ℤ) n) (1 : ℤ) = ((n + 1 : ℕ) : ℤ)
    rw [ih]
    change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ)
    simp

private abbrev seqRing := ringData (ℤ → ℚ)

private def charSeq (g n : ℤ) : ℚ := 2 ^ (g * n)

private def diag (g : ℤ) : Mat2 seqRing :=
  ⟨charSeq g, seqRing.zero, seqRing.zero, seqRing.one⟩

private lemma diag_zero : diag 0 = Mat2.one seqRing := by
  have h : charSeq 0 = (1 : ℤ → ℚ) := by
    funext n
    simp [charSeq]
  unfold diag
  rw [h]
  rfl

private lemma diag_mul (g k : ℤ) : Mat2.mul seqRing (diag g) (diag k) = diag (g + k) := by
  have h : charSeq g * charSeq k = charSeq (g + k) := by
    funext n
    simp [charSeq, add_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  simp [Mat2.mul, diag, seqRing, ringData, h]

private def rep : GL2Rep integers seqRing where
  toFun := fun (g : ℤ) =>
    { mat := diag g
      inv := diag (-g)
      mul_inv := by rw [diag_mul, add_neg_cancel, diag_zero]
      inv_mul := by rw [diag_mul, neg_add_cancel, diag_zero] }
  map_one := diag_zero
  map_mul := fun g k => (diag_mul g k).symm

private def shift (p : ℕ) : RingEndo seqRing where
  toFun := fun (f : ℤ → ℚ) (n : ℤ) => f (p * n)
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private lemma shift_diag (p : ℕ) (g : ℤ) :
    Mat2.map (shift p) (diag g) = diag (g * p) := by
  have h : (shift p).toFun (charSeq g) = charSeq (g * p) := by
    change (fun n : ℤ => charSeq g (p * n)) = charSeq (g * p)
    funext n
    simp only [charSeq, mul_assoc]
  dsimp only [Mat2.map, diag]
  rw [h]
  rfl

private lemma shift_ne (p : ℕ) (hp : 2 ≤ p) :
    (shift p).toFun (Mat2.det seqRing (diag 1)) ≠ Mat2.det seqRing (diag 1) := by
  have hd : Mat2.det seqRing (diag 1) = charSeq 1 := by
    simp [Mat2.det, diag, seqRing, ringData]
  rw [hd]
  intro h
  have e := congrFun (show (fun n : ℤ => charSeq 1 (p * n)) = charSeq 1 from h) 1
  simp only [charSeq, one_mul, mul_one] at e
  have he : (p : ℤ) = 1 := (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective e
  omega

end OMA.S_mo_250616.Proof

open OMA.S_mo_250616 OMA.S_mo_250616.Proof

theorem OMA.solution : type_of% @OMA.S_mo_250616.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R I p τ w c ρ h φ hc hw hu
    have hd : φ.toFun (Mat2.det R (ρ.toFun τ).mat) = rpow R (Mat2.det R (ρ.toFun τ).mat) p := by
      rw [map_det, hu τ, det_conj, hc, ρ.map_mul, det_mul, hw, R.mul_one, rep_pow, det_pow]
    refine ⟨hd, ?_, ?_⟩
    · rintro ζ S hfac ⟨u, hu'⟩ hfix hpow
      rw [hfac, φ.map_mul, hfix, rpow_mul, hpow] at hd
      have e := congrArg (R.mul u) hd
      rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm u ζ, hu', R.one_mul, R.one_mul] at e
      exact e
    · intro he
      rw [map_tr, hu τ, tr_conj, hc, he, I.mul_one, rep_pow]
  · intro k G p σ τ w ρ hc hw
    have e := congrArg (fun g => Mat2.det k (ρ.toFun g).mat) hc
    have hi : k.mul (Mat2.det k (ρ.toFun σ).mat) (Mat2.det k (ρ.toFun (G.inv σ)).mat) = k.one := by
      rw [← det_mul, ← ρ.map_mul, G.mul_inv_cancel, ρ.map_one, det_one]
    rw [ρ.map_mul, ρ.map_mul, det_mul, det_mul,
        k.mul_comm (Mat2.det k (ρ.toFun σ).mat) (Mat2.det k (ρ.toFun τ).mat),
        k.mul_assoc, hi, k.mul_one, ρ.map_mul, det_mul, hw, k.mul_one, rep_pow, det_pow] at e
    exact e.symm
  · intro R I p τ c ρ h φ hc hu
    rw [← map_rpow, ← det_pow, ← rep_pow, map_det, hu, det_conj, hc]
  · intro p hp
    let c : ℤ → ℤ := fun g => g * p
    have hc : c 1 = gpow integers (1 : ℤ) p := by rw [int_pow]; exact one_mul _
    refine ⟨seqRing, integers, (1 : ℤ), c, rep, shift p, hc, shift_diag p, ?_, shift_ne p hp⟩
    rw [map_det, show Mat2.map (shift p) (rep.toFun (1 : ℤ)).mat =
        (rep.toFun (c 1)).mat from shift_diag p 1, hc]
    exact (congrArg (Mat2.det seqRing) (rep_pow rep (1 : ℤ) p)).trans (det_pow seqRing _ p)
