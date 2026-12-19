import OMAStatements.S_mo_282620
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring

open OMA.S_mo_282620

namespace TorusProof

local instance ag (A : AbGrpData) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm _ _).trans (A.zero_add a)
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add
  nsmul := A.nsmul
  zsmul := A.zsmul
  nsmul_succ := fun n x => A.add_comm x (A.nsmul n x)
  zsmul_succ' := fun n x => A.add_comm x (A.nsmul n x)

private def valuation (E : UnramExtData) : E.Lmul.Carrier →+ ℤ :=
  ⟨⟨E.val, E.val_zero⟩, E.val_add⟩

private def liftZ (E : UnramExtData) : ℤ →+ E.Lmul.Carrier where
  toFun z := z • E.varpi
  map_zero' := zero_smul _ _
  map_add' a b := add_zsmul _ a b

private def action {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier) :
    (Fin Y.rank → ℤ) →+ (Fin Y.rank → ℤ) :=
  ⟨⟨Y.act g, Y.act_zero g⟩, Y.act_add g⟩

private def cut {r : ℕ} (m : ℕ) (v : Fin r → ℤ) : Fin r → ℤ :=
  fun j => if j.val < m then v j else 0

private lemma step {r k : ℕ} (h : k < r) (v : Fin r → ℤ) :
    cut (k+1) v = v ⟨k,h⟩ • (fun j : Fin r => if j.val = k then (1 : ℤ) else 0) + cut k v := by
  funext j
  simp only [cut, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases e : j.val = k
  · have hj : j = ⟨k,h⟩ := Fin.ext e
    subst j
    simp
  · have t : j.val < k + 1 ↔ j.val < k := by omega
    simp [e, t]

private lemma tensor (E : UnramExtData) (Y : ZGammaLattice E.Γ) (g : E.Γ.Carrier)
    {B : Type} [AddCommGroup B] (F : E.Lmul.Carrier →+ B) (w : ℤ →+ B)
    (f : Fin Y.rank → E.Lmul.Carrier) (v : Fin Y.rank → ℤ)
    (hf : ∀ j, F (E.act g (f j)) = w (v j)) (i : Fin Y.rank) :
    F (tensorAct Y E.Lmul E.act g f i) = w (Y.act g v i) := by
  have aux (m : ℕ) (hm : m ≤ Y.rank) :
      F (tensorAct.sumRec Y E.Lmul E.act g f i m) = w (action Y g (cut m v) i) := by
    induction m with
    | zero =>
      have hz : cut 0 v = 0 := by ext j; simp [cut]
      change F 0 = _
      rw [hz, map_zero, map_zero, Pi.zero_apply, map_zero]
    | succ k ih =>
      have hk : k < Y.rank := hm
      let e : Fin Y.rank → ℤ := fun j => if j.val = k then 1 else 0
      rw [tensorAct.sumRec, dif_pos hk, step hk, map_add (action Y g), map_zsmul]
      change F (action Y g e i • E.act g (f ⟨k,hk⟩) +
        tensorAct.sumRec Y E.Lmul E.act g f i k) =
        w ((v ⟨k,hk⟩ • action Y g e) i + action Y g (cut k v) i)
      rw [map_add, map_zsmul, hf, ih hk.le, map_add, ← map_zsmul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
  have hfull : cut Y.rank v = v := by ext j; simp [cut, j.isLt]
  have h := aux Y.rank le_rfl
  rw [hfull] at h
  exact h

private lemma fixed (E : UnramExtData) (g : E.Γ.Carrier) (n : ℤ) :
    E.act g (liftZ E n) = liftZ E n := by
  have hz : E.act g 0 = 0 := by
    have h : E.act g (0 + 0) = E.act g 0 + E.act g 0 := E.act_add g _ _
    rw [add_zero] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  let t : E.Lmul.Carrier →+ E.Lmul.Carrier := ⟨⟨E.act g, hz⟩, E.act_add g⟩
  change t (n • E.varpi) = n • E.varpi
  rw [map_zsmul, show t E.varpi = E.varpi from E.act_varpi g]

private def components (E : UnramExtData) (Y : ZGammaLattice E.Γ)
    (x : TorusKPoints E Y) : NeronComponentGroup Y where
  vec i := E.val (x.coords i)
  galois_inv g := by
    funext i
    have h := tensor E Y g (valuation E) (AddMonoidHom.id ℤ) x.coords
      (fun j => E.val (x.coords j)) (fun j => E.val_act g _) i
    rw [x.galois_inv g] at h
    exact h.symm

private lemma exactSeq (E : UnramExtData) (Y : ZGammaLattice E.Γ) :
    ∃ V : TorusKPoints E Y → NeronComponentGroup Y,
      (∀ x y : IntegralTorusPoints E Y, x.toK = y.toK → x = y) ∧
      (∀ x : TorusKPoints E Y, (V x).vec = (fun _ => 0) ↔
        ∃ u : IntegralTorusPoints E Y, u.toK = x) ∧
      (∀ c : NeronComponentGroup Y, ∃ x : TorusKPoints E Y, V x = c) := by
  refine ⟨components E Y, ?_, ?_, ?_⟩
  · rintro ⟨x,h⟩ ⟨y,k⟩ e
    change x = y at e
    subst y
    rfl
  · intro x
    constructor
    · exact fun h => ⟨⟨x, fun i => congrFun h i⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact funext u.is_unit
  · rintro ⟨v,hv⟩
    let x : TorusKPoints E Y :=
      ⟨fun j => liftZ E (v j), fun g => by
        funext i
        have h := tensor E Y g (AddMonoidHom.id _) (liftZ E)
          (fun j => liftZ E (v j)) v (fun j => fixed E g _) i
        rw [hv g] at h
        exact h⟩
    refine ⟨x, ?_⟩
    unfold components
    congr 1
    funext i
    change valuation E (v i • E.varpi) = v i
    rw [map_zsmul, show valuation E E.varpi = 1 from E.val_varpi, smul_eq_mul, mul_one]

private lemma connected (E : UnramExtData) (Y : ZGammaLattice E.Γ) :
    (∀ x : TorusKPoints E Y, ∃ u : IntegralTorusPoints E Y, u.toK = x) ↔
    (∀ c : NeronComponentGroup Y, c.vec = fun _ => 0) := by
  obtain ⟨V, _, ker, surj⟩ := exactSeq E Y
  constructor
  · intro h c
    obtain ⟨x, rfl⟩ := surj c
    exact (ker x).mpr (h x)
  · exact fun h x => (ker x).mp (h (V x))

private def flipVec (v : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => v i.rev

private lemma twice (v : Fin 2 → ℤ) : flipVec (flipVec v) = v := by
  funext i
  simp [flipVec]

private def perm : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 3 => 4
  | 4 => 3
  | i => i

private def aut (g : Bool) : PinnedAut a2PinnedRootDatum where
  actX := if g then flipVec else id
  invX := if g then flipVec else id
  actY := if g then flipVec else id
  invY := if g then flipVec else id
  permR := if g then perm else id
  actX_zero := by cases g <;> rfl
  actX_add := by cases g <;> intros <;> rfl
  actY_zero := by cases g <;> rfl
  actY_add := by cases g <;> intros <;> rfl
  left_invX := by cases g; exact fun _ => rfl; exact twice
  right_invX := by cases g; exact fun _ => rfl; exact twice
  left_invY := by cases g; exact fun _ => rfl; exact twice
  right_invY := by cases g; exact fun _ => rfl; exact twice
  preserves_pairing := by
    intro x y
    cases g
    · rfl
    · change Fin 2 → ℤ at x y
      change x 0 * y 0 + (x 1 * y 1 + 0) = x 1 * y 1 + (x 0 * y 0 + 0)
      ring
  preserves_roots := by
    cases g
    · exact fun _ => rfl
    · have h : ∀ a : Fin 6, ∀ i : Fin 2,
        flipVec (a2Root a) i = a2Root (perm a) i := by decide
      exact fun α => funext (h α)
  preserves_coroots := by
    cases g
    · exact fun _ => rfl
    · have h : ∀ a : Fin 6, ∀ i : Fin 2,
        flipVec (a2Coroot a) i = a2Coroot (perm a) i := by decide
      exact fun α => funext (h α)
  preserves_simple := by cases g <;> decide

private def unitary : PinnedGaloisDatum z2Grp where
  datum := a2PinnedRootDatum
  rho := aut
  rho_one_X := fun _ => rfl
  rho_mul_X := by
    intro g h v
    cases g <;> cases h <;> first | rfl | exact (twice v).symm
  rho_one_Y := fun _ => rfl
  rho_mul_Y := by
    intro g h v
    cases g <;> cases h <;> first | rfl | exact (twice v).symm

private lemma outer :
    ∃ D : PinnedGaloisDatum z2Grp, D.datum = a2PinnedRootDatum ∧
      ∃ v : Fin D.cocharLattice.rank → ℤ, D.cocharLattice.act true v ≠ v := by
  refine ⟨unitary, rfl, a2Root 0, fun h => ?_⟩
  exact (by decide : (-1 : ℤ) ≠ 2) (congrFun h ⟨0, by decide⟩)

local instance cr (K : ValuedField) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a))
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

variable (K : ValuedField)

private lemma addOp (x y : K.Carrier) : K.add x y = x + y := rfl
private lemma negOp (x : K.Carrier) : K.neg x = -x := rfl
private lemma mulOp (x y : K.Carrier) : K.mul x y = x * y := rfl
private lemma oneOp : K.one = 1 := rfl
private lemma zeroOp : K.zero = 0 := rfl

private lemma unitPi : K.varpi * K.inv K.varpi = 1 :=
  K.mul_inv_cancel _ K.varpi_ne_zero

private lemma invPi : K.inv K.varpi ≠ 0 := by
  intro h
  have e := unitPi K
  rw [h, mul_zero] at e
  exact K.zero_ne_one e

private lemma valInv : K.val (K.inv K.varpi) = -1 := by
  have h := K.val_mul _ _ K.varpi_ne_zero (invPi K)
  rw [K.mul_inv_cancel _ K.varpi_ne_zero, K.val_one, K.val_varpi] at h
  omega

private def Bound (n : ℤ) (x : K.Carrier) := x = 0 ∨ n ≤ K.val x

private lemma bAdd {n : ℤ} {x y : K.Carrier} (hx : Bound K n x) (hy : Bound K n y) :
    Bound K n (x + y) := by
  by_cases a : x = 0
  · rwa [a, zero_add]
  by_cases b : y = 0
  · rwa [b, add_zero]
  by_cases c : x + y = 0
  · exact Or.inl c
  exact Or.inr ((le_min (hx.resolve_left a) (hy.resolve_left b)).trans (K.val_add_ge x y a b c))

private lemma bMul {m n : ℤ} {x y : K.Carrier} (hx : Bound K m x) (hy : Bound K n y) :
    Bound K (m+n) (x*y) := by
  by_cases a : x = 0
  · exact Or.inl (by rw [a, zero_mul])
  by_cases b : y = 0
  · exact Or.inl (by rw [b, mul_zero])
  exact Or.inr ((add_le_add (hx.resolve_left a) (hy.resolve_left b)).trans_eq
    (K.val_mul x y a b).symm)

private lemma bNeg {n : ℤ} {x : K.Carrier} (hx : Bound K n x) : Bound K n (-x) := by
  by_cases a : x = 0
  · exact Or.inl (by rw [a, neg_zero])
  exact Or.inr ((hx.resolve_left a).trans_eq (K.val_neg x a).symm)

private lemma nonzeroMul {x y : K.Carrier} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hx
  have e : y * K.inv y = 1 := K.mul_inv_cancel y hy
  calc
    x = x * (y * K.inv y) := by rw [e, mul_one]
    _ = 0 := by rw [← mul_assoc, h, zero_mul]

private lemma squareBound {s x : K.Carrier} {n : ℤ} (hs : s ≠ 0)
    (hn : K.val s = 1 - 2*n) (h : Bound K 0 (s * (x*x))) : Bound K n x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  have hxx := nonzeroMul K hx hx
  have hv := h.resolve_left (nonzeroMul K hs hxx)
  have e : K.val (s * (x*x)) = K.val s + (K.val x + K.val x) :=
    (K.val_mul s _ hs hxx).trans (congrArg (K.val s + ·) (K.val_mul x x hx hx))
  right
  omega

private lemma stdId : isStdHyperspecial K (Mat2.id K) := by
  simp [isStdHyperspecial, Mat2.id, Mat2.det, ValuedField.inO,
    addOp, mulOp, negOp, zeroOp, oneOp, show K.val 1 = 0 from K.val_one]

private lemma stdMul (M N : Mat2 K) (h : isStdHyperspecial K M) (k : isStdHyperspecial K N) :
    isStdHyperspecial K (Mat2.mul M N) := by
  obtain ⟨hm,a,b,c,d⟩ := h
  obtain ⟨hn,e,f,g,i⟩ := k
  have det : (Mat2.mul M N).det = M.det * N.det := by
    simp only [Mat2.det, Mat2.mul, addOp, mulOp, negOp]
    ring
  refine ⟨by rw [det, hm, hn, oneOp, one_mul], ?_, ?_, ?_, ?_⟩
  · exact bAdd K (bMul K a e) (bMul K b g)
  · exact bAdd K (bMul K a f) (bMul K b i)
  · exact bAdd K (bMul K c e) (bMul K d g)
  · exact bAdd K (bMul K c f) (bMul K d i)

private def untwist (M : Mat2 K) : Mat2 K :=
  ⟨M.a, K.inv K.varpi * M.b, K.varpi * M.c, M.d⟩

private lemma twist (M : Mat2 K) :
    isTwistedHyperspecial K M ↔ isStdHyperspecial K (untwist K M) := by
  have e : (untwist K M).det = M.det := by
    simp only [untwist, Mat2.det, addOp, negOp, mulOp]
    rw [mul_mul_mul_comm (K.inv K.varpi) M.b K.varpi M.c,
      mul_comm (K.inv K.varpi) K.varpi, unitPi, one_mul]
  unfold isTwistedHyperspecial isStdHyperspecial
  rw [e] <;> rfl

private lemma twistId : isTwistedHyperspecial K (Mat2.id K) := by
  rw [twist, show untwist K (Mat2.id K) = Mat2.id K by
    simp [untwist, Mat2.id, zeroOp]]
  exact stdId K

private lemma twistMul (M N : Mat2 K) (h : isTwistedHyperspecial K M)
    (k : isTwistedHyperspecial K N) : isTwistedHyperspecial K (Mat2.mul M N) := by
  have e : untwist K (Mat2.mul M N) = Mat2.mul (untwist K M) (untwist K N) := by
    simp only [Mat2.mul, untwist, addOp, mulOp]
    rw [mul_mul_mul_comm (K.inv K.varpi) M.b K.varpi N.c,
      mul_mul_mul_comm K.varpi M.c (K.inv K.varpi) N.b,
      mul_comm (K.inv K.varpi) K.varpi, unitPi, one_mul, one_mul]
    congr 1 <;> ring
  rw [twist, e]
  exact stdMul K _ _ ((twist K M).mp h) ((twist K N).mp k)

private lemma distinct :
    ∃ M : Mat2 K, isTwistedHyperspecial K M ∧ ¬ isStdHyperspecial K M := by
  have u : K.inO 1 := (stdId K).2.1
  have z : K.inO 0 := Or.inl rfl
  refine ⟨⟨1, 0, K.inv K.varpi, 1⟩, ⟨?_, u, ?_, ?_, u⟩, ?_⟩
  · simp [Mat2.det, addOp, mulOp, negOp, oneOp]
  · simpa only [mulOp, mul_zero] using z
  · change K.inO (K.varpi * K.inv K.varpi)
    rwa [unitPi]
  · intro h
    have hv : 0 ≤ K.val (K.inv K.varpi) := h.2.2.2.1.resolve_left (invPi K)
    rw [valInv] at hv
    omega

private lemma conjugate :
    ∃ P : GL2 K, ∀ M : Mat2 K,
      isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M) := by
  let D : Mat2 K := ⟨K.varpi, 0, 0, 1⟩
  have hd : D.det = K.varpi := by simp [D, Mat2.det, addOp, mulOp, negOp]
  let P : GL2 K := ⟨D, by rw [hd]; exact K.varpi_ne_zero⟩
  have hi : P.invMat = ⟨K.inv K.varpi, 0, 0, 1⟩ := by
    have e : P.mat.det = K.varpi := hd
    simp only [GL2.invMat, e]
    simp [P, D, mulOp, negOp, mul_comm (K.inv K.varpi) K.varpi, unitPi]
  refine ⟨P, fun M => ?_⟩
  have he : untwist K (P.conj M) = M := by
    rw [GL2.conj, hi]
    simp [P, D, untwist, Mat2.mul, addOp, mulOp]
    rw [mul_right_comm K.varpi M.a, unitPi, one_mul,
      ← mul_assoc (K.inv K.varpi) K.varpi, mul_comm (K.inv K.varpi) K.varpi, unitPi, one_mul,
      mul_comm M.c (K.inv K.varpi), ← mul_assoc, unitPi, one_mul]
  rw [twist, he]

private lemma obstruction (P : GL2 K) (hp : P.mat.det = K.one) :
    ¬ (∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M)) := by
  intro h
  have u : K.inO 1 := (stdId K).2.1
  have z : K.inO 0 := Or.inl rfl
  let U : Mat2 K := ⟨1, 1, 0, 1⟩
  let L : Mat2 K := ⟨1, 0, 1, 1⟩
  have hu := (h U).mp ⟨by simp [U, Mat2.det, addOp, mulOp, negOp, oneOp], u, u, z, u⟩
  have hl := (h L).mp ⟨by simp [L, Mat2.det, addOp, mulOp, negOp, oneOp], u, z, u, u⟩
  have hi : K.inv P.mat.det = K.one := by
    have e := K.mul_inv_cancel K.one K.zero_ne_one.symm
    rw [K.one_mul] at e
    rw [hp, e]
  have entries :
      (P.conj U).b = P.mat.a * P.mat.a ∧
      (P.conj U).c = -(P.mat.c * P.mat.c) ∧
      (P.conj L).b = -(P.mat.b * P.mat.b) ∧
      (P.conj L).c = P.mat.d * P.mat.d := by
    simp only [GL2.conj, GL2.invMat, hi, Mat2.mul, U, L, addOp, mulOp, negOp, oneOp]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨ea, ec, eb, ed⟩ := entries
  obtain ⟨_, _, ha, hc, _⟩ := hu
  obtain ⟨_, _, hb, hd, _⟩ := hl
  rw [ea, mulOp] at ha
  rw [eb, mulOp, mul_neg] at hb
  rw [ec, mulOp, mul_neg] at hc
  rw [ed, mulOp] at hd
  have lower (x : K.Carrier) (hx : Bound K 0 (K.varpi * (x*x))) : Bound K 0 x :=
    squareBound K K.varpi_ne_zero (by rw [K.val_varpi] <;> decide) hx
  have upper (x : K.Carrier) (hx : Bound K 0 (K.inv K.varpi * (x*x))) : Bound K 1 x :=
    squareBound K (invPi K) (by rw [valInv] <;> decide) hx
  have ad := bMul K (upper _ ha) (lower _ hd)
  have bc := bMul K (upper P.mat.b (by simpa only [neg_neg] using bNeg K (n := 0) hb))
    (lower P.mat.c (by simpa only [neg_neg] using bNeg K (n := 0) hc))
  have det : Bound K 1 P.mat.det := bAdd K ad (bNeg K bc)
  rw [hp] at det
  have bad := det.resolve_left K.zero_ne_one.symm
  rw [K.val_one] at bad
  omega

private def rational : ValuedField where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  val := padicValRat 2
  val_one := padicValRat.one
  val_neg := fun a _ => padicValRat.neg a
  val_mul := fun _ _ h k => padicValRat.mul h k
  val_add_ge := fun _ _ _ _ h => padicValRat.min_le_padicValRat_add h
  varpi := 2
  varpi_ne_zero := by norm_num
  val_varpi := padicValRat.self (p := 2) (by decide)

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_282620.main := by
  refine ⟨exactSeq, connected, ?_, ?_, outer, fun K =>
    ⟨stdId K, stdMul K, twistId K, twistMul K, distinct K, conjugate K, obstruction K⟩,
    ⟨rational⟩⟩
  · refine ⟨⟨fun _ => 1, fun _ => rfl⟩, fun h => ?_⟩
    exact (by decide : (1 : ℤ) ≠ 0) (congrFun h ⟨0, by decide⟩)
  · intro c
    funext i
    have h := congrFun (c.galois_inv true) i
    change -c.vec i = c.vec i at h
    change c.vec i = 0
    omega
