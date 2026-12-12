import OMAStatements.S_mo_57764
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace OMA.S_mo_57764.Sol

private abbrev asRing {A : Type} (R : RingData A) : Ring A :=
  letI : Add A := ⟨R.add⟩
  letI : Neg A := ⟨R.neg⟩
  letI : Mul A := ⟨R.mul⟩
  letI : Zero A := ⟨R.zero⟩
  letI : One A := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
    R.mul_assoc R.one_mul R.mul_one R.left_distrib R.right_distrib

section Powers

variable {A : Type} {R : RingData A} {I : A → Prop}

private theorem powIdeal (hI : TwoSidedIdeal R I) (n : Nat) :
    TwoSidedIdeal R (IdealPow R I n) := by
  let := asRing R
  have closed {k : Nat} {x : A} (hx : IdealPow R I k x) :
      (∀ a, IdealPow R I k (R.mul a x)) ∧ (∀ b, IdealPow R I k (R.mul x b)) := by
    induction hx with
    | zero_deg => exact ⟨fun _ => .zero_deg _, fun _ => .zero_deg _⟩
    | zero_mem k =>
      constructor
      · intro a
        rw [show R.mul a R.zero = R.zero from mul_zero a]
        exact .zero_mem k
      · intro b
        rw [show R.mul R.zero b = R.zero from zero_mul b]
        exact .zero_mem k
    | prod hx hy ih =>
      constructor
      · intro a
        rw [← R.mul_assoc]
        exact .prod (hI.mul_left a hx) hy
      · intro b
        rw [R.mul_assoc]
        exact .prod hx (ih.2 b)
    | add _ _ ihu ihv =>
      constructor
      · intro a
        rw [R.left_distrib]
        exact .add (ihu.1 a) (ihv.1 a)
      · intro b
        rw [R.right_distrib]
        exact .add (ihu.2 b) (ihv.2 b)
    | @neg k u _ ih =>
      constructor
      · intro a
        rw [show R.mul a (R.neg u) = R.neg (R.mul a u) from mul_neg a u]
        exact .neg (ih.1 a)
      · intro b
        rw [show R.mul (R.neg u) b = R.neg (R.mul u b) from neg_mul u b]
        exact .neg (ih.2 b)
  cases n with
  | zero =>
    exact ⟨.zero_deg _, fun {_ _} _ _ => .zero_deg _, fun {_} _ => .zero_deg _,
      fun _ {_} _ => .zero_deg _, fun {_} _ _ => .zero_deg _⟩
  | succ k =>
    exact ⟨.zero_mem k, IdealPow.add, IdealPow.neg,
      fun a {_} hx => (closed hx).1 a, fun {_} b hx => (closed hx).2 b⟩

private theorem powDesc (hI : TwoSidedIdeal R I) {n : Nat} {x : A}
    (hx : IdealPow R I n x) : IdealPow R I n.pred x := by
  induction hx with
  | zero_deg => exact .zero_deg _
  | zero_mem n => exact (powIdeal hI n).zero_mem
  | prod hx hy _ => exact (powIdeal hI _).mul_left _ hy
  | add _ _ ihu ihv => exact (powIdeal hI _).add_mem ihu ihv
  | neg _ ih => exact (powIdeal hI _).neg_mem ih

private theorem powMul (hI : TwoSidedIdeal R I) {m n : Nat} {x y : A}
    (hx : IdealPow R I m x) (hy : IdealPow R I n y) :
    IdealPow R I (m + n) (R.mul x y) := by
  let := asRing R
  induction hx with
  | zero_deg x =>
    rw [Nat.zero_add]
    exact (powIdeal hI n).mul_left x hy
  | zero_mem k =>
    rw [Nat.succ_add, show R.mul R.zero y = R.zero from zero_mul y]
    exact .zero_mem (k + n)
  | prod hx _ ih =>
    rw [Nat.succ_add, R.mul_assoc]
    exact .prod hx ih
  | add _ _ ihu ihv =>
    rw [R.right_distrib]
    rw [Nat.succ_add] at ihu ihv ⊢
    exact .add ihu ihv
  | @neg k u _ ih =>
    rw [Nat.succ_add] at ih
    rw [Nat.succ_add, show R.mul (R.neg u) y = R.neg (R.mul u y) from neg_mul u y]
    exact .neg ih

private theorem powOne {x : A} (hx : I x) : IdealPow R I 1 x := by
  rw [← R.mul_one x]
  exact .prod hx (.zero_deg R.one)

private theorem commPow (hI : TwoSidedIdeal R I) {m n : Nat} {x y : A}
    (hx : IdealPow R I m x) (hy : IdealPow R I n y) :
    IdealPow R I (m + n) (ringComm R x y) := by
  have hyx : IdealPow R I (m + n) (R.mul y x) :=
    Nat.add_comm n m ▸ powMul hI hy hx
  exact (powIdeal hI _).add_mem (powMul hI hx hy) ((powIdeal hI _).neg_mem hyx)

end Powers

private theorem tensorIdentity {A T : Type} (R : RingData A) (TS : TensorSqData R T)
    (g : A) :
    let gb := rsub R g R.one
    TS.add (TS.tmul g g) (TS.neg (TS.tmul R.one R.one)) =
      TS.add (TS.add (TS.tmul gb R.one) (TS.tmul R.one gb)) (TS.tmul gb gb) := by
  intro gb
  let := asRing R
  have hg : g = R.add gb R.one := (sub_add_cancel g (1 : A)).symm
  have hex : TS.tmul g g =
      TS.add (TS.add (TS.add (TS.tmul gb R.one) (TS.tmul R.one gb)) (TS.tmul gb gb))
        (TS.tmul R.one R.one) := by
    calc
      TS.tmul g g = TS.tmul (R.add gb R.one) (R.add gb R.one) := congrArg₂ TS.tmul hg hg
      _ = _ := by
        simp only [TS.tmul_add_left, TS.tmul_add_right]
        rw [← TS.add_assoc (TS.add (TS.tmul gb gb) (TS.tmul gb R.one)),
          TS.add_assoc (TS.tmul gb gb),
          TS.add_comm (TS.tmul gb gb) (TS.add (TS.tmul gb R.one) (TS.tmul R.one gb))]
  rw [hex, TS.add_assoc, TS.add_neg, TS.add_comm _ TS.zero, TS.zero_add]

section Dimension

variable {G A : Type} {gG : Grp G} {R : RingData A} {I : A → Prop}
variable (ι : AugGroupMap gG R I)

private theorem augAdd (g h : G) :
    IdealPow R I 2
      (rsub R (rsub R (ι.toFun (gG.mul g h)) R.one)
        (R.add (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))) := by
  let := asRing R
  rw [ι.map_mul]
  have eq : ι.toFun g * ι.toFun h - 1 - ((ι.toFun g - 1) + (ι.toFun h - 1)) =
      (ι.toFun g - 1) * (ι.toFun h - 1) := by noncomm_ring
  change IdealPow R I 2 (ι.toFun g * ι.toFun h - 1 - ((ι.toFun g - 1) + (ι.toFun h - 1)))
  rw [eq]
  exact .prod (ι.aug_mem g) (powOne (ι.aug_mem h))

private theorem commIdentity (g h : G) :
    rsub R (ι.toFun (grpComm gG g h)) R.one =
      R.mul (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))
        (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) := by
  let := asRing R
  let z := ι.toFun (gG.mul (gG.inv g) (gG.inv h))
  have h₁ : (ι.toFun g * ι.toFun h) * z = ι.toFun (grpComm gG g h) := by
    change R.mul (R.mul (ι.toFun g) (ι.toFun h))
      (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) = _
    simp only [grpComm, ι.map_mul, R.mul_assoc]
  have h₂ : (ι.toFun h * ι.toFun g) * z = 1 := by
    change R.mul (R.mul (ι.toFun h) (ι.toFun g))
      (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) = R.one
    simp only [← ι.map_mul, gG.mul_assoc]
    rw [← gG.mul_assoc g, gG.mul_inv, gG.one_mul, gG.mul_inv, ι.map_one]
  change ι.toFun (grpComm gG g h) - 1 =
    ((ι.toFun g - 1) * (ι.toFun h - 1) - (ι.toFun h - 1) * (ι.toFun g - 1)) * z
  calc
    ι.toFun (grpComm gG g h) - 1 = (ι.toFun g * ι.toFun h) * z - (ι.toFun h * ι.toFun g) * z :=
      congrArg₂ (· - ·) h₁.symm h₂.symm
    _ = _ := by noncomm_ring

private theorem dimOne (hI : TwoSidedIdeal R I) (n : Nat) : DimSubgroup ι n gG.one := by
  unfold DimSubgroup
  rw [ι.map_one, show rsub R R.one R.one = R.zero from R.add_neg R.one]
  exact (powIdeal hI n).zero_mem

private theorem dimMul (hI : TwoSidedIdeal R I) {n : Nat} {g h : G}
    (hg : DimSubgroup ι n g) (hh : DimSubgroup ι n h) : DimSubgroup ι n (gG.mul g h) := by
  let := asRing R
  unfold DimSubgroup
  rw [ι.map_mul]
  have eq : ι.toFun g * ι.toFun h - 1 =
      (ι.toFun g - 1) + ι.toFun g * (ι.toFun h - 1) := by noncomm_ring
  change IdealPow R I n (ι.toFun g * ι.toFun h - 1)
  rw [eq]
  exact (powIdeal hI n).add_mem hg ((powIdeal hI n).mul_left _ hh)

private theorem dimInv (hI : TwoSidedIdeal R I) {n : Nat} {g : G}
    (hg : DimSubgroup ι n g) : DimSubgroup ι n (gG.inv g) := by
  let := asRing R
  let a := ι.toFun g
  let b := ι.toFun (gG.inv g)
  have hab : a * b = 1 := by
    change R.mul (ι.toFun g) (ι.toFun (gG.inv g)) = R.one
    rw [← ι.map_mul, gG.mul_inv, ι.map_one]
  have eq : b - 1 = -((a - 1) * b) := by
    rw [sub_mul, hab, one_mul, neg_sub]
  change IdealPow R I n (b - 1)
  rw [eq]
  exact (powIdeal hI n).neg_mem ((powIdeal hI n).mul_right b hg)

private theorem lowerDim (hI : TwoSidedIdeal R I) {n : Nat} {g : G}
    (hg : LowerCentral gG n g) : DimSubgroup ι n g := by
  induction hg with
  | deg_one g => exact powOne (ι.aug_mem g)
  | one_mem n => exact dimOne ι hI (n + 1)
  | @comm n g h _ ih =>
    unfold DimSubgroup
    rw [commIdentity ι]
    have hc := commPow hI (powOne (ι.aug_mem g)) ih
    rw [Nat.add_comm 1 n] at hc
    exact (powIdeal hI (n + 1)).mul_right _ hc
  | mul _ _ ihu ihv => exact dimMul ι hI ihu ihv
  | inv _ ih => exact dimInv ι hI ih

private theorem bracketMod (hI : TwoSidedIdeal R I) (m n : Nat) (g h : G)
    (hg : DimSubgroup ι m g) (hh : DimSubgroup ι n h) :
    IdealPow R I (m + n + 1)
      (rsub R (rsub R (ι.toFun (grpComm gG g h)) R.one)
        (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))) := by
  let := asRing R
  let c := ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)
  let z := ι.toFun (gG.mul (gG.inv g) (gG.inv h))
  rw [commIdentity ι]
  change IdealPow R I (m + n + 1) (c * z - c)
  rw [show c * z - c = c * (z - 1) by rw [mul_sub, mul_one]]
  exact powMul hI (commPow hI hg hh) (powOne (ι.aug_mem _))

private theorem involDim (hI : TwoSidedIdeal R I) (half : A)
    (hhalf : R.mul half (R.add R.one R.one) = R.one)
    (x : G) (hx : gG.mul x x = gG.one) (m : Nat) : DimSubgroup ι m x := by
  let := asRing R
  let a := ι.toFun x
  let u := a - 1
  have hs : a * a = 1 := by
    change R.mul (ι.toFun x) (ι.toFun x) = R.one
    rw [← ι.map_mul, hx, ι.map_one]
  have ht : half + half = 1 := by
    change half * (1 + 1) = 1 at hhalf
    simpa only [mul_add, mul_one] using hhalf
  have h : u + u = (a * a - 1) - u * u := by
    dsimp only [u]
    noncomm_ring
  rw [hs, sub_self, zero_sub] at h
  have hu : u = -(half * (u * u)) := by
    calc
      u = (half + half) * u := by rw [ht, one_mul]
      _ = -(half * (u * u)) := by rw [add_mul, ← mul_add, h, mul_neg]
  induction m with
  | zero => exact .zero_deg _
  | succ k ih =>
    have hp : IdealPow R I (k + 1) (u * u) := .prod (ι.aug_mem x) ih
    change IdealPow R I (k + 1) u
    rw [hu]
    exact (powIdeal hI _).neg_mem ((powIdeal hI _).mul_left half hp)

private theorem generatedDim (hI : TwoSidedIdeal R I) (half : A)
    (hhalf : R.mul half (R.add R.one R.one) = R.one)
    {g : G} (hg : GenByInvolutions gG g) : DimSubgroup ι 2 g := by
  induction hg with
  | one => exact dimOne ι hI 2
  | invol hx => exact involDim ι hI half hhalf _ hx 2
  | mul _ _ ihu ihv => exact dimMul ι hI ihu ihv

end Dimension

private theorem heisComm (x y : Heis) :
    grpComm heisGrp x y = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  cases x
  cases y
  unfold grpComm heisGrp
  dsimp
  congr 1 <;> ring

private theorem heisLowerTwo {n : Nat} {g : Heis} (hg : LowerCentral heisGrp n g) :
    n = 2 → g.a = 0 ∧ g.b = 0 := by
  induction hg with
  | deg_one _ => intro h; omega
  | one_mem _ => exact fun _ => ⟨rfl, rfl⟩
  | comm _ _ => intro _; rw [heisComm]; exact ⟨rfl, rfl⟩
  | mul _ _ ihu ihv =>
    intro h
    obtain ⟨ha, hb⟩ := ihu h
    obtain ⟨hc, hd⟩ := ihv h
    simp [heisGrp, ha, hb, hc, hd]
  | inv _ ih =>
    intro h
    obtain ⟨ha, hb⟩ := ih h
    simp [heisGrp, ha, hb]

private theorem heisLowerThree {n : Nat} {g : Heis} (hg : LowerCentral heisGrp n g) :
    n = 3 → g = heisGrp.one := by
  induction hg with
  | deg_one _ => intro h; omega
  | one_mem _ => exact fun _ => rfl
  | @comm k x y hy _ =>
    intro hk
    have hz := heisLowerTwo hy (show k = 2 by omega)
    rw [heisComm, hz.1, hz.2, Int.mul_zero, Int.zero_mul]
    rfl
  | mul _ _ ihu ihv =>
    intro h
    rw [ihu h, ihv h, heisGrp.mul_one]
  | inv _ ih =>
    intro h
    rw [ih h]
    rfl

end OMA.S_mo_57764.Sol

open OMA.S_mo_57764 OMA.S_mo_57764.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_57764.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A R I hI
    refine ⟨powIdeal hI, ?_, ?_, fun _ => tensorIdentity R, ?_⟩
    · intro n x hx
      exact powDesc hI hx
    · intro m n x y hx hy
      exact powMul hI hx hy
    · intro G gG ι g h
      exact augAdd ι g h
  · intro G A gG R I hI ι
    exact ⟨commIdentity ι, fun _ _ _ hg => lowerDim ι hI hg, bracketMod ι hI⟩
  · intro G A gG R I hI ι half hhalf
    exact ⟨fun x hx m _ => involDim ι hI half hhalf x hx m,
      fun _ hg => generatedDim ι hI half hhalf hg⟩
  · have hc : grpComm heisGrp heisX heisY = heisZ := by
      rw [heisComm]
      rfl
    refine ⟨hc, ?_, ?_, fun _ hg => heisLowerThree hg rfl⟩
    · intro h
      cases h
    · rw [← hc]
      exact LowerCentral.comm (LowerCentral.deg_one heisY)
