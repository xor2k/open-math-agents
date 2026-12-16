import OMAStatements.S_mo_506042
import Mathlib

open OMA.S_mo_506042
namespace GysinProof

def groupOf (A : Type) [AddCommGroup A] : AbGroup :=
  ⟨A, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩

abbrev P := groupOf ℤ
abbrev B := groupOf (ℤ × ℤ)

def ident (A : AbGroup) : AbHom A A := ⟨id, rfl, fun _ _ => rfl⟩
def inc : AbHom P B := ⟨fun x => (x, 0), rfl, fun _ _ => rfl⟩
def fstH : AbHom B P := ⟨Prod.fst, rfl, fun _ _ => rfl⟩
def sndH : AbHom B P := ⟨Prod.snd, rfl, fun _ _ => rfl⟩
def proj : AbHom B B := ⟨fun x => (0, x.2), rfl, fun _ _ => rfl⟩

def model : QuillenGysinSetup where
  hPt _ := P
  hBZ _ := B
  hDL _ := B
  hSL _ := B
  hPairL _ := B
  hD0 _ := P
  hS0 _ := B
  hPair0 _ := P
  onePt := (1 : ℤ)
  mul0Pt _ _ x := x
  one_mul0Pt _ _ := rfl
  mul0BZ _ _ x := (x.1, 0)
  mul2BZ _ _ x := (0, x.2)
  relMulL _ _ x := x
  relMul0 _ _ x := x
  cStar _ := inc
  pStar _ := fstH
  pStar_cStar _ _ := rfl
  piDL _ := ident B
  zL _ := ident B
  zL_piDL _ _ := rfl
  piDL_zL _ _ := rfl
  iL _ := ⟨fun x => (x.1, 0), rfl, fun _ _ => rfl⟩
  jL _ := proj
  deltaL _ := ⟨fun x => (x.2, 0), rfl, fun _ _ => rfl⟩
  bL _ := fstH
  bL_section _ _ := rfl
  piD0 _ := ident P
  z0 _ := ident P
  z0_piD0 _ _ := rfl
  piD0_z0 _ _ := rfl
  i0 _ := inc
  j0 _ := ⟨fun _ => (0 : ℤ), rfl, fun _ _ => rfl⟩
  delta0 _ := sndH
  b0 _ := fstH
  b0_section _ _ := rfl
  pTildePairStar _ := fstH
  uL := (1, 1)
  u0 := (1 : ℤ)
  thom_natural := rfl
  thomInvL _ := ident B
  thomInvL_left _ _ := rfl
  thomInvL_right _ _ := rfl
  thomInv0 _ := ident P
  thomInv0_left _ _ := rfl
  thomInv0_right _ _ := rfl
  zL_jL_relMulL _ _ _ := rfl
  deltaL_iL _ _ := rfl
  exact_L_at_Pair := by
    intro q w
    constructor
    · intro h
      exact ⟨(0, w.1), Prod.ext rfl (congrArg Prod.snd h).symm⟩
    · rintro ⟨s, rfl⟩
      rfl
  exact_0_at_S0 := by
    intro q s
    constructor
    · intro h
      exact ⟨s.1, Prod.ext rfl h.symm⟩
    · rintro ⟨d, rfl⟩
      rfl
  exact_0_at_Pair _ w := ⟨fun _ => ⟨(0, w), rfl⟩, fun _ => rfl⟩
  i0_j0 _ _ := rfl
  pPush _ := inc
  pDPush _ := inc
  pTildePush _ := inc
  pSPush _ := ident B
  divK := (1, 0)
  proj_pPush _ _ _ := rfl
  proj_pTildePush _ _ _ := rfl
  base_change _ _ := rfl
  push_delta _ _ := rfl
  quillen_torsor_one := rfl
  pSPush_reduced_maps _ _ h := h
  pSPush_reduced_surj _ t h := ⟨t, h, rfl⟩

lemma nontriv : model.eulerClass ≠ (model.hBZ 2).zero ∧
    model.divK ≠ (model.hBZ 0).zero := by
  change ((0, 1) : ℤ × ℤ) ≠ (0, 0) ∧ ((1, 0) : ℤ × ℤ) ≠ (0, 0)
  decide

lemma recover {A : AbGroup} (a b : A.Carrier) (h : A.add (A.neg a) b = A.zero) :
    b = a := by
  have e := congrArg (A.add a) h
  rw [← A.add_assoc, A.add_comm a, A.neg_add_cancel, A.zero_add,
    A.add_comm, A.zero_add] at e
  exact e

lemma diff {A B : AbGroup} (f : AbHom A B) (a b : A.Carrier)
    (h : f.toFun a = f.toFun b) :
    f.toFun (A.add (A.neg a) b) = B.zero := by
  rw [f.map_add, ← h, ← f.map_add, A.neg_add_cancel, f.map_zero]

lemma reduce {A B C : AbGroup} (b : AbHom A B) (d : AbHom A C)
    (i : B.Carrier → A.Carrier) (bi : ∀ x, b.toFun (i x) = x)
    (di : ∀ x, d.toFun (i x) = C.zero) (s : A.Carrier) :
    ∃ t, b.toFun t = B.zero ∧ d.toFun t = d.toFun s := by
  let a := i (b.toFun s)
  refine ⟨A.add (A.neg a) s, diff b a s (bi _), ?_⟩
  have h := diff d a A.zero ((di _).trans d.map_zero.symm)
  rw [A.add_comm, A.zero_add] at h
  rw [d.map_add, h, C.zero_add]

variable (S : QuillenGysinSetup) (q : ℤ)

lemma push (x : (S.hPt q).Carrier) :
    (S.pPush q).toFun x = S.mul0BZ q S.divK ((S.cStar q).toFun x) := by
  rw [← S.quillen_torsor_one, ← S.proj_pPush, S.one_mul0Pt, S.pStar_cStar]

lemma square (s : (S.hS0 (q+1)).Carrier) :
    S.gysinBoundaryL q ((S.pSPush (q+1)).toFun s) =
      (S.pPush q).toFun (S.gysinBoundary0 q s) := by
  unfold QuillenGysinSetup.gysinBoundaryL QuillenGysinSetup.gysinBoundary0
  rw [← S.push_delta]
  have h (x : (S.hPt q).Carrier) := S.proj_pTildePush q S.uL ((S.piD0 q).toFun x)
  simp only [S.thom_natural, S.base_change] at h
  have e := h ((S.thomInv0 q).toFun ((S.delta0 q).toFun s))
  rw [S.thomInv0_right] at e
  rw [e, S.thomInvL_left]

lemma section0 (d : (S.hD0 q).Carrier) :
    (S.b0 q).toFun ((S.i0 q).toFun d) = (S.z0 q).toFun d := by
  have h := S.b0_section q ((S.z0 q).toFun d)
  rw [S.piD0_z0] at h
  exact h

lemma ker (d : (S.hD0 q).Carrier)
    (h : (S.b0 q).toFun ((S.i0 q).toFun d) = (S.hPt q).zero) :
    d = (S.hD0 q).zero := by
  rw [section0] at h
  exact (S.piD0_z0 q d).symm.trans ((congrArg (S.piD0 q).toFun h).trans (S.piD0 q).map_zero)

lemma susp (x : (S.hPt q).Carrier) :
    ∃ u : (S.hS0 (q+1)).Carrier,
      ((S.b0 (q+1)).toFun u = (S.hPt (q+1)).zero ∧ S.gysinBoundary0 q u = x) ∧
      ∀ v, (S.b0 (q+1)).toFun v = (S.hPt (q+1)).zero →
        S.gysinBoundary0 q v = x → v = u := by
  let w := S.relMul0 q S.u0 ((S.piD0 q).toFun x)
  have hj := ker S (q+2) ((S.j0 (q+2)).toFun w) (by rw [S.i0_j0, AbHom.map_zero])
  obtain ⟨s, hs⟩ := (S.exact_0_at_Pair q w).mp hj
  obtain ⟨u, hu, du⟩ := reduce (S.b0 (q+1)) (S.delta0 q)
    (fun z => (S.i0 (q+1)).toFun ((S.piD0 (q+1)).toFun z))
    (S.b0_section _) (fun z => (S.exact_0_at_S0 q _).mpr ⟨_, rfl⟩) s
  have eu := du.trans hs
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · unfold QuillenGysinSetup.gysinBoundary0
    rw [eu]
    exact S.thomInv0_left q x
  · intro v hv ev
    unfold QuillenGysinSetup.gysinBoundary0 at ev
    have dv : (S.delta0 q).toFun v = w := by
      unfold w
      rw [← ev, S.thomInv0_right]
    obtain ⟨d, hd⟩ := (S.exact_0_at_S0 q _).mp (diff (S.delta0 q) u v (eu.trans dv.symm))
    have hb := diff (S.b0 (q+1)) u v (hu.trans hv.symm)
    rw [← hd] at hb
    apply recover u v
    rw [← hd, ker S _ d hb, AbHom.map_zero]

variable (R : CommRingData)

lemma mz (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have e := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at e
  exact e.symm

lemma zm (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mz]

lemma az (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma series (F : FormalGroupLaw R) (k : ℕ) :
    kSeries R F k 0 = R.zero ∧ kSeries R F k 1 = natCast R k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp [kSeries, fpsEvalFGL, sumTo, fpsPow, fpsMul, fpsOne, fpsVar,
      F.coeff_zero_zero, F.coeff_one_zero, F.coeff_zero_one,
      mz, zm, R.one_mul, R.zero_add, az, ih.1, ih.2, natCast,
      show ∀ a, R.mul a R.one = a from fun a => (R.mul_comm _ _).trans (R.one_mul _)]
    exact R.add_comm _ _

lemma shift (g : FPS R) (n : ℕ) :
    fpsMul R (fpsVar R) g (n+1) = g n := by
  have aux (m : ℕ) (f : FPS R) : sumTo R (fun i => R.mul (fpsVar R i) (f i)) (m+1) = f 1 := by
    induction m with
    | zero => simp [sumTo, fpsVar, zm, R.one_mul, R.zero_add]
    | succ m ih =>
      rw [sumTo, ih]
      exact (congrArg (R.add (f 1)) (zm R (f (m+2)))).trans (az R _)
  exact aux n (fun i => g (n+1-i))

lemma splitMul (a g : FPS R) (n : ℕ) :
    fpsMul R a g (n+1) =
      R.add (R.mul (g 0) (a (n+1))) (fpsMul R a (fun i => g (i+1)) n) := by
  unfold fpsMul
  rw [sumTo, Nat.sub_self, R.add_comm, R.mul_comm (a (n+1))]
  congr 1
  have aux (m : ℕ) (hm : m ≤ n) :
      sumTo R (fun i => R.mul (a i) (g (n+1-i))) m =
      sumTo R (fun i => R.mul (a i) (g (n-i+1))) m := by
    induction m with
    | zero => simp [sumTo]
    | succ m ih =>
      rw [sumTo, sumTo,
        ih (by omega), show n+1-(m+1) = n-(m+1)+1 by omega]
  exact aux n le_rfl

end GysinProof

open GysinProof

theorem OMA.solution : type_of% @OMA.S_mo_506042.main := by
  refine ⟨?_, ?_, fun _ _ => ⟨model, nontriv⟩, ?_⟩
  · intro S q
    refine ⟨push S q, susp S q, ?_⟩
    intro x u _ hu
    rw [square, hu, push]
  · intro S q y
    unfold QuillenGysinSetup.eulerClass
    rw [← S.zL_jL_relMulL]
    let w := S.relMulL q S.uL ((S.piDL q).toFun y)
    constructor
    · intro h
      have hj : (S.jL (q+2)).toFun w = (S.hDL (q+2)).zero := by
        exact (S.piDL_zL _ _).symm.trans
          ((congrArg (S.piDL (q+2)).toFun h).trans (S.piDL _).map_zero)
      obtain ⟨s, hs⟩ := (S.exact_L_at_Pair q w).mp hj
      obtain ⟨t, ht, dt⟩ := reduce (S.bL (q+1)) (S.deltaL q)
        (fun z => (S.iL (q+1)).toFun ((S.piDL (q+1)).toFun ((S.cStar (q+1)).toFun z)))
        (S.bL_section _) (fun _ => S.deltaL_iL q _) s
      obtain ⟨u, _, hu⟩ := S.pSPush_reduced_surj _ t ht
      refine ⟨S.gysinBoundary0 q u, ?_⟩
      rw [← push, ← square, hu]
      unfold QuillenGysinSetup.gysinBoundaryL
      rw [dt, hs]
      exact S.thomInvL_left q y
    · rintro ⟨x, hx⟩
      obtain ⟨u, ⟨_, hu⟩, _⟩ := susp S q x
      have e := square S q u
      rw [hu, push, hx] at e
      unfold QuillenGysinSetup.gysinBoundaryL at e
      rw [← e, S.thomInvL_right, (S.exact_L_at_Pair q _).mpr ⟨_, rfl⟩, AbHom.map_zero]
  · intro R F k
    obtain ⟨h0, h1⟩ := series R F k
    refine ⟨?_, h1, ?_⟩
    · funext n
      cases n with
      | zero => exact h0.trans (zm R _).symm
      | succ n => exact (shift R (dividedKSeries R F k) n).symm
    · intro f
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨g 0, fun i => g (i+1), ?_⟩
        funext n
        exact (shift R f n).symm.trans
          ((congrFun hg (n+1)).trans (splitMul R _ g n))
      · rintro ⟨c, h, rfl⟩
        let g : FPS R := fun n => Nat.casesOn n c h
        refine ⟨g, ?_⟩
        funext n
        cases n with
        | zero =>
          simp [fpsMul, fpsVar, sumTo, h0, zm]
        | succ n =>
          rw [shift, splitMul R (kSeries R F k) g]
          rfl
