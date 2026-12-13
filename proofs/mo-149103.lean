import OMAStatements.S_mo_149103
import Mathlib

open OMA.S_mo_149103
open scoped BigOperators

namespace JetProof

private abbrev commRingOf {R : Type} {z o : R} {a : R → R → R}
    {s : R → R} {p : R → R → R} (h : IsCommRing R z o a s p) : CommRing R := by
  letI : Zero R := ⟨z⟩
  letI : One R := ⟨o⟩
  letI : Add R := ⟨a⟩
  letI : Neg R := ⟨s⟩
  letI : Mul R := ⟨p⟩
  exact CommRing.ofMinimalAxioms h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private theorem sum_eq {R : Type} [AddCommMonoid R] (n : ℕ) (f : Fin n → R) :
    finSum 0 (· + ·) n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

variable {R : Type} [CommRing R]

private noncomputable def cut (n : ℕ) (f : PowerSeries R) : JetRing R n :=
  fun i => PowerSeries.coeff i.val f

private def liftJet {n : ℕ} (f : JetRing R n) : PowerSeries R :=
  PowerSeries.mk fun i => if h : i < n then f ⟨i, h⟩ else 0

private theorem cut_lift {n : ℕ} (f : JetRing R n) : cut n (liftJet f) = f := by
  funext i
  simp [cut, liftJet, i.isLt]

private theorem cut_zero (n : ℕ) : cut n (0 : PowerSeries R) = jetZero 0 n := by
  funext i
  simp [cut, jetZero]

private theorem cut_one (n : ℕ) : cut n (1 : PowerSeries R) = jetOne 0 1 n := by
  funext i
  simp [cut, jetOne, PowerSeries.coeff_one]

private theorem cut_add (n : ℕ) (f g : PowerSeries R) :
    cut n (f + g) = jetAdd (· + ·) (cut n f) (cut n g) := by
  funext i
  simp [cut, jetAdd]

private theorem cut_neg (n : ℕ) (f : PowerSeries R) :
    cut n (-f) = jetNeg Neg.neg (cut n f) := by
  funext i
  simp [cut, jetNeg]

private theorem cut_mul (n : ℕ) (f g : PowerSeries R) :
    cut n (f * g) = jetMul 0 (· + ·) (· * ·) (cut n f) (cut n g) := by
  funext i
  simp only [cut, jetMul, sum_eq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem jetAxioms (n : ℕ) :
    IsCommRing (JetRing R n) (jetZero 0 n) (jetOne 0 1 n)
      (jetAdd (· + ·)) (jetNeg Neg.neg) (jetMul 0 (· + ·) (· * ·)) := by
  unfold IsCommRing
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    rw [← cut_lift a, ← cut_lift b, ← cut_lift c, ← cut_add, ← cut_add,
      ← cut_add, ← cut_add, add_assoc]
  · intro a b
    rw [← cut_lift a, ← cut_lift b, ← cut_add, ← cut_add, add_comm]
  · intro a
    rw [← cut_lift a, ← cut_zero, ← cut_add, zero_add]
  · intro a
    rw [← cut_lift a, ← cut_neg, ← cut_add, neg_add_cancel, cut_zero]
  · intro a b c
    rw [← cut_lift a, ← cut_lift b, ← cut_lift c, ← cut_mul, ← cut_mul,
      ← cut_mul, ← cut_mul, mul_assoc]
  · intro a b
    rw [← cut_lift a, ← cut_lift b, ← cut_mul, ← cut_mul, mul_comm]
  · intro a
    rw [← cut_lift a, ← cut_one, ← cut_mul, one_mul]
  · intro a b c
    rw [← cut_lift a, ← cut_lift b, ← cut_lift c, ← cut_add, ← cut_mul,
      ← cut_mul, ← cut_mul, ← cut_add, mul_add]

private noncomputable local instance jetRing (n : ℕ) : CommRing (JetRing R n) :=
  commRingOf (jetAxioms (R := R) n)

private noncomputable def cutHom (n : ℕ) : PowerSeries R →+* JetRing R n where
  toFun := cut n
  map_zero' := cut_zero n
  map_one' := cut_one n
  map_add' := cut_add (R := R) n
  map_mul' := cut_mul (R := R) n

private def ev (n : ℕ) : JetRing R (n + 1) →+* R where
  toFun := jetEval0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    change 0 + f ⟨0, _⟩ * g ⟨0, _⟩ = _
    exact zero_add _

private noncomputable def cn (n : ℕ) : R →+* JetRing R (n + 1) :=
  (cutHom (n + 1)).comp PowerSeries.C

@[simp] private theorem cn_apply (n : ℕ) (a : R) : cn n a = jetConst 0 n a := by
  funext i
  simp [cn, cutHom, cut, jetConst, PowerSeries.coeff_C]

@[simp] private theorem ev_apply (n : ℕ) (f : JetRing R (n + 1)) :
    ev n f = jetEval0 f := rfl

@[simp] private theorem ev_cn (n : ℕ) (a : R) : ev n (cn n a) = a := by
  simp [jetEval0, jetConst]

private def tr (n : ℕ) : JetRing R (n + 1) →+* JetRing R n where
  toFun := jetTrunc
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem homAxioms {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom 0 1 (· + ·) (· * ·) 0 1 (· + ·) (· * ·) f :=
  ⟨map_zero f, map_one f, map_add f, map_mul f⟩

private theorem jetHoms (R : Type) [CommRing R] (n : ℕ) :
    IsRingHom (jetZero 0 (n + 1)) (jetOne 0 1 (n + 1)) (jetAdd (· + ·))
      (jetMul 0 (· + ·) (· * ·)) 0 1 (· + ·) (· * ·) (@jetEval0 R n) ∧
    IsRingHom (0 : R) 1 (· + ·) (· * ·) (jetZero 0 (n + 1)) (jetOne 0 1 (n + 1))
      (jetAdd (· + ·)) (jetMul 0 (· + ·) (· * ·)) (jetConst 0 n) ∧
    (∀ a : R, jetEval0 (jetConst 0 n a) = a) ∧
    IsRingHom (jetZero 0 (n + 1)) (jetOne 0 1 (n + 1)) (jetAdd (· + ·))
      (jetMul 0 (· + ·) (· * ·)) (jetZero 0 n) (jetOne 0 1 n) (jetAdd (· + ·))
      (jetMul 0 (· + ·) (· * ·)) (@jetTrunc R n) := by
  refine ⟨homAxioms (ev n), ?_, fun a => by simpa using ev_cn n a, homAxioms (tr n)⟩
  have hc : ⇑(cn (R := R) n) = jetConst 0 n := funext (cn_apply n)
  rw [← hc]
  exact homAxioms (cn (R := R) n)

private theorem jetUnit (n : ℕ) (f : JetRing R (n + 1)) :
    (∃ g : JetRing R (n + 1), f * g = 1) ↔ (∃ a : R, ev n f * a = 1) := by
  simp only [← isUnit_iff_exists_inv]
  refine ⟨IsUnit.map (ev n), fun h => ?_⟩
  have h₀ : IsUnit (PowerSeries.constantCoeff (liftJet f)) := by
    simpa [liftJet, jetEval0, ← PowerSeries.coeff_zero_eq_constantCoeff] using
      (show IsUnit (jetEval0 f) from h)
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr h₀
  have hp := hu.map (cutHom (n + 1))
  change IsUnit (cut (n + 1) (liftJet f)) at hp
  rwa [cut_lift] at hp

private abbrev mm {A : Type} [CommRing A] := @matMul A (· + ·) (· * ·)
private abbrev ma {A : Type} [CommRing A] := @matAdd A (· + ·)
private abbrev mi {A : Type} [CommRing A] := @matInv A Neg.neg
private abbrev eye (A : Type) [CommRing A] : Mat2 A := matOne 0 1
private abbrev det {A : Type} [CommRing A] := @matDet A (· + ·) Neg.neg (· * ·)
private abbrev sl {A : Type} [CommRing A] := @IsSL2 A 1 (· + ·) Neg.neg (· * ·)
private abbrev root {A : Type} [CommRing A] := @InElemSL2 A 0 1 (· + ·) (· * ·)

private theorem mm_assoc (a b c : Mat2 R) : mm (mm a b) c = mm a (mm b c) := by
  simp only [mm, matMul, Prod.ext_iff, Mat2]
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> ring

private theorem mm_eye (a : Mat2 R) : mm a (eye R) = a := by
  simp [mm, matMul, matOne]
  rfl

private theorem eye_mm (a : Mat2 R) : mm (eye R) a = a := by
  simp [mm, matMul, matOne]
  rfl

private theorem det_mm (a b : Mat2 R) : det (mm a b) = det a * det b := by
  simp only [mm, det, matMul, matDet]
  ring

private theorem det_mi (a : Mat2 R) : det (mi a) = det a := by
  simp only [mi, det, matDet, matInv]
  ring

private theorem mi_mm (a : Mat2 R) (h : sl a) : mm (mi a) a = eye R := by
  change det a = 1 at h
  simp only [mm, mi, eye, matMul, matInv, matOne, Prod.ext_iff, Mat2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h]
    simp only [det, matDet]
    ring
  · ring
  · ring
  · rw [← h]
    simp only [det, matDet]
    ring

private theorem mm_mi (a : Mat2 R) (h : sl a) : mm a (mi a) = eye R := by
  have hh : sl (mi a) := (det_mi a).trans h
  have he : mi (mi a) = a := by
    simp [mi, matInv]
    rfl
  simpa only [he] using mi_mm (mi a) hh

private theorem map_mm {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a b : Mat2 A) : matMap f (mm a b) = mm (matMap f a) (matMap f b) := by
  simp [mm, matMap, matMul]
  rfl

private theorem map_mi {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : Mat2 A) : matMap f (mi a) = mi (matMap f a) := by
  simp [mi, matMap, matInv]
  rfl

private theorem map_det {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : Mat2 A) : det (matMap f a) = f (det a) := by
  simp [det, matMap, matDet]

private theorem map_sl {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) {a : Mat2 A} (h : sl a) : sl (matMap f a) := by
  change det a = 1 at h
  show det (matMap f a) = 1
  rw [map_det, h, map_one]

private theorem map_ev_cn (n : ℕ) (g : Mat2 R) :
    matMap (ev n) (matMap (cn n) g) = g := by
  simp only [matMap, ev_cn]
  rfl

private theorem splitJet (n : ℕ) (M : Mat2 (JetRing R (n + 1))) (h : sl M) :
    ∃ g : Mat2 R, ∃ u : Mat2 (JetRing R (n + 1)),
      sl g ∧ sl u ∧ matMap (ev n) u = eye R ∧
      M = mm (matMap (cn n) g) u ∧
      ∀ g' u', sl g' → sl u' → matMap (ev n) u' = eye R →
        M = mm (matMap (cn n) g') u' → g' = g ∧ u' = u := by
  let g := matMap (ev n) M
  let c := matMap (cn n) g
  have hg : sl g := map_sl (ev n) h
  have hc : sl c := map_sl (cn n) hg
  have hd : det M = 1 := h
  refine ⟨g, mm (mi c) M, hg, ?_, ?_, ?_, ?_⟩
  · show det (mm (mi c) M) = 1
    rw [det_mm, det_mi, hd, mul_one]
    exact hc
  · rw [map_mm, map_mi, show matMap (ev n) c = g from map_ev_cn n g]
    exact mi_mm g hg
  · rw [← mm_assoc, mm_mi c hc, eye_mm]
  · intro g' u' _ _ hu' he
    have hg' := congrArg (matMap (ev n)) he
    rw [map_mm, map_ev_cn, hu', mm_eye] at hg'
    refine ⟨hg'.symm, ?_⟩
    rw [← hg'] at he
    change M = mm c u' at he
    rw [he, ← mm_assoc, mi_mm c hc, eye_mm]

private theorem normalJet (n : ℕ) (M u : Mat2 (JetRing R (n + 1)))
    (hM : sl M) (hu : sl u) (he : matMap (ev n) u = eye R) :
    sl (mm (mm M u) (mi M)) ∧ matMap (ev n) (mm (mm M u) (mi M)) = eye R := by
  have hMd : det M = 1 := hM
  have hud : det u = 1 := hu
  constructor
  · show det (mm (mm M u) (mi M)) = 1
    rw [det_mm, det_mm, det_mi, hMd, hud, mul_one, mul_one]
  · rw [map_mm, map_mm, map_mi, he, mm_eye]
    exact mm_mi _ (map_sl (ev n) hM)

private theorem root_of_pivot (M : Mat2 R) (h : sl M) (u : R) (hu : M.1 * u = 1) :
    root M := by
  rcases M with ⟨a, b, c, d⟩
  change a * u = 1 at hu
  have hd : a * d + -(b * c) = 1 := h
  have hd' : d = u + c * u * b := by
    linear_combination u * hd - d * hu
  let D : Mat2 R := (a, 0, 0, u)
  have he : mm (elemPos 0 1 (a - 1))
      (mm (elemNeg 0 1 1) (mm (elemPos 0 1 (u - 1))
        (mm (elemNeg 0 1 (-a)) (eye R)))) = D := by
    simp only [mm, eye, matMul, elemPos, elemNeg, matOne, D, Prod.ext_iff, Mat2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -a * hu
    · linear_combination hu
    · linear_combination -hu
    · ring
  have hD : root D := he ▸
    InElemSL2.mulPos _ _ (InElemSL2.mulNeg _ _ (InElemSL2.mulPos _ _
      (InElemSL2.mulNeg _ _ InElemSL2.one)))
  have hf : mm (elemNeg 0 1 (c * u)) (mm (elemPos 0 1 (b * a)) D) = (a,b,c,d) := by
    simp only [mm, matMul, elemPos, elemNeg, D, Prod.ext_iff, Mat2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · linear_combination b * hu
    · linear_combination c * hu
    · rw [hd']
      linear_combination (b * c * u) * hu
  exact hf ▸ InElemSL2.mulNeg _ _ (InElemSL2.mulPos _ _ hD)

private theorem generateJet (n : ℕ) (M : Mat2 (JetRing R (n + 1)))
    (hf : IsField R 0 1 (· + ·) Neg.neg (· * ·)) (h : sl M) : root M := by
  obtain ⟨_, hne, hfield⟩ := hf
  rcases hfield (ev n M.1) with ha | ⟨v, hv⟩
  · have hc : ev n M.2.2.1 ≠ 0 := by
      intro hz
      have hh : det (matMap (ev n) M) = 1 := map_sl (ev n) h
      change ev n M.1 * ev n M.2.2.2 + -(ev n M.2.1 * ev n M.2.2.1) = 1 at hh
      simp only [ha, hz, zero_mul, mul_zero, neg_zero, add_zero] at hh
      exact hne hh.symm
    obtain ⟨v, hv⟩ := (hfield _).resolve_left hc
    let P := mm (elemPos 0 1 1) M
    have hp : sl P := by
      have hm : det M = 1 := h
      show det (mm (elemPos 0 1 1) M) = 1
      rw [det_mm, hm, mul_one]
      simp [det, matDet, elemPos]
    have huv : ev n P.1 * v = 1 := by
      change ev n (1 * M.1 + 1 * M.2.2.1) * v = 1
      simpa only [one_mul, map_add, ha, zero_add] using hv
    obtain ⟨w, hw⟩ := (jetUnit n P.1).2 ⟨v, huv⟩
    have he : mm (elemPos 0 1 (-1)) P = M := by
      simp [P, mm, matMul, elemPos]
      rfl
    exact he ▸ InElemSL2.mulPos _ _ (root_of_pivot P hp w hw)
  · obtain ⟨w, hw⟩ := (jetUnit n M.1).2 ⟨v, hv⟩
    exact root_of_pivot M h w hw

private noncomputable def term (m : ℕ) : R →+ JetRing R (m + 1) :=
  (cutHom (m + 1)).toAddMonoidHom.comp (PowerSeries.monomial (R := R) m).toAddMonoidHom

private theorem term_apply (m : ℕ) (a : R) : term m a = jetTerm 0 m a := by
  funext i
  simp [term, cutHom, cut, jetTerm, PowerSeries.coeff_monomial]

private theorem cn_mul_term (m : ℕ) (a b : R) : cn m a * term m b = term m (a * b) := by
  change cutHom (m + 1) (PowerSeries.C a) * cutHom (m + 1) (PowerSeries.monomial m b) = _
  rw [← map_mul, ← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.monomial_mul_monomial,
    zero_add]
  rfl

private theorem term_mul_cn (m : ℕ) (a b : R) : term m a * cn m b = term m (a * b) := by
  rw [mul_comm, cn_mul_term, mul_comm]

private theorem term_mul_term (m : ℕ) (hm : 1 ≤ m) (a b : R) :
    term m a * term m b = 0 := by
  change cutHom (m + 1) (PowerSeries.monomial m a) *
    cutHom (m + 1) (PowerSeries.monomial m b) = _
  rw [← map_mul, PowerSeries.monomial_mul_monomial]
  funext i
  have hi : i.val ≠ m + m := by have := i.isLt; omega
  change PowerSeries.coeff i.val (PowerSeries.monomial (m + m) (a * b)) = 0
  simp [PowerSeries.coeff_monomial, hi]

private theorem term_inj (m : ℕ) : Function.Injective (term (R := R) m) := by
  intro a b h
  rw [term_apply, term_apply] at h
  simpa [jetTerm] using congrFun h (Fin.last m)

private noncomputable def sh (m : ℕ) (X : Mat2 R) : Mat2 (JetRing R (m + 1)) :=
  ma (eye _) (matMap (term m) X)

private theorem sh_eq (m : ℕ) (X : Mat2 R) : sh m X = jetShift 0 1 (· + ·) m X := by
  simp only [sh, ma, matAdd, eye, matOne, matMap, term_apply, jetShift]
  change ((1 + jetTerm 0 m X.1, 0 + jetTerm 0 m X.2.1, 0 + jetTerm 0 m X.2.2.1,
    1 + jetTerm 0 m X.2.2.2) : Mat2 (JetRing R (m + 1))) = _
  rw [zero_add, zero_add]
  rfl

private theorem det_sh (m : ℕ) (hm : 1 ≤ m) (X : Mat2 R) :
    det (sh m X) = 1 + term m (matTrace (· + ·) X) := by
  simp [sh, det, matDet, ma, matAdd, eye, matOne, matMap, matTrace,
    mul_add, add_mul, term_mul_term m hm, ← map_add, add_assoc]

private theorem sl_sh (m : ℕ) (hm : 1 ≤ m) (X : Mat2 R) :
    sl (sh m X) ↔ matTrace (· + ·) X = 0 := by
  change det (sh m X) = 1 ↔ _
  rw [det_sh m hm]
  constructor
  · intro h
    apply term_inj m
    rw [map_zero]
    exact add_left_cancel (h.trans (add_zero _).symm)
  · intro h
    rw [h, map_zero, add_zero]

private theorem mm_sh (m : ℕ) (hm : 1 ≤ m) (X Y : Mat2 R) :
    mm (sh m X) (sh m Y) = sh m (ma X Y) := by
  simp [sh, mm, matMul, ma, matAdd, eye, matOne, matMap,
    add_mul, mul_add, term_mul_term m hm, add_assoc, ← map_add]
  rw [add_comm Y.2.1 X.2.1]

private theorem mm_ma (L M N : Mat2 R) : mm L (ma M N) = ma (mm L M) (mm L N) := by
  simp only [mm, ma, matMul, matAdd, Mat2, Prod.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private theorem ma_mm (L M N : Mat2 R) : mm (ma L M) N = ma (mm L N) (mm M N) := by
  simp only [mm, ma, matMul, matAdd, Mat2, Prod.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private theorem cn_mm_term (m : ℕ) (g X : Mat2 R) :
    mm (matMap (cn m) g) (matMap (term m) X) = matMap (term m) (mm g X) := by
  simp only [mm, matMul, matMap, cn_mul_term, ← map_add]
  rfl

private theorem term_mm_cn (m : ℕ) (X g : Mat2 R) :
    mm (matMap (term m) X) (matMap (cn m) g) = matMap (term m) (mm X g) := by
  simp only [mm, matMul, matMap, term_mul_cn, ← map_add]
  rfl

private theorem cn_eye (n : ℕ) : matMap (cn (R := R) n) (eye R) = eye _ := by
  simp only [matMap, eye, matOne, map_zero, map_one]
  rfl

private theorem conj_sh (m : ℕ) (g X : Mat2 R) (hg : sl g) :
    mm (mm (matMap (cn m) g) (sh m X)) (matMap (cn m) (mi g)) =
      sh m (mm (mm g X) (mi g)) := by
  rw [sh, mm_ma, mm_eye, cn_mm_term, ma_mm, term_mm_cn, ← map_mm, mm_mi g hg, cn_eye]
  rfl

private def top (m : ℕ) (M : Mat2 (JetRing R (m + 1))) : Mat2 R :=
  matMap (fun f => f (Fin.last m)) M

private theorem top_sh (m : ℕ) (hm : 1 ≤ m) (X : Mat2 R) :
    top m (sh m X) = X := by
  rw [sh_eq]
  have hn : m ≠ 0 := by omega
  simp [top, matMap, jetShift, jetAdd, jetOne, jetTerm, hn]
  rfl

private theorem entry_eq (m : ℕ) (hm : 1 ≤ m) (k : R) (f : JetRing R (m + 1))
    (h : jetTrunc f = fun j => if j.val = 0 then k else 0) :
    f = cn m k + term m (f (Fin.last m)) := by
  rw [cn_apply, term_apply]
  funext i
  change f i = (if i.val = 0 then k else 0) + (if i.val = m then f (Fin.last m) else 0)
  by_cases he : i.val = m
  · have hi : i = Fin.last m := Fin.ext he
    have hn : m ≠ 0 := by omega
    simp [hi, hn]
  · have hi : i.val < m := by have := i.isLt; omega
    simpa [jetTrunc, he] using congrFun h ⟨i.val, hi⟩

private theorem reconstruct (m : ℕ) (hm : 1 ≤ m) (M : Mat2 (JetRing R (m + 1)))
    (h : matMap (@jetTrunc R m) M = eye (JetRing R m)) :
    M = sh m (top m M) := by
  have ha := congrArg Prod.fst h
  have hb := congrArg (fun P => P.2.1) h
  have hc := congrArg (fun P => P.2.2.1) h
  have hd := congrArg (fun P => P.2.2.2) h
  change jetTrunc M.2.1 = (fun _ => 0) at hb
  change jetTrunc M.2.2.1 = (fun _ => 0) at hc
  have ea := entry_eq m hm 1 M.1 ha
  have eb := entry_eq m hm 0 M.2.1 (by simpa only [ite_self] using hb)
  have ec := entry_eq m hm 0 M.2.2.1 (by simpa only [ite_self] using hc)
  have ed := entry_eq m hm 1 M.2.2.2 hd
  simp only [sh, top, ma, matAdd, matMap, eye, matOne]
  change M = (1 + term m (M.1 (Fin.last m)), 0 + term m (M.2.1 (Fin.last m)),
    0 + term m (M.2.2.1 (Fin.last m)), 1 + term m (M.2.2.2 (Fin.last m)))
  change (M.1, M.2.1, M.2.2.1, M.2.2.2) = _
  simp only [map_one, map_zero] at ea eb ec ed
  exact congrArg₂ Prod.mk ea (congrArg₂ Prod.mk eb (congrArg₂ Prod.mk ec ed))

private theorem kernel_sh (m : ℕ) (hm : 1 ≤ m) (M : Mat2 (JetRing R (m + 1)))
    (hM : sl M) (h : matMap (@jetTrunc R m) M = eye (JetRing R m)) :
    ∃ X : Mat2 R, matTrace (· + ·) X = 0 ∧ M = sh m X ∧
      ∀ Y : Mat2 R, M = sh m Y → Y = X := by
  have he := reconstruct m hm M h
  refine ⟨top m M, (sl_sh m hm _).mp (he ▸ hM), he, ?_⟩
  intro Y hY
  rw [hY, top_sh m hm]

private theorem sum_pair (n : ℕ) (f g : Fin n → R) :
    finSum 0 (· + ·) n (fun i => f i + g i) =
      finSum 0 (· + ·) n f + finSum 0 (· + ·) n g := by
  simp only [sum_eq, Finset.sum_add_distrib]

private theorem comulA {n : ℕ} (M N : Mat2 (JetRing R n)) (i : Fin n) :
    hopfComulA 0 (· + ·) (· * ·) M N i = coordA (mm M N) i := by
  simp only [hopfComulA, sum_pair]
  rfl

private theorem comulB {n : ℕ} (M N : Mat2 (JetRing R n)) (i : Fin n) :
    hopfComulB 0 (· + ·) (· * ·) M N i = coordB (mm M N) i := by
  simp only [hopfComulB, sum_pair]
  rfl

private theorem comulC {n : ℕ} (M N : Mat2 (JetRing R n)) (i : Fin n) :
    hopfComulC 0 (· + ·) (· * ·) M N i = coordC (mm M N) i := by
  simp only [hopfComulC, sum_pair]
  rfl

private theorem comulD {n : ℕ} (M N : Mat2 (JetRing R n)) (i : Fin n) :
    hopfComulD 0 (· + ·) (· * ·) M N i = coordD (mm M N) i := by
  simp only [hopfComulD, sum_pair]
  rfl

private theorem cn_fun (n : ℕ) : ⇑(cn (R := R) n) = jetConst 0 n :=
  funext (cn_apply n)

private theorem ev_fun (n : ℕ) : ⇑(ev (R := R) n) = jetEval0 := rfl

end JetProof

open JetProof

theorem OMA.solution : type_of% @OMA.S_mo_149103.main := by
  intro K z o add neg mul h
  let : CommRing K := commRingOf h
  refine ⟨⟨jetAxioms, jetHoms K, jetUnit⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n M hM
    have hs := splitJet n M hM
    simp only [cn_fun, ev_fun] at hs
    exact hs
  · intro n M u hM hu he
    have hp := normalJet n M u hM hu he
    simp only [ev_fun] at hp
    exact hp
  · intro hf n M hM
    exact generateJet n M hf hM
  · intro m hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      have hh := sl_sh m hm X
      rw [sh_eq] at hh
      exact hh
    · intro X Y
      have hh := mm_sh m hm X Y
      simp only [sh_eq] at hh
      exact hh
    · intro M hM he
      have hh := kernel_sh m hm M hM he
      simp only [sh_eq] at hh
      exact hh
    · intro g X hg
      have hh := conj_sh m g X hg
      simp only [sh_eq, cn_fun] at hh
      exact hh
  · intro n M N i hM
    let : CommRing (JetRing K n) := jetRing n
    refine ⟨⟨comulA M N i, comulB M N i, comulC M N i, comulD M N i⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    change hopfComulA 0 (· + ·) (· * ·) (mi M) M i = hopfCounitDiag 0 1 i ∧
      hopfComulB 0 (· + ·) (· * ·) (mi M) M i = 0 ∧
      hopfComulC 0 (· + ·) (· * ·) (mi M) M i = 0 ∧
      hopfComulD 0 (· + ·) (· * ·) (mi M) M i = hopfCounitDiag 0 1 i
    rw [comulA, comulB, comulC, comulD, mi_mm M hM]
    exact ⟨rfl, rfl, rfl, rfl⟩
