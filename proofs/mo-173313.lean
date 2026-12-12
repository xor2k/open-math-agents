import OMAStatements.S_mo_173313
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi

namespace OMA.S_mo_173313.Proof

private abbrev W (R : GradedPointedRing) (n k : Nat) :=
  WedgeElem n (R.Level k) (R.pt k)

private abbrev PtDec (R : GradedPointedRing) :=
  ∀ {k : Nat} (x : R.Level k), Decidable (x = R.pt k)

private abbrev normalize {R : GradedPointedRing} {n k : Nat} (dec : PtDec R)
    (i : Fin n) (x : R.Level k) : W R n k :=
  match dec x with
  | isTrue _ => .base
  | isFalse h => .summand i x h

private lemma normalize_eq_base {R : GradedPointedRing} {n k : Nat} (dec : PtDec R)
    (i : Fin n) (x : R.Level k) (h : x = R.pt k) :
    normalize dec i x = .base := by
  unfold normalize
  split
  · rfl
  · contradiction

private lemma normalize_eq_summand {R : GradedPointedRing} {n k : Nat} (dec : PtDec R)
    (i : Fin n) (x : R.Level k) (h : x ≠ R.pt k) :
    normalize dec i x = .summand i x h := by
  unfold normalize
  split
  · contradiction
  · rfl

private lemma cast_pt (R : GradedPointedRing) {a b : Nat} (h : a = b) :
    cast (congrArg R.Level h) (R.pt a) = R.pt b := by
  cases h
  rfl

private lemma cast_base (R : GradedPointedRing) (n : Nat) {a b : Nat} (h : a = b) :
    cast (congrArg (W R n) h) WedgeElem.base = WedgeElem.base := by
  cases h
  rfl

private lemma cast_normalize {R : GradedPointedRing} {n a b : Nat} (dec : PtDec R)
    (h : a = b) (i : Fin n) (x : R.Level a) :
    cast (congrArg (W R n) h) (normalize dec i x) =
      normalize dec i (cast (congrArg R.Level h) x) := by
  cases h
  rfl

private lemma cast_act {R : GradedPointedRing} {n k a b : Nat} {dec : PtDec R}
    (φ : FreeModEnd R n k dec) (h : a = b) (w : W R n a) :
    φ.act (cast (congrArg (W R n) h) w) =
      cast (congrArg (fun d => W R n (k + d)) h) (φ.act w) := by
  cases h
  rfl

private lemma cast_roundtrip {α : Nat → Type} {a b : Nat}
    (h : a = b) (h' : b = a) (x : α a) :
    cast (congrArg α h') (cast (congrArg α h) x) = x := by
  cases h
  rfl

private def eval {R : GradedPointedRing} {n k : Nat} {dec : PtDec R}
    (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec) : MonomialMat R n k :=
  fun i => φ.act (.summand i R.unit h1)

private def extend {R : GradedPointedRing} {n k l : Nat} (dec : PtDec R)
    (f : MonomialMat R n k) : W R n l → W R n (k + l)
  | .base => .base
  | .summand i x _ =>
    match f i with
    | .base => .base
    | .summand j s _ => normalize dec j (R.mul s x)

private def fromMon {R : GradedPointedRing} {n k : Nat} (dec : PtDec R)
    (f : MonomialMat R n k) : FreeModEnd R n k dec where
  act := extend dec f
  map_base := rfl
  right_linear := by
    intro l m i x hx y hxy
    cases hf : f i with
    | base => simp [extend, hf]
    | summand j s hs =>
      simp only [extend, hf]
      by_cases h : R.mul s x = R.pt (k + l)
      · rw [normalize_eq_base dec j _ h]
        apply normalize_eq_base
        calc
          R.mul s (R.mul x y) =
              cast (congrArg R.Level (Nat.add_assoc k l m)) (R.mul (R.mul s x) y) :=
            (R.mul_assoc s x y).symm
          _ = R.pt (k + (l + m)) := by
            rw [h, R.mul_pt_left]
            exact cast_pt R (Nat.add_assoc k l m)
      · rw [normalize_eq_summand dec j _ h]
        rw [← R.mul_assoc s x y]
        cases hd : dec (cast (congrArg R.Level (Nat.add_assoc k l m))
            (R.mul (R.mul s x) y)) <;> simp only [normalize, hd]

private lemma freeEnd_ext {R : GradedPointedRing} {n k : Nat} {dec : PtDec R}
    {φ ψ : FreeModEnd R n k dec}
    (h : ∀ {l : Nat} (w : W R n l), φ.act w = ψ.act w) : φ = ψ := by
  cases φ with
  | mk act₁ _ _ =>
    cases ψ with
    | mk act₂ _ _ =>
      have : @act₁ = @act₂ := funext (fun _ => funext (fun w => h w))
      cases this
      rfl

private lemma from_eval {R : GradedPointedRing} {n k : Nat} {dec : PtDec R}
    (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec) :
    fromMon dec (eval h1 φ) = φ := by
  symm
  apply freeEnd_ext
  intro l w
  cases w with
  | base => exact φ.map_base
  | summand i y hy =>
    have hmul : R.mul R.unit y ≠ R.pt (0 + l) := by
      intro h
      exact hy ((R.unit_mul y).symm.trans
        ((congrArg (cast (congrArg R.Level (Nat.zero_add l))) h).trans
          (cast_pt R (Nat.zero_add l))))
    have hin :
        cast (congrArg (W R n) (Nat.zero_add l))
          (WedgeElem.summand i (R.mul R.unit y) hmul) = WedgeElem.summand i y hy := by
      rw [← normalize_eq_summand dec i _ hmul,
        cast_normalize dec (Nat.zero_add l) i, R.unit_mul]
      exact normalize_eq_summand dec i y hy
    calc
      φ.act (WedgeElem.summand i y hy) =
          cast (congrArg (W R n) (congrArg (k + ·) (Nat.zero_add l)))
            (φ.act (WedgeElem.summand i (R.mul R.unit y) hmul)) :=
        (congrArg (fun w : W R n l => φ.act w) hin).symm.trans
          (cast_act φ (Nat.zero_add l) _)
      _ = (fromMon dec (eval h1 φ)).act (WedgeElem.summand i y hy) := by
        rw [φ.right_linear i R.unit h1 y hmul]
        change _ = extend dec (eval h1 φ) (WedgeElem.summand i y hy)
        unfold eval
        cases h : φ.act (WedgeElem.summand i R.unit h1) with
        | base => simpa only [extend, h] using
            (cast_base R n (congrArg (k + ·) (Nat.zero_add l)))
        | summand j s hs =>
          simp only [extend, h]
          trans cast (congrArg (W R n) (congrArg (k + ·) (Nat.zero_add l)))
            (normalize dec j (cast (congrArg R.Level (Nat.add_assoc k 0 l)) (R.mul s y)))
          · apply congrArg (cast (congrArg (W R n) (congrArg (k + ·) (Nat.zero_add l))))
            cases hd : dec (cast (congrArg R.Level (Nat.add_assoc k 0 l))
                (R.mul s y)) <;> simp only [normalize, hd]
          · rw [cast_normalize dec (congrArg (k + ·) (Nat.zero_add l)) j,
                cast_roundtrip (Nat.add_assoc k 0 l)
                  (congrArg (k + ·) (Nat.zero_add l)) (R.mul s y)]

private lemma eval_from {R : GradedPointedRing} {n k : Nat} {dec : PtDec R}
    (h1 : R.unit ≠ R.pt 0) (f : MonomialMat R n k) :
    eval h1 (fromMon dec f) = f := by
  funext i
  change extend dec f (WedgeElem.summand i R.unit h1) = f i
  cases h : f i with
  | base => simp [extend, h]
  | summand j s hs =>
    simp only [extend, h, R.mul_unit]
    exact normalize_eq_summand dec j s hs

private lemma eval_comp {R : GradedPointedRing} {n k l : Nat} {dec : PtDec R}
    (h1 : R.unit ≠ R.pt 0) (φ : FreeModEnd R n k dec) (ψ : FreeModEnd R n l dec) :
    freeModEndComp φ ψ h1 = monomialMul R n dec (eval h1 φ) (eval h1 ψ) := by
  funext i
  change φ.act (eval h1 ψ i) = _
  calc
    _ = extend dec (eval h1 φ) (eval h1 ψ i) :=
      congrArg (fun e : FreeModEnd R n k dec => e.act (eval h1 ψ i))
        (from_eval h1 φ).symm
    _ = _ := by
      unfold monomialMul
      cases h : eval h1 ψ i with
      | base => rfl
      | summand j x hx =>
        cases h' : eval h1 φ j with
        | base => simp only [extend, h']
        | summand j' s hs =>
          simp only [extend, h', normalize]
          cases dec (R.mul s x) <;> rfl

open scoped BigOperators

private def basis {n : Nat} (j : Fin n) : Fin n → Int :=
  fun k => if k = j then 1 else 0

private def toMat {n : Nat} (T : IntVecEnd n) : Fin n → Fin n → Int :=
  fun i j => T.toFun (basis j) i

private def ofMat {n : Nat} (A : Fin n → Fin n → Int) : IntVecEnd n where
  toFun := fun v i => ∑ j, A i j * v j
  map_add := by
    intro u v i
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul := by
    intro c u i
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, mul_comm (A i j) c, mul_assoc]

private lemma matrix_action {n : Nat} (T : IntVecEnd n) (v : Fin n → Int) (i : Fin n) :
    T.toFun v i = ∑ j, toMat T i j * v j := by
  let F : (Fin n → Int) →+ Int :=
    { toFun := fun u => T.toFun u i
      map_zero' := by
        change T.toFun (fun _ => 0) i = 0
        simpa using T.map_smul 0 (fun _ => 0) i
      map_add' := fun u w => T.map_add u w i }
  have hv : (∑ j : Fin n, (fun k => v j * basis j k)) = v := by
    funext k
    simp [Finset.sum_apply, basis, mul_ite]
  change F v = _
  calc
    F v = F (∑ j : Fin n, (fun k => v j * basis j k)) := congrArg F hv.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (T.map_smul (v j) (basis j) i).trans (mul_comm _ _)

private lemma intSumAux_eq_sum {n : Nat} (f : Fin n → Int) (m : Nat) (hm : m ≤ n) :
    intSumAux f m hm = ∑ j : Fin m, f ⟨j.val, j.isLt.trans_le hm⟩ := by
  induction m with
  | zero => simp [intSumAux]
  | succ m ih =>
    rw [intSumAux, Fin.sum_univ_castSucc, ih]
    rfl

private lemma intEnd_ext {n : Nat} {T U : IntVecEnd n} (h : T.toFun = U.toFun) :
    T = U := by
  cases T
  cases U
  cases h
  rfl

private lemma of_toMat {n : Nat} (T : IntVecEnd n) : ofMat (toMat T) = T :=
  intEnd_ext (funext (fun v => funext (fun i => (matrix_action T v i).symm)))

end OMA.S_mo_173313.Proof

open OMA.S_mo_173313 OMA.S_mo_173313.Proof
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_173313.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R n dec h1
    refine ⟨fun {_} φ => eval h1 φ, fun {_} f => fromMon dec f,
      fun {_} φ => from_eval h1 φ, fun {_} f => eval_from h1 f,
      fun {_ _} φ ψ => eval_comp h1 φ ψ, ?_⟩
    intro j
    change normalize dec j (R.mul R.unit R.unit) = _
    apply normalize_eq_summand
  · intro R n k
    constructor
    · intro f g hfg
      funext j
      have hcol (i : Fin n) : wedgeToFullMat R n k f i j = wedgeToFullMat R n k g i j :=
        congrFun (congrFun hfg i) j
      cases hf : f j with
      | base =>
        cases hg : g j with
        | base => rfl
        | summand i r hr =>
          exact (hr ((by simpa [wedgeToFullMat, hf, hg] using hcol i) : R.pt k = r).symm).elim
      | summand i r hr =>
        cases hg : g j with
        | base => exact (hr (by simpa [wedgeToFullMat, hf, hg] using hcol i)).elim
        | summand i' r' hr' =>
          by_cases hi : i = i'
          · subst i'
            have heq : r = r' := by simpa [wedgeToFullMat, hf, hg] using hcol i
            subst r'
            rfl
          · exact (hr (by simpa [wedgeToFullMat, hf, hg, hi] using hcol i)).elim
    · intro hn ⟨r, hr⟩
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have hne : i₀ ≠ i₁ := by
        intro h
        have hval := congrArg Fin.val h
        exact Nat.zero_ne_one hval
      refine ⟨fun _ _ => r, ?_⟩
      intro f hf
      have hrow (i : Fin n) : wedgeToFullMat R n k f i i₀ = r :=
        congrFun (congrFun hf i) i₀
      cases hc : f i₀ with
      | base => exact hr (by simpa [wedgeToFullMat, hc] using (hrow i₀).symm)
      | summand i s hs =>
        by_cases hi : i₀ = i
        · have hi' : i₁ ≠ i := fun h => hne (hi.trans h.symm)
          exact hr (by simpa [wedgeToFullMat, hc, hi'] using (hrow i₁).symm)
        · exact hr (by simpa [wedgeToFullMat, hc, hi] using (hrow i₀).symm)
  · intro M W P j hj
    constructor
    · intro hCW hFW hCP hFP
      exact ⟨M.MapSpec W P, M.postMap j, M.preMap j,
        M.postMap_we j hCW hFW hFP hj, M.preMap_we j hCW hCP hFP hj⟩
    · intro Wf Pc j' l hCW hFWf hCPc hFP hj' hl
      exact ⟨M.MapSpec W P, M.postMap j', M.preMap l,
        M.postMap_we j' hCW hFWf hFP hj', M.preMap_we l hCW hCPc hFP hl⟩
  · intro n
    refine ⟨toMat, ofMat, of_toMat, ?_, ?_⟩
    · intro A
      funext i j
      simp [toMat, ofMat, basis, mul_ite]
    · intro T₁ T₂
      funext i j
      change T₁.toFun (T₂.toFun (basis j)) i =
        intSumAux (fun k => toMat T₁ i k * toMat T₂ k j) n (Nat.le_refl n)
      rw [intSumAux_eq_sum, matrix_action T₁]
      rfl
