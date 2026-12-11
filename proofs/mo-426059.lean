import OMAStatements.S_mo_426059
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic

namespace OMA.Mo426059Proof

open OMA.S_mo_426059

private abbrev domainRing (K : IDomain) : CommRing K.carrier := by
  letI : Add K.carrier := ⟨K.add⟩
  letI : Mul K.carrier := ⟨K.mul⟩
  letI : Neg K.carrier := ⟨K.neg⟩
  letI : Zero K.carrier := ⟨K.zero⟩
  letI : One K.carrier := ⟨K.one⟩
  exact CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

private theorem truncation (K : IDomain) (d m : Nat) :
    (∃ φ : TruncAlgHom K (d + 1) m, ∀ y, ∃ x, φ.toFun x = y) ↔ m ≤ d + 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    let := domainRing K
    let : Nontrivial K.carrier := ⟨⟨K.one, K.zero, K.one_ne_zero⟩⟩
    let L : (Fin (d + 1) → K.carrier) →ₗ[K.carrier] (Fin m → K.carrier) :=
      { toFun := φ.toFun
        map_add' := φ.map_add
        map_smul' := φ.map_smul }
    have h := LinearMap.finrank_le_finrank_of_surjective (f := L) hφ
    simpa only [Module.finrank_fin_fun] using h
  · intro hm
    let φ : TruncAlgHom K (d + 1) m :=
      { toFun := fun p i => p ⟨i.val, i.isLt.trans_le hm⟩
        map_one := rfl
        map_add := fun _ _ => rfl
        map_mul := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
    refine ⟨φ, fun y => ⟨fun i => if hi : i.val < m then y ⟨i.val, hi⟩ else K.zero, ?_⟩⟩
    funext i
    exact dif_pos i.isLt

variable (K : IDomain)

private theorem addZero (a : K.carrier) : K.add a K.zero = a := by
  let := domainRing K
  exact add_zero a

private theorem mulZero (a : K.carrier) : K.mul a K.zero = K.zero := by
  let := domainRing K
  exact mul_zero a

private theorem zeroMul (a : K.carrier) : K.mul K.zero a = K.zero := by
  let := domainRing K
  exact zero_mul a

private theorem negZero : K.neg K.zero = K.zero := by
  let := domainRing K
  exact neg_zero

private theorem addNeg (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  let := domainRing K
  exact add_neg_cancel a

private theorem differenceZero {a b : K.carrier} (h : K.add a (K.neg b) = K.zero) :
    a = b := by
  let := domainRing K
  exact sub_eq_zero.mp h

private theorem sumZero {n : Nat} {f : Fin n → K.carrier}
    (h : ∀ i, f i = K.zero) : domSumFin K n f = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [domSumFin, ih (fun i => h _), h, K.zero_add]

private theorem orderCombination {k d : Nat} (a : Fin k → PS1 K) (p : Fin k → PS1 K)
    (hp : ∀ i, HasOrderGe K (p i) d) :
    HasOrderGe K (fun r => domSumFin K k (fun i => psMul K (a i) (p i) r)) d := by
  intro r hr
  apply sumZero
  intro i
  apply sumZero
  intro j
  rw [hp i _ ((Nat.sub_le r j.val).trans_lt hr), mulZero]

private theorem orderInvariant (n k : Nat) (f g : CurveGermMap K n k)
    (h : ContactEquiv K f g) (d : Nat) :
    HasCurveOfOrderGe K f d ↔ HasCurveOfOrderGe K g d := by
  rcases h with ⟨φ, ψ, _, hφ, hmat⟩
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨φ γ, fun j => ?_⟩
    rcases (hmat γ).1 with ⟨a, ha⟩
    rw [ha]
    exact orderCombination K (a j) _ hγ
  · rintro ⟨η, hη⟩
    refine ⟨ψ η, fun i => ?_⟩
    rcases (hmat (ψ η)).2 with ⟨b, hb⟩
    rw [hb, hφ]
    exact orderCombination K (b i) _ hη

private theorem sum_eq {n : Nat} (f : Fin n → K.carrier) :
    letI := domainRing K
    domSumFin K n f = ∑ i, f i := by
  let := domainRing K
  induction n with
  | zero => exact (Fin.sum_univ_zero f).symm
  | succ n ih =>
    rw [domSumFin, Fin.sum_univ_castSucc, ih]
    rfl

private theorem productAdd (a b c : PS1 K) :
    psMul K (psAdd K a b) c = psAdd K (psMul K a c) (psMul K b c) := by
  let := domainRing K
  funext r
  simp only [psMul, psAdd, sum_eq]
  change (∑ j : Fin (r + 1), (a j.val + b j.val) * c (r - j.val)) = _
  simp only [add_mul, Finset.sum_add_distrib]
  rfl

private theorem productNeg (a b : PS1 K) :
    psMul K (psNeg K a) b = psNeg K (psMul K a b) := by
  let := domainRing K
  funext r
  simp only [psMul, psNeg, sum_eq]
  change (∑ j : Fin (r + 1), -a j.val * b (r - j.val)) = _
  simp only [neg_mul, Finset.sum_neg_distrib]
  rfl

private def psOne : PS1 K := fun r => if r = 0 then K.one else K.zero

private theorem productOne (p : PS1 K) : psMul K (psOne K) p = p := by
  let := domainRing K
  funext r
  rw [psMul, sum_eq]
  rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1))]
  · simp [psOne, K.one_mul]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [psOne, if_neg hj0, zeroMul]
    rfl
  · simp

private theorem productZero (p : PS1 K) :
    psMul K (fun _ => K.zero) p = fun _ => K.zero := by
  funext r
  apply sumZero
  intro j
  exact zeroMul K _

private theorem productCoeffZero (a b : PS1 K) :
    psMul K a b 0 = K.mul (a 0) (b 0) :=
  K.zero_add _

private theorem productCoeffOne (a b : PS1 K)
    (ha : a 0 = K.zero) (hb : b 0 = K.zero) : psMul K a b 1 = K.zero := by
  change K.add (K.add K.zero (K.mul (a 0) (b 1))) (K.mul (a 1) (b 0)) = K.zero
  simp only [ha, hb, zeroMul, mulZero, K.zero_add]

private theorem productCoeffTwo (a b : PS1 K)
    (ha : a 0 = K.zero) (hb : b 0 = K.zero) :
    psMul K a b 2 = K.mul (a 1) (b 1) := by
  change K.add (K.add (K.add K.zero (K.mul (a 0) (b 2))) (K.mul (a 1) (b 1)))
    (K.mul (a 2) (b 0)) = _
  simp only [ha, hb, zeroMul, mulZero, K.zero_add, addZero]

private theorem productCoeffThree (a b : PS1 K)
    (ha : a 0 = K.zero) (ha' : a 1 = K.zero) (hb : b 0 = K.zero) :
    psMul K a b 3 = K.mul (a 2) (b 1) := by
  change K.add (K.add (K.add (K.add K.zero (K.mul (a 0) (b 3))) (K.mul (a 1) (b 2)))
    (K.mul (a 2) (b 1))) (K.mul (a 3) (b 0)) = _
  simp only [ha, ha', hb, zeroMul, mulZero, K.zero_add, addZero]

private theorem witnessX :
    curveT2T K 0 = fun r => if r = 2 then K.one else K.zero := rfl

private theorem witnessY :
    curveT2T K 1 = fun r => if r = 1 then K.one else K.zero := rfl

private theorem exampleOrder :
    (∃ γ : RegCurve K 2, γ.val = curveT2T K ∧
      GermOrderGeAlong K (exampleF K) γ 3 ∧ exampleF K γ.val ⟨1, by decide⟩ 3 = K.one) ∧
    ¬ HasCurveOfOrderGe K (exampleF K) 4 := by
  constructor
  · let γ : RegCurve K 2 := ⟨curveT2T K, by
      constructor
      · intro i
        fin_cases i <;> rfl
      · exact ⟨1, K.one_ne_zero⟩⟩
    refine ⟨γ, rfl, ?_, ?_⟩
    · intro j r hr
      have h : r < 3 := hr
      fin_cases j
      · change psAdd K (curveT2T K 0) (psNeg K (psMul K (curveT2T K 1) (curveT2T K 1))) r = _
        interval_cases r <;> simp [witnessX, witnessY, psAdd, psNeg, psMul, domSumFin,
          mulZero, zeroMul, addZero, negZero, addNeg, K.zero_add, K.one_mul]
      · change psMul K (curveT2T K 0) (curveT2T K 1) r = _
        interval_cases r <;> simp [witnessX, witnessY, psMul, domSumFin,
          mulZero, zeroMul, K.zero_add]
    · change psMul K (curveT2T K 0) (curveT2T K 1) 3 = _
      simp [witnessX, witnessY, psMul, domSumFin, mulZero, addZero, K.zero_add, K.one_mul]
  · rintro ⟨γ, hγ⟩
    let x := γ.val 0
    let y := γ.val 1
    have hx0 : x 0 = K.zero := γ.property.1 0
    have hy0 : y 0 = K.zero := γ.property.1 1
    have hx1 : x 1 = K.zero := by
      have h : K.add (x 1) (K.neg (psMul K y y 1)) = K.zero := hγ 0 1 (by decide)
      rwa [productCoeffOne K y y hy0 hy0, negZero, addZero] at h
    have hy1 : y 1 ≠ K.zero := by
      rcases γ.property.2 with ⟨i, hi⟩
      fin_cases i
      · exact False.elim (hi hx1)
      · exact hi
    have hx2 : x 2 = K.mul (y 1) (y 1) := by
      have h : K.add (x 2) (K.neg (psMul K y y 2)) = K.zero := hγ 0 2 (by decide)
      rw [productCoeffTwo K y y hy0 hy0] at h
      exact differenceZero K h
    have h : psMul K x y 3 = K.zero := hγ 1 3 (by decide)
    rw [productCoeffThree K x y hx0 hx1 hy0, hx2] at h
    rcases K.mul_eq_zero _ _ h with h | h
    · exact (K.mul_eq_zero _ _ h).elim hy1 hy1
    · exact hy1 h

private theorem squareOrder (y : PS1 K) (hy : y 0 = K.zero) :
    psMul K y y 0 = K.zero ∧ psMul K y y 1 = K.zero :=
  ⟨by rw [productCoeffZero, hy, zeroMul], productCoeffOne K y y hy hy⟩

private def shift (s : PS1 K → PS1 K)
    (hs : ∀ y, y 0 = K.zero → s y 0 = K.zero ∧ s y 1 = K.zero)
    (γ : RegCurve K 2) : RegCurve K 2 :=
  ⟨fun i => if i = 0 then psAdd K (γ.val 0) (s (γ.val 1)) else γ.val 1, by
    have H := hs (γ.val 1) (γ.property.1 1)
    constructor
    · intro i
      fin_cases i
      · change K.add (γ.val 0 0) (s (γ.val 1) 0) = K.zero
        rw [H.1, addZero]
        exact γ.property.1 0
      · exact γ.property.1 1
    · rcases γ.property.2 with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      fin_cases i
      · change K.add (γ.val 0 1) (s (γ.val 1) 1) ≠ K.zero
        rwa [H.2, addZero]
      · exact hi⟩

private def identityMatrix : Fin 2 → Fin 2 → PS1 K :=
  fun i j => if i = j then psOne K else fun _ => K.zero

private theorem identityCombination (p : Fin 2 → PS1 K) (j : Fin 2) :
    (fun r => domSumFin K 2 (fun i => psMul K (identityMatrix K j i) (p i) r)) = p j := by
  funext r
  fin_cases j
  · change K.add (K.add K.zero (psMul K (psOne K) (p 0) r))
      (psMul K (fun _ => K.zero) (p 1) r) = p 0 r
    rw [productOne, productZero, K.zero_add, addZero]
  · change K.add (K.add K.zero (psMul K (fun _ => K.zero) (p 0) r))
      (psMul K (psOne K) (p 1) r) = p 1 r
    rw [productOne, productZero, K.zero_add, K.zero_add]

private theorem exampleContact : ContactEquiv K (exampleF K) (whitneyG K) := by
  let φ := shift K (fun y => psNeg K (psMul K y y)) (fun y hy => by
    have h := squareOrder K y hy
    exact ⟨by rw [psNeg, h.1, negZero], by rw [psNeg, h.2, negZero]⟩)
  let ψ := shift K (fun y => psMul K y y) (squareOrder K)
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · intro γ
    apply Subtype.ext
    funext i r
    fin_cases i
    · let q := psMul K (γ.val 1) (γ.val 1) r
      change K.add (K.add (γ.val 0 r) (K.neg q)) q = γ.val 0 r
      rw [K.add_assoc, K.add_left_neg, addZero]
    · rfl
  · intro γ
    apply Subtype.ext
    funext i r
    fin_cases i
    · let q := psMul K (γ.val 1) (γ.val 1) r
      change K.add (K.add (γ.val 0 r) q) (K.neg q) = γ.val 0 r
      rw [K.add_assoc, addNeg, addZero]
    · rfl
  · intro γ
    have hcomp (j : Fin 2) : whitneyG K (φ γ).val j = exampleF K γ.val j := by
      fin_cases j
      · rfl
      · let x := γ.val 0
        let y := γ.val 1
        let q := psMul K y y
        change psAdd K (psMul K q y) (psMul K (psAdd K x (psNeg K q)) y) = psMul K x y
        rw [productAdd, productNeg]
        funext r
        let := domainRing K
        change psMul K q y r + (psMul K x y r + -(psMul K q y r)) = psMul K x y r
        abel
    exact ⟨⟨identityMatrix K, fun j => (hcomp j).trans (identityCombination K _ j).symm⟩,
      ⟨identityMatrix K, fun j => (hcomp j).symm.trans (identityCombination K _ j).symm⟩⟩

private theorem foldOrder
    (h3 : K.add K.one (K.add K.one K.one) ≠ K.zero) :
    ∃ η : RegCurve K 2, η.val = foldCurveEta K ∧
      GermOrderGeAlong K (whitneyG K) η 2 ∧ ¬ GermOrderGeAlong K (whitneyG K) η 3 := by
  let η : RegCurve K 2 := ⟨foldCurveEta K, by
    constructor
    · intro i
      fin_cases i <;> rfl
    · exact ⟨1, K.one_ne_zero⟩⟩
  refine ⟨η, rfl, ?_, ?_⟩
  · intro j r hr
    let u : PS1 K := fun r => if r = 2 then K.neg (K.add K.one (K.add K.one K.one)) else K.zero
    let v : PS1 K := fun r => if r = 1 then K.one else K.zero
    have h : r < 2 := hr
    fin_cases j
    · change u r = K.zero
      exact if_neg (by omega)
    · change psAdd K (psMul K (psMul K v v) v) (psMul K u v) r = K.zero
      interval_cases r <;> simp [u, v, psAdd, psMul, domSumFin, zeroMul, mulZero, K.zero_add]
  · intro h
    have hz : K.neg (K.add K.one (K.add K.one K.one)) = K.zero := h 0 2 (by decide)
    let := domainRing K
    exact h3 (neg_eq_zero.mp hz)

private theorem integerCusp :
    HasCurveOfOrderGe intDomain (whitneyG intDomain) 3 ∧
    ¬ HasCurveOfOrderGe intDomain (whitneyG intDomain) 4 ∧
    ∃ η : RegCurve intDomain 2, η.val = foldCurveEta intDomain ∧
      GermOrderGeAlong intDomain (whitneyG intDomain) η 2 ∧
      ¬ GermOrderGeAlong intDomain (whitneyG intDomain) η 3 := by
  have inv := orderInvariant intDomain 2 2 _ _ (exampleContact intDomain)
  obtain ⟨⟨γ, _, hγ, _⟩, h4⟩ := exampleOrder intDomain
  have h3 : intDomain.add intDomain.one (intDomain.add intDomain.one intDomain.one) ≠ intDomain.zero := by
    change (1 + (1 + 1) : Int) ≠ 0
    decide
  exact ⟨(inv 3).mp ⟨γ, hγ⟩, fun h => h4 ((inv 4).mpr h), foldOrder intDomain h3⟩

end OMA.Mo426059Proof

theorem OMA.solution : type_of% @OMA.S_mo_426059.main :=
  ⟨OMA.Mo426059Proof.truncation, OMA.Mo426059Proof.orderInvariant,
    OMA.Mo426059Proof.exampleOrder, OMA.Mo426059Proof.exampleContact,
    OMA.Mo426059Proof.foldOrder, OMA.Mo426059Proof.integerCusp⟩
