import OMAStatements.S_mo_475352

open scoped TensorProduct nonZeroDivisors
open SkewPolynomial

namespace OMA.Mo475352
noncomputable section

section Ore

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

private theorem coeffProduct (p q : SkewPolynomial F) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ p.support, ∑ j ∈ q.support,
      if i + j = n then p.coeff i * (Multiplicative.ofAdd i • q.coeff j) else 0 := by
  change SkewMonoidAlgebra.coeff (p * q) (Multiplicative.ofAdd n) = _
  rw [SkewMonoidAlgebra.coeff_mul]
  change (p.sum fun i a => q.sum fun j b =>
    if i + j = n then a * (Multiplicative.ofAdd i • b) else 0) = _
  simp only [SkewPolynomial.sum_def]

private def top (p : SkewPolynomial F) : ℕ := p.support.sup id

omit [MulSemiringAction (Multiplicative ℕ) F] in
private theorem leTop {p : SkewPolynomial F} {i : ℕ} (hi : i ∈ p.support) :
    i ≤ top p := Finset.le_sup (f := id) hi

omit [MulSemiringAction (Multiplicative ℕ) F] in
private theorem topMem {p : SkewPolynomial F} (hp : p ≠ 0) : top p ∈ p.support := by
  have hn : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hp)
  have h := Finset.sup_mem_of_nonempty (f := id) hn
  simpa [top] using h

private theorem coeffTop {p q : SkewPolynomial F} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (top p + top q) =
      p.coeff (top p) * (Multiplicative.ofAdd (top p) • q.coeff (top q)) := by
  rw [coeffProduct, Finset.sum_eq_single (top p)]
  · rw [Finset.sum_eq_single (top q)]
    · simp
    · intro j hj hne
      rw [if_neg]
      have := leTop hj
      omega
    · exact fun h => (h (topMem hq)).elim
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    have := leTop hi
    have := leTop hj
    omega
  · exact fun h => (h (topMem hp)).elim

private theorem coeffAbove {p q : SkewPolynomial F} {n : ℕ} (hn : top p + top q < n) :
    (p * q).coeff n = 0 := by
  rw [coeffProduct]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [if_neg]
  have := leTop hi
  have := leTop hj
  omega

variable (hinj : ∀ i : ℕ, Function.Injective (fun a : F => Multiplicative.ofAdd i • a))

include hinj in
private theorem skewNoZeroDivisors : NoZeroDivisors (SkewPolynomial F) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro p q h
    by_contra! hne
    have hc := coeffTop hne.1 hne.2
    rw [h, coeff_zero] at hc
    exact (mul_ne_zero (mem_support_iff.mp (topMem hne.1)) (by
      intro hz
      apply mem_support_iff.mp (topMem hne.2)
      apply hinj (top p)
      simpa using hz)) hc.symm

include hinj in
private theorem cancelTop {p q : SkewPolynomial F} (hp : p ≠ 0) (hq : q ≠ 0)
    (hle : top q ≤ top p) : ∃ a : SkewPolynomial F,
    ∀ n, top p ≤ n → (p - a * q).coeff n = 0 := by
  let i := top p - top q
  let b := Multiplicative.ofAdd i • q.coeff (top q)
  have hb : b ≠ 0 := by
    intro hz
    apply mem_support_iff.mp (topMem hq)
    apply hinj i
    simpa [b] using hz
  let a := monomial i (p.coeff (top p) / b)
  have ha : a.coeff i = p.coeff (top p) / b := by simp [a, coeff_monomial]
  have hai : i ∈ a.support := mem_support_iff.mpr (ha ▸ div_ne_zero (mem_support_iff.mp (topMem hp)) hb)
  have hat : top a = i := by
    apply le_antisymm _ (leTop hai)
    apply Finset.sup_le
    intro j hj
    change j ≤ i
    by_contra! h
    exact mem_support_iff.mp hj (by simp [a, coeff_monomial, show i ≠ j by omega])
  have heq : top a + top q = top p := by dsimp [i] at hat; omega
  refine ⟨a, fun n hn => ?_⟩
  rw [coeff_sub]
  rcases eq_or_lt_of_le hn with rfl | hn
  · rw [← heq, coeffTop (by
      intro hz
      simp [hz] at hai) hq, heq, hat, ha]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hb).symm
  · rw [coeffAbove (heq ▸ hn)]
    have hz : p.coeff n = 0 := by
      by_contra h
      have := leTop (mem_support_iff.mpr h)
      omega
    simp [hz]

include hinj in
private theorem commonLeft (p q : SkewPolynomial F) (hq : q ≠ 0) :
    ∃ a b : SkewPolynomial F, a ≠ 0 ∧ a * p = b * q := by
  classical
  let size (r : SkewPolynomial F) : ℕ := if r = 0 then 0 else top r + 1
  have aux : ∀ N (r s : SkewPolynomial F), size r + size s = N →
      ∃ a b : SkewPolynomial F, (r ≠ 0 → b ≠ 0) ∧ (s ≠ 0 → a ≠ 0) ∧ a * r = b * s := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro r s hN
      by_cases hr : r = 0
      · subst r
        exact ⟨1, 0, by simp, fun _ => one_ne_zero, by simp⟩
      by_cases hs : s = 0
      · subst s
        exact ⟨0, 1, fun _ => one_ne_zero, by simp, by simp⟩
      have reduce : ∀ (r s : SkewPolynomial F), r ≠ 0 → s ≠ 0 →
          top s ≤ top r → size r + size s = N →
          ∃ a b : SkewPolynomial F, b ≠ 0 ∧ a ≠ 0 ∧ a * r = b * s := by
        intro r s hr hs hle hN
        obtain ⟨c, hc⟩ := cancelTop hinj hr hs hle
        have hlt : size (r - c * s) < size r := by
          by_cases h : r - c * s = 0
          · simp [size, h, hr]
          · have ht : top (r - c * s) < top r := by
              by_contra! hh
              exact mem_support_iff.mp (topMem h) (hc _ hh)
            simpa [size, h, hr] using ht
        obtain ⟨a, b, _, ha, hab⟩ := ih _ (by omega) (r - c * s) s rfl
        have har : a * r = (b + a * c) * s := by
          rw [mul_sub, ← mul_assoc, sub_eq_iff_eq_add] at hab
          simpa [add_mul] using hab
        have := skewNoZeroDivisors hinj
        refine ⟨a, b + a * c, ?_, ha hs, har⟩
        intro hz
        exact mul_ne_zero (ha hs) hr (by simpa [hz] using har)
      rcases le_total (top s) (top r) with h | h
      · obtain ⟨a, b, hb, ha, hab⟩ := reduce r s hr hs h hN
        exact ⟨a, b, fun _ => hb, fun _ => ha, hab⟩
      · obtain ⟨a, b, hb, ha, hab⟩ := reduce s r hs hr h (by omega)
        exact ⟨b, a, fun _ => ha, fun _ => hb, hab.symm⟩
  obtain ⟨a, b, _, ha, hab⟩ := aux _ p q rfl
  exact ⟨a, b, ha hq, hab⟩

private abbrev skewOre : OreLocalization.OreSet ((SkewPolynomial F)⁰) := by
  letI := skewNoZeroDivisors hinj
  have hex (p : SkewPolynomial F) (q : (SkewPolynomial F)⁰) :
      ∃ a : (SkewPolynomial F)⁰, ∃ b : SkewPolynomial F, (a : SkewPolynomial F) * p = b * q := by
    obtain ⟨a, b, ha, hab⟩ := commonLeft hinj p q (mem_nonZeroDivisors_iff_ne_zero.mp q.property)
    exact ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩, b, hab⟩
  exact OreLocalization.oreSetOfNoZeroDivisors
    (fun p q => (hex p q).choose_spec.choose) (fun p q => (hex p q).choose)
    (fun p q => (hex p q).choose_spec.choose_spec)

end Ore

universe u

private abbrev K := ULift.{u} (ZMod 3)
private abbrev P := Polynomial K.{u}
private abbrev F := FractionRing P.{u}
private abbrev S := SkewPolynomial F.{u}
private abbrev W := FreeMonoid (Fin 3)
private abbrev R := MonoidAlgebra K.{u} W

local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance charThree : CharP F.{u} 3 :=
  charP_of_injective_algebraMap (IsFractionRing.injective P F) 3

local instance twistAction : MulSemiringAction (Multiplicative ℕ) F.{u} where
  smul n a := iterateFrobenius F 3 n.toAdd a
  one_smul a := pow_one a
  mul_smul m n a := iterateFrobenius_add_apply F 3 m.toAdd n.toAdd a
  smul_zero n := map_zero (iterateFrobenius F 3 n.toAdd)
  smul_add n := map_add (iterateFrobenius F 3 n.toAdd)
  smul_one n := map_one (iterateFrobenius F 3 n.toAdd)
  smul_mul n := map_mul (iterateFrobenius F 3 n.toAdd)

private theorem twistInjective (n : ℕ) :
    Function.Injective (fun a : F.{u} => Multiplicative.ofAdd n • a) :=
  iterateFrobenius_inj F 3 n

local instance skewNoZero : NoZeroDivisors S.{u} := skewNoZeroDivisors twistInjective
local instance ore : OreLocalization.OreSet (S.{u}⁰) := skewOre twistInjective

private abbrev D := OreLocalization (S.{u}⁰) S.{u}

local instance divisionD : DivisionRing D.{u} where
  __ := (inferInstance : Ring D.{u})
  __ := (inferInstance : GroupWithZero D.{u})
  nnqsmul := fun r a => NNRat.castRec r * a
  qsmul := fun r a => Rat.castRec r * a

local instance intModuleD : Module ℤ D.{u} := AddCommGroup.toIntModule D.{u}

private abbrev j : S.{u} →+* D.{u} := OreLocalization.numeratorRingHom

private theorem jInjective : Function.Injective j.{u} :=
  OreLocalization.numeratorHom_inj (fun _ hx => hx.1)

private abbrev frac : P.{u} →+* F.{u} := algebraMap P F

private abbrev base : K.{u} →+* F.{u} := frac.comp Polynomial.C

private def x : F.{u} := frac Polynomial.X

private theorem fracInjective : Function.Injective frac.{u} :=
  IsFractionRing.injective P F

private theorem twistBase (i : ℕ) (a : K.{u}) :
    Multiplicative.ofAdd i • base a = base a := by
  change iterateFrobenius F 3 i (base a) = _
  induction i with
  | zero => exact pow_one _
  | succ i ih =>
    rw [show i + 1 = i + 1 from rfl, iterateFrobenius_add_apply, iterateFrobenius_one_apply]
    have h : a ^ 3 = a := ULift.ext _ _ (ZMod.pow_card a.down)
    rw [← map_pow, h, ih]

private def code : List (Fin 3) → ℕ
  | [] => 0
  | a :: w => a.val + 3 * code w

private theorem codeInjective {v w : List (Fin 3)} (hlen : v.length = w.length)
    (hc : code v = code w) : v = w := by
  induction v generalizing w with
  | nil => simpa using hlen.symm
  | cons a v ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      simp only [code] at hc
      have ha := a.isLt
      have hb := b.isLt
      have hab : a = b := Fin.ext (by omega)
      have hvw : code v = code w := by omega
      exact congrArg₂ List.cons hab (ih (by simpa using hlen) hvw)

private def gen (a : Fin 3) : S.{u} := monomial 1 (x ^ a.val)

private def words : W →* S.{u} := FreeMonoid.lift gen

private theorem wordsCode (w : List (Fin 3)) :
    words.{u} (FreeMonoid.ofList w) = monomial w.length (x ^ code w) := by
  induction w with
  | nil =>
    simp [words, code, monomial_zero_left]
    exact (map_one (CRingHom (R := F))).symm
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl, FreeMonoid.ofList_append, map_mul, ih]
    change monomial 1 (x ^ a.val) * monomial w.length (x ^ code w) =
      monomial (w.length + 1) (x ^ (a.val + 3 * code w))
    rw [monomial_mul_monomial, φ_iterate_apply]
    change monomial (1 + w.length) (x ^ a.val * (x ^ code w) ^ 3) = _
    rw [Nat.add_comm 1 w.length, ← pow_mul, ← pow_add, Nat.mul_comm (code w) 3]

private def intoSkew : R.{u} →+* S.{u} :=
  MonoidAlgebra.liftNCRingHom (CRingHom.comp base) words (by
    intro a w
    rw [← FreeMonoid.ofList_toList w, wordsCode]
    change C (base a) * _ = _ * C (base a)
    rw [← monomial_zero_left, monomial_mul_monomial, monomial_mul_monomial,
      zero_add, add_zero, φ_iterate_apply, φ_iterate_apply]
    rw [twistBase, show Multiplicative.ofAdd 0 = 1 from rfl, one_smul, mul_comm])

private theorem intoSingle (a : K.{u}) (w : W) :
    intoSkew (MonoidAlgebra.single w a) =
      monomial w.toList.length (base a * x ^ code w.toList) := by
  rw [intoSkew, MonoidAlgebra.liftNCRingHom_single, ← FreeMonoid.ofList_toList w, wordsCode]
  change C (base a) * monomial _ _ = _
  rw [← monomial_zero_left, monomial_mul_monomial, zero_add, φ_iterate_apply]
  simp only [FreeMonoid.toList_ofList, show Multiplicative.ofAdd 0 = 1 from rfl, one_smul]

private theorem coeffInto (r : R.{u}) (n : ℕ) :
    (intoSkew r).coeff n = frac (∑ w ∈ r.coeff.support,
      if w.toList.length = n then Polynomial.monomial (code w.toList) (r.coeff w) else 0) := by
  classical
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single r]
  rw [Finsupp.sum, map_sum, map_sum]
  change (∑ w ∈ r.coeff.support, intoSkew (MonoidAlgebra.single w (r.coeff w))).coeff n = _
  let c : S →+ F :=
    { toFun := fun p => p.coeff n
      map_zero' := coeff_zero n
      map_add' := fun p q => coeff_add p q n }
  change c (∑ w ∈ r.coeff.support, intoSkew (MonoidAlgebra.single w (r.coeff w))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (intoSkew (MonoidAlgebra.single w (r.coeff w))).coeff n = _
  rw [intoSingle, coeff_monomial]
  split_ifs
  · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl
  · rw [map_zero]

private theorem intoInjective : Function.Injective intoSkew.{u} := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  change r.coeff w = 0
  by_contra hn
  have he := coeffInto r w.toList.length
  rw [hr, coeff_zero, ← map_zero frac] at he
  have hz := congrArg (fun p : P => p.coeff (code w.toList)) (fracInjective he.symm)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hz
  rw [Finset.sum_eq_single w] at hz
  · exact hn (by simpa using hz)
  · intro v _ hv
    by_cases h : v.toList.length = w.toList.length
    · have hcode : code v.toList ≠ code w.toList := fun hc =>
        hv (FreeMonoid.toList.injective (codeInjective h hc))
      simp [h, Polynomial.coeff_monomial, hcode]
    · simp [h]
  · exact fun h => (h (Finsupp.mem_support_iff.mpr hn)).elim

private theorem coeffIntoZero (r : R.{u}) : (intoSkew r).coeff 0 = base (r.coeff 1) := by
  classical
  rw [coeffInto, Finset.sum_eq_single 1]
  · simp [code, Polynomial.monomial_zero_left]
  · intro w _ hw
    have hn : w.toList.length ≠ 0 := by
      intro h
      exact hw (FreeMonoid.toList.injective (List.length_eq_zero_iff.mp h))
    simp [hn]
  · intro h
    have hz : r.coeff 1 = 0 := by simpa [Finsupp.mem_support_iff] using h
    simp [hz]

private def coeffAdd (n : ℕ) : S.{u} →+ F.{u} where
  toFun p := p.coeff n
  map_zero' := coeff_zero n
  map_add' p q := coeff_add p q n

private def frobPoly (p : S.{u}) : S.{u} := p.sum fun i a => monomial i (φ a)

private theorem coeffFrob (p : S.{u}) : (frobPoly p).coeff 0 = φ (p.coeff 0) := by
  classical
  change coeffAdd 0 (frobPoly p) = _
  rw [frobPoly, SkewPolynomial.sum_def, map_sum, Finset.sum_eq_single 0]
  · change (monomial 0 (φ (p.coeff 0))).coeff 0 = _
    simp
  · intro i _ hi
    change (monomial i (φ (p.coeff i))).coeff 0 = 0
    simp [coeff_monomial, hi]
  · intro h
    change (monomial 0 (φ (p.coeff 0))).coeff 0 = 0
    have hz : p.coeff 0 = 0 := by simpa [SkewPolynomial.mem_support_iff] using h
    simp [hz]

private theorem coeffMulConst (p : S.{u}) (a : F.{u}) :
    (p * C a).coeff 0 = p.coeff 0 * a := by
  classical
  conv_lhs => rw [← sum_monomial p, SkewPolynomial.sum_def, Finset.sum_mul]
  change coeffAdd 0 (∑ i ∈ p.support, monomial i (p.coeff i) * C a) = _
  simp only [map_sum, monomial_mul_C]
  rw [Finset.sum_eq_single 0]
  · change (monomial 0 (p.coeff 0 * ((φ : F → F)^[0]) a)).coeff 0 = _
    simp
  · intro i _ hi
    change (monomial i _ : S).coeff 0 = 0
    simp [coeff_monomial, hi]
  · intro h
    have hz : p.coeff 0 = 0 := by simpa [SkewPolynomial.mem_support_iff] using h
    change (monomial 0 _ : S).coeff 0 = 0
    simp [hz]

private abbrev emb : R.{u} →+* D.{u} := j.comp intoSkew

private def t : D.{u} := j (X : S)
private def c : D.{u} := j (C x)
private def s : D.{u} := t⁻¹ * c * t

private theorem tNe : t.{u} ≠ 0 := by
  intro h
  have hz : (X : S.{u}) = 0 := jInjective (h.trans (map_zero j).symm)
  have := congrArg (fun p : S => p.coeff 1) hz
  simp [coeff_X] at this

private theorem ts : t.{u} * s = c * t := by
  rw [s, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ tNe, one_mul]

private theorem commX (p : S.{u}) : t * j p = j (frobPoly p) * t := by
  rw [t, ← map_mul, ← map_mul, SkewPolynomial.X_mul]
  rfl

private theorem secondAugZero (p r : R.{u}) (h : emb p + emb r * s = 0) :
    r.coeff 1 = 0 := by
  have h' := congrArg (fun d => t * d) h
  change t * (j (intoSkew p) + j (intoSkew r) * s) = t * 0 at h'
  rw [mul_zero, mul_add, ← mul_assoc, commX, commX, mul_assoc (j (frobPoly (intoSkew r))),
    ts, ← mul_assoc, ← add_mul] at h'
  have hz : j (frobPoly (intoSkew p)) + j (frobPoly (intoSkew r)) * c = 0 :=
    (mul_eq_zero.mp h').resolve_right tNe
  rw [c, ← map_mul, ← map_add, ← map_zero j] at hz
  have he := congrArg (fun a : S => a.coeff 0) (jInjective hz)
  rw [coeff_zero, coeff_add, coeffMulConst, coeffFrob, coeffFrob, coeffIntoZero, coeffIntoZero] at he
  change (Multiplicative.ofAdd 1 • base (p.coeff 1)) +
    (Multiplicative.ofAdd 1 • base (r.coeff 1)) * x = 0 at he
  rw [twistBase, twistBase] at he
  change frac (Polynomial.C (p.coeff 1)) +
    frac (Polynomial.C (r.coeff 1)) * frac Polynomial.X = 0 at he
  rw [← map_mul, ← map_add, ← map_zero frac] at he
  have hc := congrArg (fun a : P => a.coeff 1) (fracInjective he)
  simpa [Polynomial.coeff_C_mul] using hc

private def letter (a : Fin 3) : R.{u} := MonoidAlgebra.single (FreeMonoid.of a) 1

private theorem embLetter (a : Fin 3) : emb (letter a : R.{u}) = c ^ a.val * t := by
  change j (intoSkew (letter a)) = _
  rw [letter, intoSingle]
  change j (monomial 1 (base 1 * x ^ (a.val + 3 * 0))) = _
  rw [map_one base, one_mul, Nat.mul_zero, add_zero, c, t, ← map_pow, ← map_mul]
  change j (monomial 1 (x ^ a.val)) = j (CRingHom x ^ a.val * X)
  rw [← map_pow (CRingHom (R := F))]
  rw [CRingHom_eq_C, ← monomial_one_one_eq_X, C_mul_monomial, mul_one]

private def stripBasis (w : W) : K.{u} →+ R.{u} :=
  match w.toList.reverse with
  | [] => 0
  | b :: v =>
    if b = 0 then (MonoidAlgebra.lsingle (FreeMonoid.ofList v.reverse) : K →ₗ[K] R).toAddMonoidHom
    else 0

private def strip : R.{u} →+ R.{u} :=
  (Finsupp.liftAddHom stripBasis).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem stripSingle (w : W) (a : K.{u}) :
    strip (MonoidAlgebra.single w a) = stripBasis w a := by
  change Finsupp.liftAddHom stripBasis (Finsupp.single w a) = _
  simp

private theorem stripMulSingle (f : R.{u}) (w : W) (hw : w ≠ 1) (a : K.{u}) :
    strip (f * MonoidAlgebra.single w a) = f * strip (MonoidAlgebra.single w a) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_mul, map_add, hf, hg]
  | single v b =>
    rw [MonoidAlgebra.single_mul_single, stripSingle, stripSingle]
    rcases hr : w.toList.reverse with _ | ⟨i, l⟩
    · exact (hw (FreeMonoid.toList.injective (by simpa using hr))).elim
    · simp [stripBasis, hr]
      split_ifs with h
      · simp [MonoidAlgebra.lsingle_apply]
      · simp

private theorem stripMul (f r : R.{u}) (hr : r.coeff 1 = 0) :
    strip (f * r) = f * strip r := by
  classical
  have h : r = ∑ w ∈ r.coeff.support, MonoidAlgebra.single w (r.coeff w) :=
    (r.sum_coeff_single).symm
  conv_lhs => arg 2; rw [h]
  conv_rhs => arg 2; arg 2; rw [h]
  simp only [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  apply stripMulSingle
  intro he
  exact Finsupp.mem_support_iff.mp hw (he ▸ hr)

set_option maxHeartbeats 1500000 in
private theorem cNe : c.{u} ≠ 0 := by
  intro h
  have hz : (C x : S.{u}) = 0 := jInjective (h.trans (map_zero j).symm)
  have hx : x = 0 := by simpa using congrArg (fun p : S.{u} => p.coeff 0) hz
  exact Polynomial.X_ne_zero (fracInjective (hx.trans (map_zero frac).symm))

private theorem letterZero : emb (letter 0 : R.{u}) = t := by
  simpa using embLetter (0 : Fin 3)

private theorem letterOne : emb (letter 1 : R.{u}) = c * t := by
  simpa using embLetter (1 : Fin 3)

private theorem letterTwo : emb (letter 2 : R.{u}) = (c * c) * t := by
  simpa [pow_two] using embLetter (2 : Fin 3)

private theorem stripZero : strip (letter 0 : R.{u}) = 1 := by
  rw [letter, stripSingle]
  change MonoidAlgebra.single (1 : W) (1 : K.{u}) = 1
  rfl

private theorem stripOne : strip (letter 1 : R.{u}) = 0 := by
  rw [letter, stripSingle]
  rfl

local instance moduleD : Module R.{u} D.{u} := Module.compHom D emb

private def eval : (Fin 2 → R.{u}) →ₗ[R.{u}] D.{u} where
  toFun v := emb (v 0) + emb (v 1) * s
  map_add' v w := by
    change emb (v 0 + w 0) + emb (v 1 + w 1) * s =
      (emb (v 0) + emb (v 1) * s) + (emb (w 0) + emb (w 1) * s)
    simp only [map_add, add_mul]
    abel
  map_smul' a v := by
    change emb (a * v 0) + emb (a * v 1) * s =
      emb a * (emb (v 0) + emb (v 1) * s)
    simp only [map_mul, mul_add, mul_assoc]

private abbrev q := eval.{u}.rangeRestrict

private theorem evalZero (v : q.{u}.ker) :
    emb (v.val 0) + emb (v.val 1) * s = 0 := by
  have h := LinearMap.mem_ker.mp v.property
  exact congrArg Subtype.val h

private def kvec (i j : Fin 3) : Fin 2 → R.{u} := ![-letter j, letter i]

private def k0 : q.{u}.ker := ⟨kvec 0 1, by
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change emb (-letter 1) + emb (letter 0) * s = 0
  rw [map_neg, letterOne, letterZero, ts, neg_add_cancel]⟩

private theorem nextRelation {A : Type*} [Ring A] (b d e : A) (h : d * e = b * d) :
    -(b * b * d) + b * d * e = 0 := by
  rw [mul_assoc b d e, h, ← mul_assoc b b d, neg_add_cancel]

private def k1 : q.{u}.ker := ⟨kvec 1 2, by
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change emb (-letter 2) + emb (letter 1) * s = 0
  rw [map_neg, letterTwo, letterOne]
  exact nextRelation c t s ts⟩

private def detect : q.{u}.ker →+ D.{u} where
  toFun v := emb (strip (v.val 1))
  map_zero' := by change emb (strip 0) = 0; simp
  map_add' v w := by
    change emb (strip (v.val 1 + w.val 1)) = emb (strip (v.val 1)) + emb (strip (w.val 1))
    simp only [map_add]

set_option maxHeartbeats 1500000 in
private theorem detect_smul (a : R.{u}) (v : q.{u}.ker) :
    detect (a • v) = emb a * detect v := by
  change emb (strip (a * v.val 1)) = emb a * emb (strip (v.val 1))
  rw [stripMul a _ (secondAugZero _ _ (evalZero v)), map_mul]

private def detector : D.{u} ⊗[ℤ] q.{u}.ker →ₗ[ℤ] D.{u} :=
  TensorProduct.lift
    ({ toFun := fun a => (LinearMap.mulLeft ℤ a).comp detect.toIntLinearMap
       map_zero' := by
         apply LinearMap.ext
         intro v
         change 0 * detect v = 0
         exact zero_mul _
       map_add' := fun a b => by
         apply LinearMap.ext
         intro v
         exact add_mul a b (detect v) } : D.{u} →+ (q.{u}.ker →ₗ[ℤ] D.{u})).toIntLinearMap

private theorem detector_tmul (a : D.{u}) (v : q.{u}.ker) :
    detector (a ⊗ₜ[ℤ] v) = a * detect v := by
  exact TensorProduct.lift.tmul a v

open OMA.S_mo_475352 (balancingRelations)

private theorem detectorVanishing : balancingRelations (V := q.{u}.ker) emb ≤
    detector.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, r, v, rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub, detector_tmul, detector_tmul, detect_smul, mul_assoc, sub_self]

private abbrev B := balancingRelations (V := Fin 2 → R.{u}) emb

private def bt (a : D.{u}) (v : Fin 2 → R.{u}) :
    (D.{u} ⊗[ℤ] (Fin 2 → R.{u})) ⧸ B.{u} :=
  B.mkQ (a ⊗ₜ[ℤ] v)

private theorem bt_balance (a : D.{u}) (r : R.{u}) (v : Fin 2 → R.{u}) :
    bt (a * emb r) v = bt a (r • v) := by
  apply sub_eq_zero.mp
  unfold bt
  rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨a, r, v, rfl⟩

private theorem bt_pair (a : D.{u}) (p r : R.{u}) :
    bt a ![p, r] = bt (a * emb p) ![1, 0] + bt (a * emb r) ![0, 1] := by
  have h : (![p, r] : Fin 2 → R.{u}) =
      p • (![1, 0] : Fin 2 → R.{u}) + r • ![0, 1] := by
    funext i
    fin_cases i <;> simp [Pi.add_apply, smul_eq_mul]
  rw [h, bt_balance, bt_balance]
  simp only [bt, TensorProduct.tmul_add, map_add]

private theorem bt_relations :
    bt c ![-letter 1, letter 0] = bt 1 ![-letter 2, letter 1] := by
  rw [bt_pair c (-letter 1) (letter 0), bt_pair 1 (-letter 2) (letter 1)]
  simp only [map_neg, letterZero, letterOne, letterTwo, mul_neg, one_mul, mul_assoc]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
private theorem witness : type_of% @OMA.S_mo_475352.main := by
  refine ⟨R, D, inferInstance, inferInstance, emb,
    jInjective.comp intoInjective, eval.range, 2, q, eval.surjective_rangeRestrict, ?_⟩
  refine ⟨(c ⊗ₜ[ℤ] k0) - (1 ⊗ₜ[ℤ] k1), ?_, ?_⟩
  · intro h
    have hz := LinearMap.mem_ker.mp (detectorVanishing h)
    rw [map_sub, detector_tmul, detector_tmul] at hz
    change c * emb (strip (letter 0)) - 1 * emb (strip (letter 1)) = 0 at hz
    apply cNe
    simpa only [stripZero, stripOne, map_one, map_zero, mul_one, mul_zero, sub_zero] using hz
  · change _ ∈ B
    rw [← Submodule.ker_mkQ B, LinearMap.mem_ker, map_sub, map_sub,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact sub_eq_zero.mpr bt_relations

end
end OMA.Mo475352

theorem OMA.solution : type_of% @OMA.S_mo_475352.main :=
  OMA.Mo475352.witness
