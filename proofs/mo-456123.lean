import OMAStatements.S_mo_456123

open OMA.S_mo_456123

namespace OMA.Mo456123Proof

open Monoid (CoprodI PushoutI)
open Monoid.CoprodI (Word)

set_option maxHeartbeats 1000000 in
lemma free_product_injective
    {I J : Type*} {A : I → Type*} {B : J → Type*} {C : Type*}
    [∀ i, Group (A i)] [∀ j, Group (B j)] [Group C]
    (φ : ∀ j, C →* B j) (hφ : ∀ j, Function.Injective (φ j))
    (σ : I → J) (hσ : Function.Injective σ)
    (e : ∀ i, A i →* B (σ i))
    (he : ∀ i x, x ≠ 1 → e i x ∉ (φ (σ i)).range) :
    Function.Injective
      (CoprodI.lift (fun i => (PushoutI.of (φ := φ) (σ i)).comp (e i))) := by
  classical
  let f : CoprodI A →* PushoutI φ :=
    CoprodI.lift (fun i => (PushoutI.of (φ := φ) (σ i)).comp (e i))
  change Function.Injective f
  have hw (w : Word A) :
      ∃ v : Word B, v.fstIdx = w.fstIdx.map σ ∧ PushoutI.Reduced φ v ∧
        PushoutI.ofCoprodI (φ := φ) v.prod = f w.prod ∧
        (v = Word.empty → w = Word.empty) := by
    induction w using Word.consRecOn with
    | empty =>
      refine ⟨Word.empty, rfl, ?_, by simp only [Word.prod_empty, map_one], fun _ => rfl⟩
      intro g hg
      simp [Word.empty] at hg
    | cons i m w htail hm ih =>
      obtain ⟨v, hidx, hv, hprod, _⟩ := ih
      have hvIdx : v.fstIdx ≠ some (σ i) := by
        intro h
        have hmap : w.fstIdx.map σ = (some i).map σ := hidx.symm.trans h
        apply htail
        cases hopt : w.fstIdx with
        | none => simp [hopt] at hmap
        | some j =>
          have hj : σ j = σ i := by simpa [hopt] using hmap
          simpa only [hopt] using congrArg (fun k : I => some k) (hσ hj)
      have hout := he i m hm
      have hn : e i m ≠ 1 := by
        intro h
        apply hout
        rw [h]
        exact one_mem _
      let v' := Word.cons (e i m) v hvIdx hn
      refine ⟨v', by simp only [v', Word.fstIdx_cons, Option.map_some], ?_, ?_, ?_⟩
      · intro g hg
        change g ∈ (⟨σ i, e i m⟩ : Sigma B) :: v.toList at hg
        rcases List.mem_cons.mp hg with h | h
        · subst g
          exact hout
        · exact hv g h
      · simp only [v', Word.prod_cons, map_mul, PushoutI.ofCoprodI_of, hprod,
          f, CoprodI.lift_of, MonoidHom.comp_apply]
      · intro h
        have h' := congrArg (fun u : Word B => u.fstIdx) h
        have hnone : some (σ i) = none := by
          calc
            some (σ i) = v'.fstIdx := (Word.fstIdx_cons _ _ _ _).symm
            _ = (Word.empty : Word B).fstIdx := h'
            _ = none := rfl
        cases hnone
  intro x y h
  have hf : f (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  let w : Word A := Word.equiv (x * y⁻¹)
  have hwx : w.prod = x * y⁻¹ :=
    (Word.equiv : CoprodI A ≃ Word A).symm_apply_apply _
  obtain ⟨v, _, hred, hprod, hempty⟩ := hw w
  have hvone : PushoutI.ofCoprodI (φ := φ) v.prod = 1 := by
    rw [hprod, hwx, hf]
  have hmem : PushoutI.ofCoprodI (φ := φ) v.prod ∈ (PushoutI.base φ).range := by
    rw [hvone]
    exact one_mem _
  have hve : v = Word.empty := PushoutI.Reduced.eq_empty_of_mem_range hφ hred hmem
  apply eq_of_mul_inv_eq_one
  rw [← hwx, hempty hve, Word.prod_empty]

abbrev Integers := Multiplicative ℤ

def intGenerator : Integers := Multiplicative.ofAdd 1

def intPowers {K : Type*} [Group K] (x : K) : Integers →* K where
  toFun n := x ^ n.toAdd
  map_one' := zpow_zero x
  map_mul' m n := zpow_add x m.toAdd n.toAdd

def halve : MulAut (Multiplicative ℚ) where
  toFun x := Multiplicative.ofAdd (x.toAdd / 2)
  invFun x := Multiplicative.ofAdd (x.toAdd * 2)
  left_inv x := by
    change x.toAdd / 2 * 2 = x.toAdd
    ring
  right_inv x := by
    change x.toAdd * 2 / 2 = x.toAdd
    ring
  map_mul' x y := by
    change (x.toAdd + y.toAdd) / 2 = x.toAdd / 2 + y.toAdd / 2
    ring

abbrev Affine :=
  SemidirectProduct (Multiplicative ℚ) Integers (intPowers halve)

def rationalCast : Integers →* Multiplicative ℚ where
  toFun n := Multiplicative.ofAdd (n.toAdd : ℚ)
  map_one' := by
    change ((0 : ℤ) : ℚ) = 0
    exact Int.cast_zero
  map_mul' m n := by
    change ((m.toAdd + n.toAdd : ℤ) : ℚ) = (m.toAdd : ℚ) + (n.toAdd : ℚ)
    exact Int.cast_add _ _

def translateAffine : Integers →* Affine :=
  (SemidirectProduct.inl : Multiplicative ℚ →* Affine).comp rationalCast

def dilateAffine : Integers →* Affine := SemidirectProduct.inr

lemma translateAffine_injective : Function.Injective translateAffine := by
  intro m n h
  have h' := congrArg (fun q : Affine => q.left.toAdd) h
  change (m.toAdd : ℚ) = (n.toAdd : ℚ) at h'
  change m.toAdd = n.toAdd
  exact_mod_cast h'

lemma dilateAffine_injective : Function.Injective dilateAffine := by
  intro m n h
  exact congrArg (fun q : Affine => q.right) h

def translation : Affine := translateAffine intGenerator

def dilation : Affine := dilateAffine intGenerator

lemma affine_relation : dilation⁻¹ * translation * dilation = translation ^ 2 := by
  let z : Integers := intGenerator
  let r : Multiplicative ℚ := rationalCast z
  change (SemidirectProduct.inr z : Affine)⁻¹ * SemidirectProduct.inl r *
    SemidirectProduct.inr z = (SemidirectProduct.inl r : Affine) ^ 2
  calc
    _ = (SemidirectProduct.inl ((intPowers halve z)⁻¹ r) : Affine) := by
      simpa only [map_inv] using
        (SemidirectProduct.inl_aut_inv (φ := intPowers halve) z r).symm
    _ = (SemidirectProduct.inl (r ^ 2) : Affine) := by
      apply congrArg (fun q : Multiplicative ℚ => (SemidirectProduct.inl q : Affine))
      have hz : intPowers halve z = halve := zpow_one _
      rw [hz, pow_two] <;>
        change ((1 : ℤ) : ℚ) * 2 = ((1 : ℤ) : ℚ) + ((1 : ℤ) : ℚ) <;>
        norm_num
    _ = _ := map_pow _ _ _

def middleMap : Bool → Integers →* Affine
  | false => dilateAffine
  | true => translateAffine

def endpointMap : Bool → Integers →* Affine
  | false => translateAffine
  | true => dilateAffine

lemma middleMap_injective (i : Bool) : Function.Injective (middleMap i) := by
  cases i
  · exact dilateAffine_injective
  · exact translateAffine_injective

lemma endpoint_outside (i : Bool) (k : Integers) (hk : k ≠ 1) :
    endpointMap i k ∉ (middleMap i).range := by
  cases i
  · rintro ⟨l, h⟩
    have hh := congrArg (fun q : Affine => q.left.toAdd) h
    change (0 : ℚ) = (k.toAdd : ℚ) at hh
    apply hk
    change k.toAdd = 0
    exact_mod_cast hh.symm
  · rintro ⟨l, h⟩
    have hh := congrArg (fun q : Affine => q.right) h
    change (1 : Integers) = k at hh
    exact hk hh.symm

abbrev PathGroup := PushoutI middleMap

def pathOf (i : Bool) : Affine →* PathGroup := PushoutI.of (φ := middleMap) i

lemma middle_identification : pathOf false dilation = pathOf true translation :=
  (PushoutI.of_apply_eq_base middleMap false intGenerator).trans
    (PushoutI.of_apply_eq_base middleMap true intGenerator).symm

abbrev FreeEndpoints := CoprodI (fun _ : Bool => Integers)

def pathSide : Bool → Bool → Bool
  | false, i => i
  | true, i => Bool.not i

lemma pathSide_injective (b : Bool) : Function.Injective (pathSide b) := by
  intro i j h
  cases b <;> cases i <;> cases j <;> simp_all [pathSide]

def outerMap (b : Bool) : FreeEndpoints →* PathGroup :=
  CoprodI.lift (M := fun _ : Bool => Integers)
    (fun i => (pathOf (pathSide b i)).comp (endpointMap (pathSide b i)))

lemma outerMap_injective (b : Bool) : Function.Injective (outerMap b) :=
  free_product_injective (A := fun _ : Bool => Integers)
    middleMap middleMap_injective (pathSide b) (pathSide_injective b)
    (fun i => endpointMap (pathSide b i)) (fun i => endpoint_outside (pathSide b i))

def endpointLetter (i : Bool) : FreeEndpoints :=
  CoprodI.of (M := fun _ : Bool => Integers) (i := i) intGenerator

lemma outerMap_letter (b i : Bool) :
    outerMap b (endpointLetter i) =
      pathOf (pathSide b i) (endpointMap (pathSide b i) intGenerator) := by
  simp only [outerMap, endpointLetter, CoprodI.lift_of, MonoidHom.comp_apply]

abbrev CycleGroup := PushoutI outerMap

def cycleOf (b : Bool) : PathGroup →* CycleGroup := PushoutI.of (φ := outerMap) b

def pathStart (b : Bool) : CycleGroup := cycleOf b (pathOf false translation)

def pathMiddle (b : Bool) : CycleGroup := cycleOf b (pathOf true translation)

def pathEnd (b : Bool) : CycleGroup := cycleOf b (pathOf true dilation)

lemma first_identification : pathStart false = pathEnd true := by
  have h := (PushoutI.of_apply_eq_base outerMap false (endpointLetter false)).trans
    (PushoutI.of_apply_eq_base outerMap true (endpointLetter false)).symm
  simp only [outerMap_letter] at h
  exact h

lemma second_identification : pathStart true = pathEnd false := by
  have h := (PushoutI.of_apply_eq_base outerMap true (endpointLetter true)).trans
    (PushoutI.of_apply_eq_base outerMap false (endpointLetter true)).symm
  simp only [outerMap_letter] at h
  exact h

lemma path_first_relation (b : Bool) :
    (pathMiddle b)⁻¹ * pathStart b * pathMiddle b = pathStart b ^ 2 := by
  have h := congrArg (fun g : Affine => cycleOf b (pathOf false g)) affine_relation
  simp only [map_mul, map_inv, map_pow, middle_identification] at h
  exact h

lemma path_second_relation (b : Bool) :
    (pathEnd b)⁻¹ * pathMiddle b * pathEnd b = pathMiddle b ^ 2 := by
  have h := congrArg (fun g : Affine => cycleOf b (pathOf true g)) affine_relation
  simp only [map_mul, map_inv, map_pow] at h
  exact h

lemma pathStart_ne_one : pathStart false ≠ 1 := by
  intro h
  change cycleOf false (pathOf false translation) = 1 at h
  have h₁ : pathOf false translation = 1 :=
    PushoutI.of_injective (φ := outerMap) outerMap_injective false
      (h.trans (map_one (cycleOf false)).symm)
  have h₂ : translation = 1 :=
    PushoutI.of_injective (φ := middleMap) middleMap_injective false
      (h₁.trans (map_one (pathOf false)).symm)
  have h₃ : intGenerator = 1 :=
    translateAffine_injective (h₂.trans (map_one translateAffine).symm)
  change (1 : ℤ) = 0 at h₃
  omega

def cyclePoint (i : Fin 4) : CycleGroup :=
  match i.val with
  | 0 => pathStart false
  | 1 => pathMiddle false
  | 2 => pathStart true
  | _ => pathMiddle true

lemma cycle_relation (i : Fin 4) :
    (cyclePoint (i + 1))⁻¹ * cyclePoint i * cyclePoint (i + 1) = cyclePoint i ^ 2 := by
  fin_cases i
  · exact path_first_relation false
  · change (pathStart true)⁻¹ * pathMiddle false * pathStart true = pathMiddle false ^ 2
    rw [second_identification]
    exact path_second_relation false
  · exact path_first_relation true
  · change (pathStart false)⁻¹ * pathMiddle true * pathStart false = pathMiddle true ^ 2
    rw [first_identification]
    exact path_second_relation true

abbrev Model := Equiv.Perm (Fin 4 × CycleGroup)

def advance : Model where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv := by
    rintro ⟨i, x⟩
    change (i + 1 - 1, x) = (i, x)
    rw [add_sub_cancel_right]
  right_inv := by
    rintro ⟨i, x⟩
    change (i - 1 + 1, x) = (i, x)
    rw [sub_add_cancel]

def actByCycle : Model where
  toFun p := (p.1, cyclePoint p.1 * p.2)
  invFun p := (p.1, (cyclePoint p.1)⁻¹ * p.2)
  left_inv := by
    rintro ⟨i, x⟩
    change (i, (cyclePoint i)⁻¹ * (cyclePoint i * x)) = (i, x)
    simp only [inv_mul_cancel_left]
  right_inv := by
    rintro ⟨i, x⟩
    change (i, cyclePoint i * ((cyclePoint i)⁻¹ * x)) = (i, x)
    simp only [mul_inv_cancel_left]

lemma advance_four : advance ^ 4 = 1 := by
  rw [show advance ^ 4 = advance ^ 2 * advance ^ 2 from pow_add advance 2 2, pow_two]
  apply Equiv.ext
  rintro ⟨i, x⟩
  change (i + 1 + 1 + 1 + 1, x) = (i, x)
  have h : (1 : Fin 4) + (1 + (1 + 1)) = 0 := by decide
  simp only [add_assoc, h, add_zero]

set_option maxHeartbeats 1000000 in
lemma model_relation :
    (advance⁻¹ * actByCycle * advance)⁻¹ * actByCycle *
      (advance⁻¹ * actByCycle * advance) = actByCycle ^ 2 := by
  rw [pow_two]
  apply Equiv.ext
  rintro ⟨i, x⟩
  change
    (i + 1 - 1 + 1 - 1,
      (cyclePoint (i + 1 - 1 + 1))⁻¹ *
        (cyclePoint (i + 1 - 1) * (cyclePoint (i + 1) * x))) =
      (i, cyclePoint i * (cyclePoint i * x))
  have h := congrArg (fun g : CycleGroup => (i, g * x)) (cycle_relation i)
  simpa only [add_sub_cancel_right, pow_two, mul_assoc] using h

def modelGenerator : Gen → Model
  | Gen.t => advance
  | Gen.a => actByCycle

def modelHom : G →* Model :=
  PresentedGroup.toGroup (f := modelGenerator) (rels := rels) (by
    intro w hw
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · simpa only [map_pow, FreeGroup.lift_apply_of, modelGenerator] using advance_four
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, modelGenerator,
        model_relation, mul_inv_cancel])

lemma presented_a_ne_one : (PresentedGroup.of Gen.a : G) ≠ 1 := by
  intro h
  have ha : modelHom (PresentedGroup.of Gen.a) = actByCycle := by
    simp only [modelHom, PresentedGroup.toGroup.of, modelGenerator]
  have hp : actByCycle = 1 :=
    ha.symm.trans ((congrArg (fun x : G => modelHom x) h).trans (map_one modelHom))
  have hx := congrArg (fun p : Model => (p (0, 1)).2) hp
  change pathStart false * 1 = 1 at hx
  exact pathStart_ne_one (by simpa only [mul_one] using hx)

lemma presented_relation :
    (((PresentedGroup.of Gen.t : G)⁻¹ * PresentedGroup.of Gen.a *
      PresentedGroup.of Gen.t)⁻¹ * PresentedGroup.of Gen.a *
      ((PresentedGroup.of Gen.t : G)⁻¹ * PresentedGroup.of Gen.a *
        PresentedGroup.of Gen.t)) = (PresentedGroup.of Gen.a : G) ^ 2 := by
  have h : PresentedGroup.mk rels
      (((FreeGroup.of Gen.t)⁻¹ * FreeGroup.of Gen.a * FreeGroup.of Gen.t)⁻¹ *
        FreeGroup.of Gen.a *
        ((FreeGroup.of Gen.t)⁻¹ * FreeGroup.of Gen.a * FreeGroup.of Gen.t) *
        ((FreeGroup.of Gen.a) ^ 2)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [rels])
  apply eq_of_mul_inv_eq_one
  simpa only [PresentedGroup.of, map_mul, map_inv, map_pow] using h

lemma conjugating_power {K : Type*} [Group K] {x y : K}
    (h : y⁻¹ * x * y = x ^ 2) (n : ℕ) :
    (y ^ n)⁻¹ * x * y ^ n = x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (y ^ (n + 1))⁻¹ * x * y ^ (n + 1) =
          y⁻¹ * ((y ^ n)⁻¹ * x * y ^ n) * y := by
        simp only [pow_succ y n, mul_inv_rev, mul_assoc]
      _ = (y⁻¹ * x * y) ^ (2 ^ n) := by
        rw [ih]
        simpa only [inv_inv] using (conj_pow (a := y⁻¹) (b := x) (i := 2 ^ n)).symm
      _ = x ^ (2 ^ (n + 1)) := by
        rw [h, ← pow_mul, pow_succ' (2 : ℕ) n]

set_option maxHeartbeats 1000000 in
lemma finite_conjugate {K : Type*} [Group K] [Finite K] (x t : K)
    (h : (t⁻¹ * x * t)⁻¹ * x * (t⁻¹ * x * t) = x ^ 2) : x = 1 := by
  by_contra hx
  let y := t⁻¹ * x * t
  let n := orderOf x
  have hn : 0 < n := orderOf_pos x
  have hn₁ : n ≠ 1 := fun h₁ => hx (orderOf_eq_one_iff.mp h₁)
  have hy : orderOf y = n :=
    orderOf_injective ((MulAut.conj t)⁻¹).toMonoidHom ((MulAut.conj t)⁻¹).injective x
  have hyone : y ^ n = 1 := by
    rw [← hy]
    exact pow_orderOf_eq_one y
  have hpow : x ^ (2 ^ n) = x := by
    have hh := conjugating_power h n
    change (y ^ n)⁻¹ * x * y ^ n = x ^ (2 ^ n) at hh
    simpa only [hyone, inv_one, one_mul, mul_one] using hh.symm
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) _
  have hs : (2 : ℕ) ^ n - 1 + 1 = 2 ^ n := by omega
  have hxpow : x ^ (2 ^ n - 1) = 1 := by
    have hh : x ^ (2 ^ n - 1) * x = 1 * x := by
      rw [← pow_succ, hs, hpow, one_mul]
    exact mul_right_cancel hh
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn₁
  have hp₂ := hp.two_le
  letI : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ (2 : ℕ) ^ n - 1 :=
    (Nat.minFac_dvd n).trans (orderOf_dvd_of_pow_eq_one hxpow)
  have hcast : ((↑((2 : ℕ) ^ n - 1) : ZMod p)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hm : (2 : ZMod p) ^ n = 1 := by
    have hc := congrArg (fun k : ℕ => (k : ZMod p)) hs
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hcast, zero_add]
      using hc.symm
  have hne : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn.ne'] at hm
    exact zero_ne_one hm
  have hlt : p - 1 < p := by omega
  have hcop : n.Coprime (p - 1) :=
    Nat.coprime_of_lt_minFac (by omega) (show p - 1 < n.minFac from hlt)
  have horder : orderOf (2 : ZMod p) ∣ 1 := by
    have hh := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm)
      (ZMod.orderOf_dvd_card_sub_one hne)
    simpa only [hcop.gcd_eq_one] using hh
  have ht : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp horder)
  have he : (1 : ZMod p) + 1 = 1 + 0 :=
    (one_add_one_eq_two.trans ht).trans (add_zero (1 : ZMod p)).symm
  exact one_ne_zero (add_left_cancel he)

end OMA.Mo456123Proof

theorem OMA.solution : type_of% @OMA.S_mo_456123.main := by
  intro h
  apply OMA.Mo456123Proof.presented_a_ne_one
  refine Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mp h
    (PresentedGroup.of Gen.a) ?_
  intro H
  let f : G →* G ⧸ H.toSubgroup := QuotientGroup.mk' H.toSubgroup
  have hrel := congrArg (fun x : G => f x) OMA.Mo456123Proof.presented_relation
  simp only [map_mul, map_inv, map_pow] at hrel
  have ha := OMA.Mo456123Proof.finite_conjugate
    (f (PresentedGroup.of Gen.a)) (f (PresentedGroup.of Gen.t)) hrel
  change (PresentedGroup.of Gen.a : G) ∈ H.toSubgroup
  exact (QuotientGroup.eq_one_iff _).mp ha
