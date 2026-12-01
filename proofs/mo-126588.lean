import OMAStatements.S_mo_126588

open OMA.S_mo_126588
open CategoryTheory

namespace ModTwoPresentation

universe u

private abbrev Counterexample := Multiplicative (ZMod 3 × ZMod 3)

/-- Maschke's theorem makes the trivial representation projective in characteristic two. -/
private theorem homology_vanishes :
    Subsingleton ↥(groupHomology
      (Rep.trivial (ULift.{u} (ZMod 2)) (ULift.{u} Counterexample) (ULift.{u} (ZMod 2))) 2) := by
  classical
  let k := ULift.{u} (ZMod 2)
  let G := ULift.{u} Counterexample
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card G = 9 := by
    change Nat.card (ULift.{u} (Multiplicative (ZMod 3 × ZMod 3))) = 9
    rw [Nat.card_congr Equiv.ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_prod]
    simp [Nat.card_eq_fintype_card]
  let : NeZero (Nat.card G : k) := ⟨by
    rw [hcard]
    intro h
    have castZero := congrArg ULift.down h
    change ((9 : ℕ) : ZMod 2) = 0 at castZero
    exact (by decide : ¬ 2 ∣ (9 : ℕ)) ((ZMod.natCast_eq_zero_iff 9 2).mp castZero)⟩
  let A := Rep.trivial k G k
  apply ModuleCat.subsingleton_of_isZero
  exact (Rep.isZero_Tor_succ_of_projective A A 1).of_iso
    (groupHomologyIsoTor A 2)

private structure Heisenberg where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3

-- adapted from `Heisenberg.ext` in erdos-117.lean
private theorem Heisenberg.ext {a b : Heisenberg} (hx : a.x = b.x) (hy : a.y = b.y)
    (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

private def heisenbergMul (a b : Heisenberg) : Heisenberg :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩

private def heisenbergInv (a : Heisenberg) : Heisenberg :=
  ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

private instance : Group Heisenberg where
  mul := heisenbergMul
  one := ⟨0, 0, 0⟩
  inv := heisenbergInv
  mul_assoc a b c := by
    change heisenbergMul (heisenbergMul a b) c = heisenbergMul a (heisenbergMul b c)
    apply Heisenberg.ext <;> dsimp [heisenbergMul] <;> ring
  one_mul a := by
    change heisenbergMul ⟨0, 0, 0⟩ a = a
    apply Heisenberg.ext <;> simp [heisenbergMul]
  mul_one a := by
    change heisenbergMul a ⟨0, 0, 0⟩ = a
    apply Heisenberg.ext <;> simp [heisenbergMul]
  inv_mul_cancel a := by
    change heisenbergMul (heisenbergInv a) a = ⟨0, 0, 0⟩
    apply Heisenberg.ext <;> dsimp [heisenbergMul, heisenbergInv] <;> ring

private def heisenbergProjection : Heisenberg →* Counterexample where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

private def heisenbergCenter : Multiplicative (ZMod 3) →* Heisenberg where
  toFun t := ⟨0, 0, Multiplicative.toAdd t⟩
  map_one' := rfl
  map_mul' a b := by
    change ⟨0, 0, Multiplicative.toAdd (a * b)⟩ =
      heisenbergMul ⟨0, 0, Multiplicative.toAdd a⟩ ⟨0, 0, Multiplicative.toAdd b⟩
    apply Heisenberg.ext <;> simp [heisenbergMul]

-- adapted from `Heisenberg.commute_iff` in erdos-117.lean
private theorem Heisenberg.commute_iff (a b : Heisenberg) :
    Commute a b ↔ a.x * b.y = b.x * a.y := by
  change a * b = b * a ↔ _
  constructor
  · intro h
    have hz := congrArg Heisenberg.z h
    change a.z + b.z + a.x * b.y = b.z + a.z + b.x * a.y at hz
    exact add_left_cancel (by rwa [add_comm b.z a.z] at hz)
  · intro h
    change heisenbergMul a b = heisenbergMul b a
    apply Heisenberg.ext <;> simp [heisenbergMul, h, add_comm]

private theorem heisenbergCenter_commutes (t : Multiplicative (ZMod 3)) (b : Heisenberg) :
    Commute (heisenbergCenter t) b := by
  apply (Heisenberg.commute_iff _ _).2
  change 0 * b.y = b.x * 0
  simp

private theorem eq_heisenbergCenter {a : Heisenberg} (ha : heisenbergProjection a = 1) :
    a = heisenbergCenter (Multiplicative.ofAdd a.z) := by
  change (a.x, a.y) = ((0, 0) : ZMod 3 × ZMod 3) at ha
  exact Heisenberg.ext (congrArg Prod.fst ha) (congrArg Prod.snd ha) rfl

private theorem heisenberg_noncommute (a b : Heisenberg)
    (ha : heisenbergProjection a = Multiplicative.ofAdd (1, 0))
    (hb : heisenbergProjection b = Multiplicative.ofAdd (0, 1)) :
    a * b ≠ b * a := by
  change (a.x, a.y) = ((1, 0) : ZMod 3 × ZMod 3) at ha
  change (b.x, b.y) = ((0, 1) : ZMod 3 × ZMod 3) at hb
  intro h
  have he := (Heisenberg.commute_iff a b).1 h
  rw [show a.x = 1 from congrArg Prod.fst ha, show a.y = 0 from congrArg Prod.snd ha,
    show b.x = 0 from congrArg Prod.fst hb, show b.y = 1 from congrArg Prod.snd hb,
    one_mul, zero_mul] at he
  exact one_ne_zero he

private def exponentSum (m : ℕ) : FreeGroup (Fin m) →* Multiplicative (Fin m → ℤ) :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (fun i => if j = i then 1 else 0)

private def integralBoundary {m n : ℕ} (r : Fin n → FreeGroup (Fin m)) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j => Multiplicative.toAdd (exponentSum m (r j)) i

private theorem integralBoundary_mod_two {m n : ℕ} (r : Fin n → FreeGroup (Fin m))
    (i : Fin m) (j : Fin n) : ((integralBoundary r i j : ℤ) : ZMod 2) =
      presentationBoundary 2 r i j := by
  let f : Multiplicative (Fin m → ℤ) →* Multiplicative (ZMod 2) :=
    { toFun := fun v => Multiplicative.ofAdd
        (((Multiplicative.toAdd v : Fin m → ℤ) i : ℤ) : ZMod 2)
      map_one' := by
        change ((0 : ℤ) : ZMod 2) = 0
        exact Int.cast_zero
      map_mul' := by
        intro a b
        change (((Multiplicative.toAdd a i + Multiplicative.toAdd b i : ℤ)) : ZMod 2) =
          (Multiplicative.toAdd a i : ZMod 2) + (Multiplicative.toAdd b i : ZMod 2)
        exact Int.cast_add _ _ }
  have h : f.comp (exponentSum m) =
      FreeGroup.lift (fun generator : Fin m =>
        Multiplicative.ofAdd (if generator = i then (1 : ZMod 2) else 0)) := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, exponentSum, FreeGroup.lift_apply_of]
    change (((if a = i then 1 else 0 : ℤ)) : ZMod 2) =
      if a = i then 1 else 0
    split_ifs <;> simp
  exact DFunLike.congr_fun h (r j)

/-- A relation among the integral columns can be halved indefinitely if the columns
are independent modulo two. -/
private theorem integralBoundary_injective {m n : ℕ} (r : Fin n → FreeGroup (Fin m))
    (h : Subsingleton ↥(presentationH2 2 r)) (c : Fin n → ℤ)
    (hc : (integralBoundary r).mulVec c = 0) : c = 0 := by
  have halve (v : Fin n → ℤ) (hv : (integralBoundary r).mulVec v = 0) :
      ∃ w : Fin n → ℤ, v = (fun j => 2 * w j) ∧
        (integralBoundary r).mulVec w = 0 := by
    let v₂ : Fin n → ZMod 2 := fun j => (v j : ZMod 2)
    have hmem : v₂ ∈ presentationH2 2 r := by
      change (presentationBoundary 2 r).mulVec v₂ = 0
      funext i
      have hi := congrFun hv i
      change (∑ j, integralBoundary r i j * v j) = 0 at hi
      change (∑ j, presentationBoundary 2 r i j * (v j : ZMod 2)) = 0
      have hi₂ := congrArg (Int.cast : ℤ → ZMod 2) hi
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero, integralBoundary_mod_two] using hi₂
    have hv₂ : v₂ = 0 := congrArg Subtype.val (h.elim ⟨v₂, hmem⟩ 0)
    have heven (j : Fin n) : ∃ w : ℤ, v j = 2 * w :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v j) 2).mp (congrFun hv₂ j)
    choose w hw using heven
    refine ⟨w, funext hw, funext fun i => ?_⟩
    have hi := congrFun hv i
    change (∑ j, integralBoundary r i j * v j) = 0 at hi
    change (∑ j, integralBoundary r i j * w j) = 0
    simp_rw [hw, mul_left_comm _ (2 : ℤ), ← Finset.mul_sum] at hi
    omega
  have descend (N : ℕ) :
      ∀ (v : Fin n → ℤ), (integralBoundary r).mulVec v = 0 →
        ∀ j, (v j).natAbs ≤ N → v j = 0 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro v hv j hj
      by_contra hn
      obtain ⟨w, hw, hwzero⟩ := halve v hv
      have hjw := congrFun hw j
      have hwne : w j ≠ 0 := by
        intro hz
        exact hn (by simp [hjw, hz])
      have habs : (v j).natAbs = 2 * (w j).natAbs := by
        rw [hjw, Int.natAbs_mul]
        rfl
      have hwpos := Int.natAbs_pos.mpr hwne
      have hlt : (w j).natAbs < N := by omega
      exact hwne (ih _ hlt w hwzero j le_rfl)
  exact funext fun j => descend _ c hc j le_rfl

private theorem no_presentation {m n : ℕ} (r : Fin n → FreeGroup (Fin m))
    (e : PresentedGroup (Set.range r) ≃* Counterexample) :
    ¬ Subsingleton ↥(presentationH2 2 r) := by
  classical
  intro hkernel
  let q : FreeGroup (Fin m) →* Counterexample := e.toMonoidHom.comp (PresentedGroup.mk _)
  have hq_surj : Function.Surjective q :=
    e.surjective.comp (PresentedGroup.mk_surjective _)
  have hq_one (w : FreeGroup (Fin m)) : q w = 1 ↔ w ∈ Subgroup.normalClosure (Set.range r) := by
    change e (PresentedGroup.mk (Set.range r) w) = 1 ↔ _
    rw [← e.map_one, e.injective.eq_iff, PresentedGroup.mk_eq_one_iff]
  let lift : FreeGroup (Fin m) →* Heisenberg :=
    FreeGroup.lift fun j =>
      let a := Multiplicative.toAdd (q (FreeGroup.of j))
      ⟨a.1, a.2, 0⟩
  have hlift : heisenbergProjection.comp lift = q := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, lift, FreeGroup.lift_apply_of]
    exact congrArg Multiplicative.ofAdd (Prod.eta _)
  have hlift_r (j : Fin n) :
      lift (r j) = heisenbergCenter (Multiplicative.ofAdd (lift (r j)).z) := by
    apply eq_heisenbergCenter
    change (heisenbergProjection.comp lift) (r j) = 1
    rw [hlift]
    exact (hq_one _).2 (Subgroup.subset_normalClosure (Set.mem_range_self j))
  -- The images of the relators are central, so their normal closure maps into their
  -- integer span in the product of the exponent-sum group and the Heisenberg group.
  let a : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ) := Matrix.toLin' (integralBoundary r)
  let b : (Fin n → ℤ) →ₗ[ℤ] ZMod 3 :=
    Fintype.linearCombination ℤ fun j => (lift (r j)).z
  let C : Multiplicative (Fin n → ℤ) →* (Multiplicative (Fin m → ℤ) × Heisenberg) :=
    a.toAddMonoidHom.toMultiplicative.prod
      (heisenbergCenter.comp b.toAddMonoidHom.toMultiplicative)
  have hC_comm (v : Multiplicative (Fin n → ℤ))
      (g : Multiplicative (Fin m → ℤ) × Heisenberg) : Commute (C v) g := by
    exact Prod.ext (mul_comm _ _) (heisenbergCenter_commutes _ _)
  let : C.range.Normal := ⟨by
    intro x hx g
    obtain ⟨v, rfl⟩ := hx
    rw [(hC_comm v g).eq.symm, mul_inv_cancel_right]
    exact ⟨v, rfl⟩⟩
  let F := (exponentSum m).prod lift
  have hle : Subgroup.normalClosure (Set.range r) ≤ C.range.comap F := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    refine ⟨Multiplicative.ofAdd (Pi.single j 1), ?_⟩
    apply Prod.ext
    · change (integralBoundary r).mulVec (Pi.single j 1) =
        Multiplicative.toAdd (exponentSum m (r j))
      rw [Matrix.mulVec_single_one]
      rfl
    · change heisenbergCenter (Multiplicative.ofAdd (b (Pi.single j 1))) = lift (r j)
      rw [show b (Pi.single j 1) = (lift (r j)).z by
        simp [b, Fintype.linearCombination_apply_single]]
      exact (hlift_r j).symm
  -- The commutator has zero exponent sums and nontrivial Heisenberg image.
  obtain ⟨x, hx⟩ := hq_surj (Multiplicative.ofAdd (1, 0))
  obtain ⟨y, hy⟩ := hq_surj (Multiplicative.ofAdd (0, 1))
  let w := (x * y) * (y * x)⁻¹
  have hw : q w = 1 := by
    simp only [w, map_mul, map_inv]
    rw [mul_comm (q x) (q y), mul_inv_cancel]
  have hwexp : exponentSum m w = 1 := by
    simp only [w, map_mul, map_inv]
    rw [mul_comm (exponentSum m x) (exponentSum m y), mul_inv_cancel]
  obtain ⟨v, hv⟩ : F w ∈ C.range := hle ((hq_one w).1 hw)
  have hvexp := congrArg Prod.fst hv
  change (integralBoundary r).mulVec (Multiplicative.toAdd v) =
    Multiplicative.toAdd (exponentSum m w) at hvexp
  rw [hwexp] at hvexp
  have hvone : v = 1 := integralBoundary_injective r hkernel _ hvexp
  rw [hvone, map_one] at hv
  have hw_lift : lift w = 1 := (congrArg Prod.snd hv).symm
  have hlift_x : heisenbergProjection (lift x) = Multiplicative.ofAdd (1, 0) :=
    (DFunLike.congr_fun hlift x).trans hx
  have hlift_y : heisenbergProjection (lift y) = Multiplicative.ofAdd (0, 1) :=
    (DFunLike.congr_fun hlift y).trans hy
  apply heisenberg_noncommute _ _ hlift_x hlift_y
  apply eq_of_mul_inv_eq_one
  simpa only [w, map_mul, map_inv] using hw_lift

end ModTwoPresentation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126588.main) := by
  intro h
  obtain ⟨m, n, r, ⟨e⟩, hkernel⟩ :=
    h (ULift ModTwoPresentation.Counterexample)
      2 ⟨Nat.prime_two, ModTwoPresentation.homology_vanishes⟩
  exact ModTwoPresentation.no_presentation r (e.trans MulEquiv.ulift) hkernel
