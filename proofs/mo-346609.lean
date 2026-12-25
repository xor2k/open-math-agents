import OMAStatements.S_mo_346609

open OMA.S_mo_346609 TensorProduct Coalgebra

namespace HTAux

section General
variable {R A : Type} [CommRing R] [CommRing A] [HopfAlgebra R A]

theorem mem_aug (a : A) : a ∈ aug R A ↔ counit (R := R) a = 0 := by
  rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply]

theorem sub_mem_aug (a : A) : a - algebraMap R A (counit a) ∈ aug R A := by
  rw [mem_aug, map_sub, Bialgebra.counit_algebraMap, sub_self]

theorem toCot_congr {x y : A} (hx : x ∈ aug R A) (hy : y ∈ aug R A) (h : x = y) :
    (aug R A).toCotangent ⟨x, hx⟩ = (aug R A).toCotangent ⟨y, hy⟩ := by
  subst h
  rfl

theorem HT_eq (g : GroupLike R A) : HT R A g = diffOne R A g.val := by
  refine toCot_congr _ _ ?_
  rw [g.isGroupLikeElem_val.counit_eq_one, map_one]

theorem diffOne_of_mem {x : A} (hx : x ∈ aug R A) :
    (aug R A).toCotangent ⟨x, hx⟩ = diffOne R A x := by
  refine toCot_congr _ _ ?_
  rw [(mem_aug x).1 hx, map_zero, sub_zero]

theorem diffOne_add (a b : A) : diffOne R A (a + b) = diffOne R A a + diffOne R A b := by
  unfold diffOne
  rw [← map_add]
  refine toCot_congr _ (Ideal.add_mem _ (sub_mem_aug a) (sub_mem_aug b)) ?_
  rw [map_add, map_add]
  ring

theorem diffOne_smul (r : R) (a : A) : diffOne R A (r • a) = r • diffOne R A a := by
  unfold diffOne
  rw [← algebraMap_smul A r ((aug R A).toCotangent _), ← map_smul]
  refine toCot_congr _ (Ideal.mul_mem_left _ (algebraMap R A r) (sub_mem_aug a)) ?_
  rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
  ring

theorem diffOne_mul (a b : A) :
    diffOne R A (a * b) = a • diffOne R A b + b • diffOne R A a := by
  unfold diffOne
  rw [← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
  change (a * b - algebraMap R A (counit (a * b))) -
    (a * (b - algebraMap R A (counit b)) + b * (a - algebraMap R A (counit a))) ∈ aug R A ^ 2
  have h : (a * b - algebraMap R A (counit (a * b))) -
      (a * (b - algebraMap R A (counit b)) + b * (a - algebraMap R A (counit a))) =
      -((a - algebraMap R A (counit a)) * (b - algebraMap R A (counit b))) := by
    rw [Bialgebra.counit_mul, map_mul]
    ring
  rw [h, pow_two]
  exact neg_mem (Ideal.mul_mem_mul (sub_mem_aug a) (sub_mem_aug b))

/-- A function acts on the cotangent space at the unit through its value at the unit. -/
theorem smul_of_counit_one {a : A} (ha : counit (R := R) a = 1) (x : omega R A) : a • x = x := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := (aug R A).toCotangent_surjective x
  rw [← map_smul, Ideal.toCotangent_eq]
  change a * y - y ∈ aug R A ^ 2
  have h : a * y - y = (a - algebraMap R A (counit a)) * y := by
    rw [ha, map_one]
    ring
  rw [h, pow_two]
  exact Ideal.mul_mem_mul (sub_mem_aug a) hy

theorem HT_mul (g h : GroupLike R A) : HT R A (g * h) = HT R A g + HT R A h := by
  rw [HT_eq, HT_eq, HT_eq, GroupLike.val_mul, diffOne_mul,
    smul_of_counit_one g.isGroupLikeElem_val.counit_eq_one,
    smul_of_counit_one h.isGroupLikeElem_val.counit_eq_one, add_comm]

variable (R A) in
/-- The derivation a ↦ da at the unit section. -/
noncomputable def der : Derivation R A (omega R A) :=
  Derivation.mk'
    { toFun := diffOne R A
      map_add' := diffOne_add
      map_smul' := diffOne_smul } diffOne_mul

theorem lift_D (a : A) :
    (der R A).liftKaehlerDifferential (KaehlerDifferential.D R A a) = diffOne R A a :=
  (der R A).liftKaehlerDifferential_comp_D a

theorem lift_surj : Function.Surjective (der R A).liftKaehlerDifferential := by
  intro x
  obtain ⟨⟨y, hy⟩, rfl⟩ := (aug R A).toCotangent_surjective x
  exact ⟨KaehlerDifferential.D R A y, by rw [lift_D, diffOne_of_mem]⟩

theorem HT_dlog (g : GroupLike R A) : HT R A g = (der R A).liftKaehlerDifferential
    ((g⁻¹ : GroupLike R A).val • KaehlerDifferential.D R A g.val) := by
  rw [map_smul, lift_D, smul_of_counit_one (g⁻¹).isGroupLikeElem_val.counit_eq_one, HT_eq]

theorem functorial (B : Type) [CommRing B] [HopfAlgebra R B] (f : A →ₐc[R] B) :
    ∃ φ : omega R A →ₗ[R] omega R B, ∀ a, φ (diffOne R A a) = diffOne R B (f a) := by
  have hc : ∀ a : A, counit (R := R) (f a) = counit (R := R) a :=
    fun a => CoalgHomClass.counit_comp_apply f a
  have h : aug R A ≤ (aug R B).comap (f : A →ₐ[R] B) := by
    intro x hx
    rw [Ideal.mem_comap, mem_aug]
    exact (hc x).trans ((mem_aug x).1 hx)
  refine ⟨Ideal.mapCotangent (aug R A) (aug R B) (f : A →ₐ[R] B) h, fun a => ?_⟩
  unfold diffOne
  rw [Ideal.mapCotangent_toCotangent]
  refine toCot_congr _ _ ?_
  rw [map_sub, AlgHom.commutes, hc]
  rfl

section BaseChange
variable (S : Type) [CommRing S] [Algebra R S]

theorem groupLike_bc (g : GroupLike R A) : IsGroupLikeElem S ((1 : S) ⊗ₜ[R] g.val) := by
  constructor
  · rw [TensorProduct.counit_tmul, g.isGroupLikeElem_val.counit_eq_one, one_smul,
      CommSemiring.counit_apply]
  · rw [TensorProduct.comul_tmul, g.isGroupLikeElem_val.comul_eq_tmul_self,
      CommSemiring.comul_apply]
    rfl

/-- Base change of characters. -/
noncomputable def bc : GroupLike R A →* GroupLike S (S ⊗[R] A) where
  toFun g := ⟨1 ⊗ₜ[R] g.val, groupLike_bc S g⟩
  map_one' := by
    apply GroupLike.val_injective
    rfl
  map_mul' g h := by
    apply GroupLike.val_injective
    change (1 : S) ⊗ₜ[R] (g * h).val = ((1 : S) ⊗ₜ[R] g.val) * ((1 : S) ⊗ₜ[R] h.val)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, GroupLike.val_mul]

theorem counit_bc (a : A) :
    counit (R := S) ((1 : S) ⊗ₜ[R] a) = algebraMap R S (counit (R := R) a) := by
  rw [TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, mul_one]

theorem baseChange : ∃ β : omega R A →ₗ[R] omega S (S ⊗[R] A),
    ∀ a, β (diffOne R A a) = diffOne S (S ⊗[R] A) (1 ⊗ₜ[R] a) := by
  have h : aug R A ≤ (aug S (S ⊗[R] A)).comap
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) := by
    intro x hx
    rw [Ideal.mem_comap, mem_aug]
    change counit (R := S) ((1 : S) ⊗ₜ[R] x) = 0
    rw [counit_bc, (mem_aug x).1 hx, map_zero]
  refine ⟨Ideal.mapCotangent (aug R A) (aug S (S ⊗[R] A))
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) h, fun a => ?_⟩
  unfold diffOne
  rw [Ideal.mapCotangent_toCotangent]
  refine toCot_congr _ _ ?_
  rw [map_sub, AlgHom.commutes, counit_bc]
  rfl

end BaseChange
end General

section Mu
variable (R : Type) [CommRing R] (n : ℕ)

/-- The reduction R / n. -/
abbrev Q : Type := R ⧸ Ideal.span {(n : R)}

/-- The additive map Z/n → R/n. -/
noncomputable def red : ZMod n →+ Q R n :=
  ZMod.lift n ⟨Int.castAddHom (Q R n), by
    have h : (Ideal.Quotient.mk (Ideal.span {(n : R)})) (n : R) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_natCast] at h
    simpa using h⟩

theorem red_one : red R n 1 = 1 := by
  have h := ZMod.lift_coe n (⟨Int.castAddHom (Q R n), by
    have h : (Ideal.Quotient.mk (Ideal.span {(n : R)})) (n : R) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_natCast] at h
    simpa using h⟩ : { f : ℤ →+ Q R n // f n = 0 }) 1
  simpa [red] using h

/-- The tangent vector of mu_n over the dual numbers of R / n. -/
noncomputable def tang : Multiplicative (ZMod n) →* TrivSqZeroExt (Q R n) (Q R n) where
  toFun g := 1 + TrivSqZeroExt.inr (red R n g.toAdd)
  map_one' := by simp
  map_mul' g h := by
    rw [toAdd_mul, map_add]
    ext <;> simp [add_comm]

/-- The corresponding ring homomorphism from the coordinate ring. -/
noncomputable def tangHom :
    MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] TrivSqZeroExt (Q R n) (Q R n) :=
  MonoidAlgebra.lift R _ _ (tang R n)

theorem tangHom_of (g : Multiplicative (ZMod n)) :
    tangHom R n (MonoidAlgebra.of R _ g) = 1 + TrivSqZeroExt.inr (red R n g.toAdd) :=
  MonoidAlgebra.lift_of _ _

theorem counit_of (g : Multiplicative (ZMod n)) :
    counit (R := R) (MonoidAlgebra.of R (Multiplicative (ZMod n)) g) = 1 :=
  (MonoidAlgebra.isGroupLikeElem_of (R := R) (A := R) g).counit_eq_one

theorem fst_tangHom (x : MonoidAlgebra R (Multiplicative (ZMod n))) :
    (tangHom R n x).fst = Ideal.Quotient.mk _ (counit (R := R) x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [tangHom_of, counit_of]
    simp
  | add x y hx hy => rw [map_add, TrivSqZeroExt.fst_add, hx, hy, map_add, map_add]
  | smul r x hx =>
    rw [map_smul, TrivSqZeroExt.fst_smul, hx, map_smul]
    rfl

theorem tangHom_sq {x : MonoidAlgebra R (Multiplicative (ZMod n))}
    (hx : x ∈ aug R (MonoidAlgebra R (Multiplicative (ZMod n))) ^ 2) : tangHom R n x = 0 := by
  have h : aug R (MonoidAlgebra R (Multiplicative (ZMod n))) ^ 2 ≤ RingHom.ker (tangHom R n) := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    have h1 : (tangHom R n a).fst = 0 := by rw [fst_tangHom, (mem_aug a).1 ha, map_zero]
    have h2 : (tangHom R n b).fst = 0 := by rw [fst_tangHom, (mem_aug b).1 hb, map_zero]
    rw [RingHom.mem_ker, map_mul]
    ext
    · rw [TrivSqZeroExt.fst_mul, h1, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_mul, h1, h2]
      simp
  exact h hx

theorem HT_mu_ne {r : R} (h : r • HT R _ (muChar R n) = 0) : (n : R) ∣ r := by
  rw [HT_eq, ← diffOne_smul] at h
  unfold diffOne at h
  rw [Ideal.toCotangent_eq_zero] at h
  have h1 := congrArg TrivSqZeroExt.snd (tangHom_sq R n h)
  have h2 : tangHom R n (muChar R n).val = 1 + TrivSqZeroExt.inr 1 := by
    have h3 := tangHom_of R n (Multiplicative.ofAdd 1)
    rw [toAdd_ofAdd, red_one] at h3
    exact h3
  rw [map_sub, map_smul, AlgHom.commutes, h2] at h1
  have h4 : (Ideal.Quotient.mk (Ideal.span {(n : R)})) r = 0 := by
    have h5 : (algebraMap R (TrivSqZeroExt (Q R n) (Q R n))
        (counit (r • (muChar R n).val))).snd = 0 := rfl
    rw [TrivSqZeroExt.snd_sub, h5, sub_zero, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_one, zero_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h1
    rw [← h1, Algebra.smul_def, mul_one]
    rfl
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h4)

/-- The Hodge-Tate map on the characters of mu_n, as an additive map on Z/n. -/
noncomputable def HTmu : ZMod n →+ omega R (MonoidAlgebra R (Multiplicative (ZMod n))) :=
  AddMonoidHom.mk' (fun k => diffOne R _ (MonoidAlgebra.of R _ (Multiplicative.ofAdd k))) (by
    intro a b
    rw [ofAdd_add, map_mul, diffOne_mul, smul_of_counit_one (counit_of R n _),
      smul_of_counit_one (counit_of R n _), add_comm])

theorem HTmu_one : HTmu R n 1 = HT R _ (muChar R n) := by
  rw [HT_eq]
  rfl

theorem HT_mu_dvd {r : R} (h : (n : R) ∣ r) : r • HT R _ (muChar R n) = 0 := by
  obtain ⟨s, rfl⟩ := h
  have h1 : (n : R) • HT R _ (muChar R n) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← HTmu_one, ← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
  rw [mul_comm, mul_smul, h1, smul_zero]

theorem HT_mu_span (y : MonoidAlgebra R (Multiplicative (ZMod n))) :
    ∃ r : R, diffOne R _ y = r • HT R _ (muChar R n) := by
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective g.toAdd
    refine ⟨(z : R), ?_⟩
    have h1 : diffOne R _ (MonoidAlgebra.of R (Multiplicative (ZMod n)) g) =
        HTmu R n g.toAdd := rfl
    rw [h1, ← hz, Int.cast_smul_eq_zsmul, ← HTmu_one, ← map_zsmul, zsmul_one]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [diffOne_add, ha, hb, add_smul]⟩
  | smul r x hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨r * a, by rw [diffOne_smul, ha, mul_smul]⟩

end Mu
end HTAux

open HTAux in
theorem OMA.solution : type_of% @OMA.S_mo_346609.main := by
  refine ⟨?_, ?_⟩
  · intro R A _ _ _
    refine ⟨HT_mul, ⟨(der R A).liftKaehlerDifferential, lift_surj, lift_D, HT_dlog⟩, ?_, ?_⟩
    · intro B _ _ f
      obtain ⟨φ, hφ⟩ := functorial (R := R) (A := A) B f
      refine ⟨φ, hφ, fun g => ?_⟩
      rw [HT_eq, HT_eq, hφ]
    · intro S _ _
      obtain ⟨β, hβ⟩ := baseChange (R := R) (A := A) S
      refine ⟨bc S, β, fun g => rfl, hβ, fun g => ?_⟩
      rw [HT_eq, HT_eq, hβ]
      rfl
  · intro R _ n
    refine ⟨fun x => ?_, fun r => ⟨HT_mu_ne R n, HT_mu_dvd R n⟩⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
    rw [diffOne_of_mem]
    exact HT_mu_span R n y
