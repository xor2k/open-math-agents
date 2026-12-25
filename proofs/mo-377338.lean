import OMAStatements.S_mo_377338

open CategoryTheory OMA.S_mo_377338

namespace P377338

section general
variable {A : Type} [AddCommGroup A]

lemma gen (x : ℤˣ) : x ∈ Subgroup.zpowers (-1 : ℤˣ) := by
  rcases Int.units_eq_one_or x with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

lemma act_neg (n : ℕ) (a : A) : signAct n A (-1) a = (-1 : ℤ) ^ n • a := by
  simp [signAct]

lemma act_one (n : ℕ) (a : A) : signAct n A 1 a = a := by
  simp

lemma norm_apply (n : ℕ) (a : A) : (signAct n A).norm a = a + (-1 : ℤ) ^ n • a := by
  have h : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [Representation.norm, h, Finset.sum_pair (by decide), LinearMap.add_apply, act_one, act_neg]

lemma sub_apply (n : ℕ) (a : A) :
    ((Coef n A).applyAsHom (-1) - 𝟙 (Coef n A)).hom.toLinearMap a = (-1 : ℤ) ^ n • a - a := by
  have : ((Coef n A).applyAsHom (-1) - 𝟙 (Coef n A)).hom.toLinearMap a =
    signAct n A (-1) a - a := by rw [Rep.sub_hom]; rfl
  rw [this, act_neg]

lemma sub_apply' (n : ℕ) (a : A) :
    ((Coef n A).applyAsHom (-1) - 𝟙 (Coef n A)).hom.toLinearMap a = (-1 : ℤ) ^ n • a - a :=
  sub_apply n a

lemma surj_odd {k : Type} [CommRing k] (V : Rep.{0} k ℤˣ) (i : ℕ) (hi : Odd i) :
    Function.Surjective (Rep.FiniteCyclicGroup.groupHomologyπOdd V (-1) gen i hi).hom :=
  (Rep.FiniteCyclicGroup.groupHomologyIsoOdd V (-1) gen i hi).toLinearEquiv.symm.surjective.comp
    (((ModuleCat.epi_iff_surjective (ShortComplex.homologyπ
      (Rep.FiniteCyclicGroup.normHomCompSub V (-1)))).1 inferInstance).comp
    (ShortComplex.moduleCatCyclesIso
      (Rep.FiniteCyclicGroup.normHomCompSub V (-1))).toLinearEquiv.symm.surjective)

lemma surj_even {k : Type} [CommRing k] (V : Rep.{0} k ℤˣ) (i : ℕ) [NeZero i] (hi : Even i) :
    Function.Surjective (Rep.FiniteCyclicGroup.groupHomologyπEven V (-1) gen i hi).hom :=
  (Rep.FiniteCyclicGroup.groupHomologyIsoEven V (-1) gen i hi).toLinearEquiv.symm.surjective.comp
    (((ModuleCat.epi_iff_surjective (ShortComplex.homologyπ
      (Rep.FiniteCyclicGroup.subCompNormHom V (-1)))).1 inferInstance).comp
    (ShortComplex.moduleCatCyclesIso
      (Rep.FiniteCyclicGroup.subCompNormHom V (-1))).toLinearEquiv.symm.surjective)

lemma pi_odd {k : Type} [CommRing k] (V : Rep.{0} k ℤˣ) (i : ℕ) (hi : Odd i) :
    ∃ π : LinearMap.ker (V.applyAsHom (-1) - 𝟙 V).hom.toLinearMap →+ groupHomology V i,
      Function.Surjective π ∧ ∀ x, π x = 0 ↔ x.1 ∈ LinearMap.range V.ρ.norm :=
  ⟨(Rep.FiniteCyclicGroup.groupHomologyπOdd V (-1) gen i hi).hom.toAddMonoidHom,
    surj_odd V i hi,
    fun x => Rep.FiniteCyclicGroup.groupHomologyπOdd_eq_zero_iff V (-1) gen i hi x⟩

lemma pi_even {k : Type} [CommRing k] (V : Rep.{0} k ℤˣ) (i : ℕ) (hi1 : i ≠ 0) (hi : Even i) :
    ∃ π : LinearMap.ker V.ρ.norm →+ groupHomology V i,
      Function.Surjective π ∧ ∀ x, π x = 0 ↔
        x.1 ∈ LinearMap.range (V.applyAsHom (-1) - 𝟙 V).hom.toLinearMap :=
  have : NeZero i := ⟨hi1⟩
  ⟨(Rep.FiniteCyclicGroup.groupHomologyπEven V (-1) gen i hi).hom.toAddMonoidHom,
    surj_even V i hi,
    fun x => Rep.FiniteCyclicGroup.groupHomologyπEven_eq_zero_iff V (-1) gen i hi x⟩

/-- The type of operations when n + i is odd. -/
lemma odd_type (n i : ℕ) (h : Odd (n + i)) :
    ∃ f : A →+ Ops n i A, Function.Surjective f ∧ ∀ a, f a = 0 ↔ ∃ b, a = b + b := by
  rcases Nat.even_or_odd n with hn | hn
  · -- i odd
    have hi : Odd i := by
      rcases Nat.even_or_odd i with hi | hi
      · exact absurd (hn.add hi) (Nat.not_even_iff_odd.2 h)
      · exact hi
    have hk : ∀ a : A, a ∈ LinearMap.ker
        ((Coef n A).applyAsHom (-1) - 𝟙 (Coef n A)).hom.toLinearMap := by
      intro a; rw [LinearMap.mem_ker, sub_apply, hn.neg_one_pow]; simp
    obtain ⟨π, hπ, hπ0⟩ := pi_odd (Coef n A) i hi
    refine ⟨{ toFun := fun a => π ⟨a, hk a⟩, map_zero' := ?_, map_add' := fun a b => ?_ }, ?_, ?_⟩
    · exact map_zero π
    · exact map_add π ⟨a, hk a⟩ ⟨b, hk b⟩
    · intro y
      obtain ⟨x, hx⟩ := hπ y
      exact ⟨x.1, hx⟩
    · intro a
      refine (hπ0 ⟨a, hk a⟩).trans ?_
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨b, ?_⟩
        have : (signAct n A).norm b = a := hb
        rw [norm_apply, hn.neg_one_pow, one_smul] at this
        exact this.symm
      · rintro ⟨b, rfl⟩
        refine ⟨b, ?_⟩
        change (signAct n A).norm b = b + b
        rw [norm_apply, hn.neg_one_pow, one_smul]
  · have hi : Even i := by
      rcases Nat.even_or_odd i with hi | hi
      · exact hi
      · exact absurd (hn.add_odd hi) (Nat.not_even_iff_odd.2 h)
    have hr : ∀ a : A, a ∈ LinearMap.range
        ((Coef n A).applyAsHom (-1) - 𝟙 (Coef n A)).hom.toLinearMap ↔ ∃ b, a = b + b := by
      intro a
      constructor
      · rintro ⟨b, hb⟩
        rw [sub_apply, hn.neg_one_pow] at hb
        exact ⟨-b, by rw [← hb]; simp [sub_eq_add_neg]⟩
      · rintro ⟨b, rfl⟩
        refine ⟨-b, ?_⟩
        rw [sub_apply, hn.neg_one_pow]; simp
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · let e := Rep.FiniteCyclicGroup.groupHomologyIso₀ (Coef n A) (-1) gen
      refine ⟨(e.toLinearEquiv.symm.toLinearMap.comp (Submodule.mkQ _)).toAddMonoidHom, ?_, ?_⟩
      · exact e.toLinearEquiv.symm.surjective.comp (Submodule.mkQ_surjective _)
      · intro a
        rw [← hr a]
        refine (map_eq_zero_iff e.toLinearEquiv.symm e.toLinearEquiv.symm.injective).trans ?_
        exact Submodule.Quotient.mk_eq_zero _
    · have hk : ∀ a : A, a ∈ LinearMap.ker (Coef n A).ρ.norm := by
        intro a
        change (signAct n A).norm a = 0
        rw [norm_apply, hn.neg_one_pow]; simp
      obtain ⟨π, hπ, hπ0⟩ := pi_even (Coef n A) i hpos.ne' hi
      refine ⟨{ toFun := fun a => π ⟨a, hk a⟩, map_zero' := ?_, map_add' := fun a b => ?_ }, ?_, ?_⟩
      · exact map_zero π
      · exact map_add π ⟨a, hk a⟩ ⟨b, hk b⟩
      · intro y
        obtain ⟨x, hx⟩ := hπ y
        exact ⟨x.1, hx⟩
      · intro a
        exact (hπ0 ⟨a, hk a⟩).trans (hr a)

/-- The type of operations when n + i is even and i is positive. -/
lemma even_type (n i : ℕ) (hi1 : 1 ≤ i) (h : Even (n + i)) :
    ∃ f : {a : A // a + a = 0} → Ops n i A, Function.Bijective f ∧
      ∀ a b c : {a : A // a + a = 0}, (c : A) = a + b → f c = f a + f b := by
  rcases Nat.even_or_odd n with hn | hn
  · have hi : Even i := (Nat.even_add.1 h).1 hn
    have hk : ∀ a : A, a ∈ LinearMap.ker (Coef n A).ρ.norm ↔ a + a = 0 := by
      intro a
      change (signAct n A).norm a = 0 ↔ _
      rw [norm_apply, hn.neg_one_pow, one_smul]
    obtain ⟨π, hπ, hπ0⟩ := pi_even (Coef n A) i (by omega) hi
    refine ⟨fun a => π ⟨a.1, (hk _).2 a.2⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      have h1 := (hπ0 (⟨a.1, (hk _).2 a.2⟩ - ⟨b.1, (hk _).2 b.2⟩)).1
        (by rw [map_sub]; exact sub_eq_zero.2 hab)
      obtain ⟨x, hx⟩ := h1
      rw [sub_apply, hn.neg_one_pow, one_smul, sub_self] at hx
      have hx : 0 = a.1 - b.1 := hx
      exact Subtype.ext (sub_eq_zero.1 hx.symm)
    · intro y
      obtain ⟨x, hx⟩ := hπ y
      exact ⟨⟨x.1, (hk _).1 x.2⟩, hx⟩
    · intro a b c hc
      refine Eq.trans (congrArg π (Subtype.ext hc)) (map_add π ⟨a.1, (hk _).2 a.2⟩
        ⟨b.1, (hk _).2 b.2⟩)
  · have hi : Odd i := by
      rcases Nat.even_or_odd i with hi | hi
      · exact absurd h (Nat.not_even_iff_odd.2 (hn.add_even hi))
      · exact hi
    have hk : ∀ a : A, a ∈ LinearMap.ker
        ((Coef n A).applyAsHom (-1) - 𝟙 (Coef n A)).hom.toLinearMap ↔ a + a = 0 := by
      intro a
      rw [LinearMap.mem_ker, sub_apply, hn.neg_one_pow, ← neg_eq_zero (a := a + a)]
      simp [sub_eq_add_neg]
    obtain ⟨π, hπ, hπ0⟩ := pi_odd (Coef n A) i hi
    refine ⟨fun a => π ⟨a.1, (hk _).2 a.2⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      have h1 := (hπ0 (⟨a.1, (hk _).2 a.2⟩ - ⟨b.1, (hk _).2 b.2⟩)).1
        (by rw [map_sub]; exact sub_eq_zero.2 hab)
      obtain ⟨x, hx⟩ := h1
      have hx : (signAct n A).norm x = a.1 - b.1 := hx
      rw [norm_apply, hn.neg_one_pow, neg_one_smul, add_neg_cancel] at hx
      exact Subtype.ext (sub_eq_zero.1 hx.symm)
    · intro y
      obtain ⟨x, hx⟩ := hπ y
      exact ⟨⟨x.1, (hk _).1 x.2⟩, hx⟩
    · intro a b c hc
      refine Eq.trans (congrArg π (Subtype.ext hc)) (map_add π ⟨a.1, (hk _).2 a.2⟩
        ⟨b.1, (hk _).2 b.2⟩)

end general

section functor
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma opsMap_comp (n i : ℕ) (f : A →+ B) (g : B →+ C) :
    opsMap n i (g.comp f) = (opsMap n i g).comp (opsMap n i f) := by
  have h : coefMap n (g.comp f) = coefMap n f ≫ coefMap n g := rfl
  unfold opsMap
  rw [h, groupHomology.map_id_comp]
  rfl

lemma opsMap_id (n i : ℕ) : opsMap n i (AddMonoidHom.id A) = LinearMap.id := by
  have h : coefMap n (AddMonoidHom.id A) = 𝟙 _ := rfl
  unfold opsMap
  rw [h, groupHomology.map_id]
  rfl

lemma opsMap_bij (n i : ℕ) (e : A ≃+ B) : Function.Bijective (opsMap n i e.toAddMonoidHom) := by
  have h1 := opsMap_comp n i e.toAddMonoidHom e.symm.toAddMonoidHom
  have h2 := opsMap_comp n i e.symm.toAddMonoidHom e.toAddMonoidHom
  rw [show e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id A by ext; simp,
    opsMap_id] at h1
  rw [show e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id B by ext; simp,
    opsMap_id] at h2
  exact ⟨Function.LeftInverse.injective (g := opsMap n i e.symm.toAddMonoidHom)
      fun x => (LinearMap.congr_fun h1 x).symm,
    Function.RightInverse.surjective (g := opsMap n i e.symm.toAddMonoidHom)
      fun x => (LinearMap.congr_fun h2 x).symm⟩

lemma shortExact_of {k : Type} [CommRing k] (X : ShortComplex (Rep.{0} k ℤˣ))
    (hf : Function.Injective X.f.hom) (hg : Function.Surjective X.g.hom)
    (h : ∀ b, X.g.hom b = 0 → ∃ a, X.f.hom a = b) : X.ShortExact := by
  refine { exact := ?_, mono_f := (Rep.mono_iff_injective _).2 hf,
           epi_g := (Rep.epi_iff_surjective _).2 hg }
  refine (ShortComplex.exact_map_iff_of_faithful X
    (forget₂ (Rep.{0} k ℤˣ) (ModuleCat.{0} k))).1 ?_
  rw [ShortComplex.moduleCat_exact_iff]
  exact h

lemma les (n : ℕ) (f : A →+ B) (g : B →+ C) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : ∀ b, g b = 0 ↔ ∃ a, f a = b) (i : ℕ) :
    (∀ x, opsMap n i g x = 0 ↔ ∃ y, opsMap n i f y = x) ∧
    ∃ δ : Ops n (i + 1) C →ₗ[ℤ] Ops n i A, (∀ y, opsMap n i f y = 0 ↔ ∃ z, δ z = y) ∧
      ∀ z, δ z = 0 ↔ ∃ w, opsMap n (i + 1) g w = z := by
  have hz : coefMap n f ≫ coefMap n g = 0 := by
    ext x; exact (hfg _).2 ⟨x, rfl⟩
  let X : ShortComplex (Rep ℤ ℤˣ) := ShortComplex.mk (coefMap n f) (coefMap n g) hz
  have hX : X.ShortExact := shortExact_of X hf hg fun b hb => (hfg b).1 hb
  have e1 := (ShortComplex.moduleCat_exact_iff _).1 (groupHomology.mapShortComplex₁_exact hX
    (rfl : i + 1 = i + 1))
  have e2 := (ShortComplex.moduleCat_exact_iff _).1 (groupHomology.mapShortComplex₂_exact hX i)
  have e3 := (ShortComplex.moduleCat_exact_iff _).1 (groupHomology.mapShortComplex₃_exact hX
    (rfl : i + 1 = i + 1))
  refine ⟨fun x => ⟨e2 x, ?_⟩, (groupHomology.δ hX (i + 1) i rfl).hom,
    fun y => ⟨e1 y, ?_⟩, fun z => ⟨e3 z, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (groupHomology.mapShortComplex₂ X i).zero) y
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (groupHomology.mapShortComplex₁ hX (rfl : i + 1 = i + 1)).zero) y
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (groupHomology.mapShortComplex₃ hX (rfl : i + 1 = i + 1)).zero) y

lemma ops_zero (n : ℕ) (A : Type) [AddCommGroup A] : ∃ p : A →+ Ops n 0 A,
    p = (groupHomology.H0π (Coef n A)).hom.toAddMonoidHom ∧ Function.Surjective p := by
  exact ⟨_, rfl, (ModuleCat.epi_iff_surjective (groupHomology.H0π (Coef n A))).1 inferInstance⟩

lemma H0_natural {k : Type} [CommRing k] {V W : Rep.{0} k ℤˣ} (φ : V ⟶ W) (a : V) :
    (groupHomology.map (MonoidHom.id ℤˣ) φ 0).hom ((groupHomology.H0π V).hom a) =
      (groupHomology.H0π W).hom (φ.hom a) :=
  groupHomology.H0π_comp_map_apply (MonoidHom.id ℤˣ) φ a

lemma H0_nat (n : ℕ) (f : A →+ B) (a : A) :
    opsMap n 0 f ((groupHomology.H0π (Coef n A)).hom a) =
      (groupHomology.H0π (Coef n B)).hom (f a) :=
  H0_natural (coefMap n f) a

lemma H0_act (n : ℕ) (a : A) :
    (groupHomology.H0π (Coef n A)).hom ((-1 : ℤ) ^ n • a) =
      (groupHomology.H0π (Coef n A)).hom a := by
  rw [← act_neg, ← groupHomology.coinvariantsMk_comp_H0Iso_inv]
  exact congrArg (groupHomology.H0Iso (Coef n A)).inv.hom
    (Representation.Coinvariants.mk_self_apply (signAct n A) (-1) a)

lemma H0_even (n : ℕ) (hn : Even n) :
    Function.Bijective (groupHomology.H0π (Coef n A)).hom := by
  have : (Coef n A).IsTrivial := ⟨fun u => by
    ext x
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact act_one n x
    · refine (act_neg n x).trans ?_
      rw [hn.neg_one_pow, one_smul]; rfl⟩
  exact (groupHomology.H0IsoOfIsTrivial (Coef n A)).symm.toLinearEquiv.bijective

end functor

section two

lemma inc_apply (k : ℕ) (b : ℤ) : inc k (b : ZMod 2) = 2 ^ k * (b : ZMod (2 ^ (k + 1))) := by
  unfold inc
  rw [ZMod.lift_coe]
  rfl

lemma two_dvd (N a : ℕ) : ((a : ZMod N) = 0) ↔ N ∣ a := ZMod.natCast_eq_zero_iff a N

lemma inc_inj (k : ℕ) : Function.Injective (inc k) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective b
  have h := inc_apply k b
  push_cast at h
  rw [h] at hb
  have h2 : ((2 ^ k * b : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by push_cast; exact hb
  rw [two_dvd, pow_succ] at h2
  exact (two_dvd 2 b).2 (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)

lemma red_zero_iff (k : ℕ) (a : ZMod (2 ^ (k + 1))) : red k a = 0 ↔ ∃ b, a = b + b := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a
    have h1 : red k (a : ZMod (2 ^ (k + 1))) = (a : ZMod 2) :=
      map_natCast (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)) a
    rw [h1, two_dvd] at h
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, by push_cast; ring⟩
  · rintro ⟨b, rfl⟩
    rw [map_add]; exact CharTwo.add_self_eq_zero _

lemma red_surj (k : ℕ) : Function.Surjective (red k) :=
  ZMod.castHom_surjective (dvd_pow_self 2 (Nat.succ_ne_zero k))

lemma two_torsion (k : ℕ) (a : ZMod (2 ^ (k + 1))) : a + a = 0 ↔ ∃ y, inc k y = a := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a
    have h2 : ((2 * a : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by push_cast; rw [two_mul]; exact h
    rw [two_dvd, pow_succ'] at h2
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    refine ⟨((c : ℤ) : ZMod 2), ?_⟩
    rw [inc_apply]; push_cast; rfl
  · rintro ⟨y, rfl⟩
    rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

/-- The projection Z/2^(m+2) -> Z/2^(m+1). -/
def pr (m : ℕ) : ZMod (2 ^ (m + 2)) →+ ZMod (2 ^ (m + 1)) :=
  (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (m + 1))) (ZMod (2 ^ (m + 1)))).toAddMonoidHom

lemma pr_surj (m : ℕ) : Function.Surjective (pr m) :=
  ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ (m + 1)))

lemma pr_exact (m : ℕ) (b : ZMod (2 ^ (m + 2))) : pr m b = 0 ↔ ∃ a, inc (m + 1) a = b := by
  have h1 : ∀ a : ℕ, pr m (a : ZMod (2 ^ (m + 2))) = (a : ZMod (2 ^ (m + 1))) := fun a =>
    map_natCast (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (m + 1))) (ZMod (2 ^ (m + 1)))) a
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective b
    rw [h1, two_dvd] at h
    obtain ⟨c, rfl⟩ := h
    refine ⟨((c : ℤ) : ZMod 2), ?_⟩
    rw [inc_apply]; push_cast; rfl
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a
    have h := inc_apply (m + 1) a
    have h2 : inc (m + 1) (a : ZMod 2) = ((2 ^ (m + 1) * a : ℕ) : ZMod (2 ^ (m + 2))) := by
      push_cast at h ⊢; exact h
    rw [h2, h1, two_dvd]
    exact dvd_mul_right _ _

lemma red_pr (m : ℕ) : red (m + 1) = (red m).comp (pr m) := by
  have h : ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero (m + 1))) (ZMod 2) =
      (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero m)) (ZMod 2)).comp
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (m + 1))) (ZMod (2 ^ (m + 1)))) :=
    Subsingleton.elim _ _
  ext x
  exact RingHom.congr_fun h x

lemma ops_equiv (n k i : ℕ) (h : 1 ≤ i ∨ Odd n) (hi : i = 0 → Odd n) :
    Nonempty (Ops n i (ZMod (2 ^ (k + 1))) ≃+ ZMod 2) := by
  rcases Nat.even_or_odd (n + i) with he | ho
  · have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; exact absurd he (Nat.not_even_iff_odd.2 (hi rfl))
      · exact h0
    obtain ⟨f, hf, hadd⟩ := even_type (A := ZMod (2 ^ (k + 1))) n i hi1 he
    have hm : ∀ y, inc k y + inc k y = 0 := fun y => (two_torsion k _).2 ⟨y, rfl⟩
    have h0 : ∀ a b, f ⟨inc k (a + b), hm _⟩ = f ⟨inc k a, hm _⟩ + f ⟨inc k b, hm _⟩ :=
      fun a b => hadd _ _ _ (map_add (inc k) a b)
    let g : ZMod 2 →+ Ops n i (ZMod (2 ^ (k + 1))) :=
      AddMonoidHom.mk' (fun y => f ⟨inc k y, hm y⟩) h0
    have hg : Function.Bijective g := by
      constructor
      · intro a b hab
        exact inc_inj k (congrArg Subtype.val (hf.1 hab))
      · intro y
        obtain ⟨⟨x, hx⟩, rfl⟩ := hf.2 y
        obtain ⟨a, rfl⟩ := (two_torsion k x).1 hx
        exact ⟨a, rfl⟩
    exact ⟨(AddEquiv.ofBijective g hg).symm⟩
  · obtain ⟨f, hf, h0⟩ := odd_type (A := ZMod (2 ^ (k + 1))) n i ho
    have hker : f.ker = (red k).ker := by
      ext a
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, h0, red_zero_iff]
    exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (red k) (red_surj k)))⟩

lemma ops_equiv' (n i : ℕ) (hi : i = 0 → Odd n) : Nonempty (Ops n i (ZMod 2) ≃+ ZMod 2) :=
  ops_equiv n 0 i (by rcases Nat.eq_zero_or_pos i with h | h; exacts [Or.inr (hi h), Or.inl h]) hi

/-- An injective map between groups of order two is bijective, and so is a surjective one. -/
lemma bij_of_inj {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (eX : X ≃+ ZMod 2)
    (eY : Y ≃+ ZMod 2) (f : X → Y) (hf : Function.Injective f) : Function.Bijective f := by
  have : Finite X := Finite.of_equiv _ eX.symm.toEquiv
  have : Finite Y := Finite.of_equiv _ eY.symm.toEquiv
  refine hf.bijective_of_nat_card_le ?_
  rw [Nat.card_congr eX.toEquiv, Nat.card_congr eY.toEquiv]

lemma bij_of_surj {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (eX : X ≃+ ZMod 2)
    (eY : Y ≃+ ZMod 2) (f : X → Y) (hf : Function.Surjective f) : Function.Bijective f := by
  have : Finite X := Finite.of_equiv _ eX.symm.toEquiv
  have : Finite Y := Finite.of_equiv _ eY.symm.toEquiv
  refine hf.bijective_of_nat_card_le ?_
  rw [Nat.card_congr eX.toEquiv, Nat.card_congr eY.toEquiv]

lemma step_inj (n m i : ℕ) (h : Function.Injective (opsMap n i (inc (m + 1)))) :
    Function.Bijective (opsMap n (i + 1) (pr m)) ∧ opsMap n (i + 1) (inc (m + 1)) = 0 := by
  obtain ⟨-, δ, h1, h2⟩ := les n (inc (m + 1)) (pr m) (inc_inj _) (pr_surj m) (pr_exact m) i
  obtain ⟨h3, -⟩ := les n (inc (m + 1)) (pr m) (inc_inj _) (pr_surj m) (pr_exact m) (i + 1)
  have hδ : ∀ z, δ z = 0 := fun z => h (by rw [(h1 _).2 ⟨z, rfl⟩, map_zero])
  obtain ⟨e1⟩ := ops_equiv n (m + 1) (i + 1) (Or.inl (by omega)) (by omega)
  obtain ⟨e2⟩ := ops_equiv n m (i + 1) (Or.inl (by omega)) (by omega)
  have hb := bij_of_surj e1 e2 (opsMap n (i + 1) (pr m)) fun z => (h2 z).1 (hδ z)
  refine ⟨hb, LinearMap.ext fun y => hb.1 ?_⟩
  rw [(h3 _).2 ⟨y, rfl⟩, LinearMap.zero_apply, map_zero]

lemma step_zero (n m i : ℕ) (hi : i = 0 → Odd n) (h : opsMap n i (inc (m + 1)) = 0) :
    opsMap n (i + 1) (pr m) = 0 ∧ Function.Bijective (opsMap n (i + 1) (inc (m + 1))) := by
  obtain ⟨-, δ, h1, h2⟩ := les n (inc (m + 1)) (pr m) (inc_inj _) (pr_surj m) (pr_exact m) i
  obtain ⟨h3, -⟩ := les n (inc (m + 1)) (pr m) (inc_inj _) (pr_surj m) (pr_exact m) (i + 1)
  have hδ : Function.Surjective δ := fun y => (h1 y).1 (by rw [h]; rfl)
  obtain ⟨e1⟩ := ops_equiv' n i hi
  obtain ⟨e2⟩ := ops_equiv n m (i + 1) (Or.inl (by omega)) (by omega)
  obtain ⟨e3⟩ := ops_equiv n (m + 1) (i + 1) (Or.inl (by omega)) (by omega)
  obtain ⟨e4⟩ := ops_equiv' n (i + 1) (by omega)
  have hb := bij_of_surj e2 e1 δ hδ
  have hp : ∀ w, opsMap n (i + 1) (pr m) w = 0 := fun w => hb.1 (by
    rw [(h2 _).2 ⟨w, rfl⟩, map_zero])
  exact ⟨LinearMap.ext hp, bij_of_surj e4 e3 _ fun x => (h3 x).1 (hp x)⟩

lemma inc_all (n m i : ℕ) :
    (Even (n + i) → Function.Injective (opsMap n i (inc (m + 1)))) ∧
      (Odd (n + i) → opsMap n i (inc (m + 1)) = 0) := by
  induction i with
  | zero =>
    constructor
    · intro hn x y hxy
      have hn : Even n := hn
      obtain ⟨a, rfl⟩ := (H0_even (A := ZMod 2) n hn).2 x
      obtain ⟨b, rfl⟩ := (H0_even (A := ZMod 2) n hn).2 y
      rw [H0_nat, H0_nat] at hxy
      exact congrArg _ (inc_inj _ ((H0_even (A := ZMod (2 ^ (m + 1 + 1))) n hn).1 hxy))
    · intro hn
      have hn : Odd n := hn
      refine LinearMap.ext fun x => ?_
      obtain ⟨p, rfl, hp⟩ := ops_zero n (ZMod 2)
      obtain ⟨a, rfl⟩ := hp x
      refine (H0_nat n (inc (m + 1)) a).trans ?_
      obtain ⟨b, hb⟩ : ∃ b, inc (m + 1) a = b + b := by
        obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
        exact ⟨2 ^ m * (a : ZMod (2 ^ (m + 1 + 1))), by rw [inc_apply]; ring⟩
      have h := H0_act n b
      rw [hn.neg_one_pow, neg_one_smul, map_neg] at h
      rw [hb, map_add]
      nth_rw 1 [← h]
      rw [neg_add_cancel]; rfl
  | succ i ih =>
    constructor
    · intro h
      have ho : Odd (n + i) := by
        rw [← Nat.not_even_iff_odd]; intro h'
        exact (Nat.not_even_iff_odd.2 h'.add_one) h
      exact (step_zero n m i (fun h0 => by subst h0; exact ho) (ih.2 ho)).2.1
    · intro h
      have ho : Even (n + i) := by
        rw [← Nat.not_odd_iff_even]; intro h'
        exact (Nat.not_odd_iff_even.2 h'.add_one) h
      exact (step_inj n m i (ih.1 ho)).2

lemma pr_all (n m i : ℕ) (hi : 1 ≤ i) :
    (Odd (n + i) → Function.Bijective (opsMap n i (pr m))) ∧
      (Even (n + i) → opsMap n i (pr m) = 0) := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  constructor
  · intro h
    have ho : Even (n + i) := by
      rw [← Nat.not_odd_iff_even]; intro h'
      exact (Nat.not_odd_iff_even.2 h'.add_one) h
    exact (step_inj n m i ((inc_all n m i).1 ho)).1
  · intro h
    have ho : Odd (n + i) := by
      rw [← Nat.not_even_iff_odd]; intro h'
      exact (Nat.not_even_iff_odd.2 h'.add_one) h
    exact (step_zero n m i (fun h0 => by subst h0; exact ho) ((inc_all n m i).2 ho)).1

lemma red_bij (n k i : ℕ) (hi : 1 ≤ i) (h : Odd (n + i)) :
    Function.Bijective (opsMap n i (red k)) := by
  induction k with
  | zero =>
    have hb : Function.Bijective (red 0) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, red_surj 0⟩
      obtain ⟨b, rfl⟩ := (red_zero_iff 0 a).1 ha
      exact CharTwo.add_self_eq_zero (R := ZMod 2) b
    exact opsMap_bij n i (AddEquiv.ofBijective (red 0) hb)
  | succ m ih =>
    rw [red_pr, opsMap_comp]
    exact ih.comp ((pr_all n m i hi).1 h)

end two

end P377338

open P377338 in
theorem OMA.solution : type_of% @OMA.S_mo_377338.main := by
  refine ⟨fun n k hn => ?_, fun n k hn => ops_equiv n k 0 (Or.inr hn) fun _ => hn,
    fun n k i hi => ops_equiv n k i (Or.inl hi) (by omega), red_bij, ?_, ?_⟩
  · exact ⟨(AddEquiv.ofBijective (groupHomology.H0π (Coef n (ZMod (2 ^ (k + 1))))).hom
      (H0_even n hn)).symm⟩
  · intro n k i hi h
    obtain ⟨e1⟩ := ops_equiv' n i (by omega)
    obtain ⟨e2⟩ := ops_equiv n k i (Or.inl hi) (by omega)
    cases k with
    | zero =>
      have hb : Function.Bijective (inc 0) := by
        refine ⟨inc_inj 0, fun a => ?_⟩
        exact (two_torsion 0 a).1 (CharTwo.add_self_eq_zero (R := ZMod 2) a)
      exact opsMap_bij n i (AddEquiv.ofBijective (inc 0) hb)
    | succ m => exact bij_of_inj e1 e2 _ ((inc_all n m i).1 h)
  · intro n k i hk hi
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun h => ?_, (inc_all n m i).2⟩
    rw [red_pr, opsMap_comp, (pr_all n m i hi).2 h, LinearMap.comp_zero]
