import OMAStatements.S_mo_406114
open OMA.S_mo_406114
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace OMA.Mo406114

abbrev L := Localization.Away (2 : ℤ)
abbrev M := Localization.Away (3 : ℤ)
abbrev A := L × Polynomial M

noncomputable abbrev SZ := Spec (CommRingCat.of ℤ)

noncomputable def st (D : Type) [CommRing D] : Spec (CommRingCat.of D) ⟶ SZ :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom D))

noncomputable def sp {D E : Type} [CommRing D] [CommRing E] (r : D →+* E) :
    Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of D) :=
  Spec.map (CommRingCat.ofHom r)

noncomputable def unsp {D E : Type} [CommRing D] [CommRing E]
    (u : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of D)) : D →+* E :=
  (Spec.preimage u).hom

@[simp] lemma sp_unsp {D E : Type} [CommRing D] [CommRing E]
    (u : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of D)) : sp (unsp u) = u := by
  exact Spec.map_preimage u

@[simp] lemma unsp_sp {D E : Type} [CommRing D] [CommRing E]
    (r : D →+* E) : unsp (sp r) = r := by
  exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom r))

lemma sp_comp {D E F : Type} [CommRing D] [CommRing E] [CommRing F]
    (r : D →+* E) (s : E →+* F) : sp (s.comp r) = sp s ≫ sp r :=
  Spec.map_comp (CommRingCat.ofHom r) (CommRingCat.ofHom s)

lemma sp_st {D E : Type} [CommRing D] [CommRing E] (r : D →+* E) :
    sp r ≫ st D = st E := by
  rw [show st D = sp (Int.castRingHom D) from rfl, ← sp_comp]
  exact congrArg sp (RingHom.ext_int _ _)

lemma affine_st_unique {D : Type} [CommRing D]
    (f : Spec (CommRingCat.of D) ⟶ SZ) : f = st D := by
  rw [← sp_unsp f]
  exact congrArg sp (RingHom.ext_int _ _)

lemma locFin : LocallyOfFiniteType (st A) := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (R := CommRingCat.of ℤ) (S := CommRingCat.of A) (Int.castRingHom A)))
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
  change RingHom.FiniteType (A := ℤ) (B := A) (Int.castRingHom A)
  letI : Algebra.FiniteType ℤ (Polynomial M) :=
    Algebra.FiniteType.trans (S := M) inferInstance inferInstance
  rw [RingHom.ext_int (Int.castRingHom A) (algebraMap ℤ A)]
  exact (RingHom.finiteType_algebraMap (A := ℤ) (B := A)).mpr inferInstance

lemma locCompact : QuasiCompact (st A) :=
  quasiCompact_of_compactSpace _

lemma padUnit {p : ℕ} [Fact p.Prime] (n : ℕ) :
    IsUnit (n : PadicInt p) ↔ p.Coprime n :=
  PadicInt.isUnit_iff.trans PadicInt.norm_natCast_eq_one_iff

noncomputable def locMap (p : Nat.Primes) : A →+* @PadicInt p.val ⟨p.property⟩ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  by_cases h : p.val = 2
  · have hu : IsUnit ((Int.castRingHom (PadicInt p.val)) 3) := by
      change IsUnit (3 : PadicInt p.val)
      apply (padUnit 3).mpr
      rw [h]
      decide
    exact (Polynomial.eval₂RingHom (IsLocalization.Away.lift (3 : ℤ) hu) 0).comp
      (RingHom.snd L (Polynomial M))
  · have hu : IsUnit ((Int.castRingHom (PadicInt p.val)) 2) := by
      change IsUnit (2 : PadicInt p.val)
      apply (padUnit 2).mpr
      exact p.property.coprime_iff_not_dvd.mpr
        (fun hd => h ((Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left p.property.ne_one))
    exact (IsLocalization.Away.lift (2 : ℤ) hu).comp (RingHom.fst L (Polynomial M))

noncomputable def marker : A := (1, 0)

lemma marker_cases {D : Type} [CommRing D] [IsDomain D] (r : A →+* D) :
    r marker = 0 ∨ r marker = 1 := by
  have hm : r marker * r marker = r marker := by
    rw [← map_mul]
    congr 1
    ext <;> simp [marker]
  have hz : r marker * (r marker - 1) = 0 := by
    rw [mul_sub, hm, mul_one, sub_self]
  exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp

noncomputable def leftHom {D : Type} [CommRing D] (r : A →+* D) (h : r marker = 1) : L →+* D where
  toFun x := r (x, 0)
  map_one' := h
  map_zero' := r.map_zero
  map_add' x y := by simpa only [Prod.mk_add_mk, zero_add] using r.map_add (x, 0) (y, 0)
  map_mul' x y := by simpa only [Prod.mk_mul_mk, mul_zero] using r.map_mul (x, 0) (y, 0)

noncomputable def rightHom {D : Type} [CommRing D] (r : A →+* D) (h : r marker = 0) :
    Polynomial M →+* D where
  toFun x := r (0, x)
  map_one' := by
    have hh := r.map_add marker (0, 1)
    rw [show marker + (0, 1) = (1 : A) by ext <;> simp [marker], map_one, h, zero_add] at hh
    exact hh.symm
  map_zero' := r.map_zero
  map_add' x y := by simpa only [Prod.mk_add_mk, zero_add] using r.map_add (0, x) (0, y)
  map_mul' x y := by simpa only [Prod.mk_mul_mk, mul_zero] using r.map_mul (0, x) (0, y)

lemma left_fac {D : Type} [CommRing D] (r : A →+* D) (h : r marker = 1) :
    (leftHom r h).comp (RingHom.fst L (Polynomial M)) = r := by
  ext x : 1
  change r (x.1, 0) = r x
  rw [← show marker * x = (x.1, 0) by ext <;> simp [marker], map_mul, h, one_mul]

lemma right_fac {D : Type} [CommRing D] (r : A →+* D) (h : r marker = 0) :
    (rightHom r h).comp (RingHom.snd L (Polynomial M)) = r := by
  have hh : r (0, 1) = 1 := (rightHom r h).map_one
  ext x : 1
  change r (0, x.2) = r x
  rw [← show (0, 1) * x = (0, x.2) by ext <;> simp, map_mul, hh, one_mul]

lemma left_unique {D : Type} [CommRing D] (r s : A →+* D)
    (hr : r marker = 1) (hs : s marker = 1) : r = s := by
  have hh : leftHom r hr = leftHom s hs :=
    IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ)) (RingHom.ext_int _ _)
  rw [← left_fac r hr, ← left_fac s hs, hh]

lemma locUnit {n : ℤ} {D : Type} [CommRing D] (r : Localization.Away n →+* D) :
    IsUnit (n : D) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away n) n).map r
  simpa using h

lemma atTwo (r : A →+* PadicInt 2) : r marker = 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases marker_cases r with h | h
  · exact h
  · have hu := locUnit (leftHom r h)
    change IsUnit ((2 : ℕ) : PadicInt 2) at hu
    exact False.elim ((by decide : ¬ Nat.Coprime 2 2) ((padUnit 2).mp hu))

lemma atThree (r : A →+* PadicInt 3) : r marker = 1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases marker_cases r with h | h
  · have hu := locUnit ((rightHom r h).comp Polynomial.C)
    change IsUnit ((3 : ℕ) : PadicInt 3) at hu
    exact False.elim ((by decide : ¬ Nat.Coprime 3 3) ((padUnit 3).mp hu))
  · exact h

end OMA.Mo406114

namespace OMA.Mo406114

open Polynomial

lemma lift_unique {K : Type} [Field K] (r : A →+* K) (hr : r marker = 1)
    (u v : A →+* Polynomial K)
    (hu : (evalRingHom 0).comp u = r) (hv : (evalRingHom 0).comp v = r) : u = v := by
  apply left_unique u v
  · rcases marker_cases u with h | h
    · have hh := RingHom.congr_fun hu marker
      simp [RingHom.comp_apply, h, hr] at hh
    · exact h
  · rcases marker_cases v with h | h
    · have hh := RingHom.congr_fun hv marker
      simp [RingHom.comp_apply, h, hr] at hh
    · exact h

lemma lift_distinct {K : Type} [Field K] (r : A →+* K) (hr : r marker = 0) :
    ∃ u v : A →+* Polynomial K, (evalRingHom 0).comp u = r ∧
      (evalRingHom 0).comp v = r ∧ u ≠ v := by
  let s := rightHom r hr
  let c := s X
  let b := C.comp (s.comp C)
  let v := (eval₂RingHom b (C c + X)).comp (RingHom.snd L (Polynomial M))
  refine ⟨C.comp r, v, ?_, ?_, ?_⟩
  · ext a : 1
    change evalRingHom 0 (C (r a)) = r a
    simp
  · have hh : (evalRingHom 0).comp (eval₂RingHom b (C c + X)) = s := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [b]
      · simp [c]
    rw [show v = (eval₂RingHom b (C c + X)).comp (RingHom.snd L (Polynomial M)) from rfl, ← RingHom.comp_assoc, hh]
    exact right_fac r hr
  · intro h
    have hh := RingHom.congr_fun h (0, X)
    have hc : r (0, X) = c := rfl
    change C (r (0, X)) = eval₂RingHom b (C c + X) X at hh
    simp only [hc, coe_eval₂RingHom, eval₂_X] at hh
    exact X_ne_zero (add_left_cancel (show C c + X = C c + 0 by simpa using hh.symm))

def uniqueExtension {K : Type} [Field K] {Z : Scheme}
    (z : Spec (CommRingCat.of K) ⟶ Z) : Prop :=
  ∀ u v : Spec (CommRingCat.of (Polynomial K)) ⟶ Z,
    sp (evalRingHom (0 : K)) ≫ u = z →
    sp (evalRingHom (0 : K)) ≫ v = z → u = v

lemma uniqueExtension_of_marker {K : Type} [Field K]
    (z : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    (hz : unsp z marker = 1) : uniqueExtension z := by
  intro u v hu hv
  rw [← sp_unsp u, ← sp_unsp v]
  apply congrArg sp
  apply lift_unique (unsp z) hz
  · apply_fun (unsp (D := A) (E := K)) at hu
    rwa [← sp_unsp u, ← sp_comp, unsp_sp] at hu
  · apply_fun (unsp (D := A) (E := K)) at hv
    rwa [← sp_unsp v, ← sp_comp, unsp_sp] at hv

lemma not_uniqueExtension_of_marker {K : Type} [Field K]
    (z : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    (hz : unsp z marker = 0) : ¬ uniqueExtension z := by
  intro h
  obtain ⟨u, v, hu, hv, hn⟩ := lift_distinct (K := K) (unsp z) hz
  apply hn
  have hh : sp (D := A) (E := Polynomial K) u = sp (D := A) (E := Polynomial K) v := by
    apply h
    · rw [← sp_comp, hu, sp_unsp]
    · rw [← sp_comp, hv, sp_unsp]
  simpa only [unsp_sp] using congrArg (unsp (D := A) (E := Polynomial K)) hh

lemma commonField :
    ∃ (K : Type) (_ : Field K),
      Nonempty ((PadicInt 2 →+* K) × (PadicInt 3 →+* K)) := by
  let B := (Padic 2) ⊗[ℚ] (Padic 3)
  let l : Padic 2 →ₐ[ℚ] B := Algebra.TensorProduct.includeLeft
  let r : Padic 3 →ₐ[ℚ] B := Algebra.TensorProduct.includeRight
  have hl : Function.Injective l :=
    Algebra.TensorProduct.includeLeft_injective (RingHom.injective (algebraMap ℚ (Padic 3)))
  letI : Nontrivial B := Function.Injective.nontrivial hl
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  letI : I.IsMaximal := hI
  let K := B ⧸ I
  letI : Field K := Ideal.Quotient.field I
  exact ⟨K, inferInstance, ⟨(Ideal.Quotient.mk I).comp (l.toRingHom.comp PadicInt.Coe.ringHom),
    (Ideal.Quotient.mk I).comp (r.toRingHom.comp PadicInt.Coe.ringHom)⟩⟩

end OMA.Mo406114

namespace OMA.Mo406114

variable {X Y T : Scheme} {f : X ⟶ SZ} {g : Y ⟶ SZ} {t : T ⟶ SZ}

noncomputable def ptLift {D : Type} [CommRing D]
    (k : Spec (CommRingCat.of D) ⟶ T) (z : Spec (CommRingCat.of D) ⟶ X) :
    Spec (CommRingCat.of D) ⟶ pullback f t :=
  pullback.lift z k ((affine_st_unique (z ≫ f)).trans (affine_st_unique (k ≫ t)).symm)

@[simp] lemma ptLift_fst {D : Type} [CommRing D]
    (k : Spec (CommRingCat.of D) ⟶ T) (z : Spec (CommRingCat.of D) ⟶ X) :
    ptLift (f := f) (t := t) k z ≫ pullback.fst f t = z := by
  exact pullback.lift_fst _ _ _

@[simp] lemma ptLift_snd {D : Type} [CommRing D]
    (k : Spec (CommRingCat.of D) ⟶ T) (z : Spec (CommRingCat.of D) ⟶ X) :
    ptLift (f := f) (t := t) k z ≫ pullback.snd f t = k := by
  exact pullback.lift_snd _ _ _

noncomputable def transfer (i : pullback f t ⟶ pullback g t) {D : Type} [CommRing D]
    (k : Spec (CommRingCat.of D) ⟶ T) (z : Spec (CommRingCat.of D) ⟶ X) :
    Spec (CommRingCat.of D) ⟶ Y :=
  ptLift (f := f) (t := t) k z ≫ i ≫ pullback.fst g t

lemma transfer_natural (i : pullback f t ⟶ pullback g t) {D E : Type}
    [CommRing D] [CommRing E] (w : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of D))
    (k : Spec (CommRingCat.of D) ⟶ T) (z : Spec (CommRingCat.of D) ⟶ X) :
    w ≫ transfer i k z = transfer i (w ≫ k) (w ≫ z) := by
  have hh : w ≫ ptLift (f := f) (t := t) k z = ptLift (w ≫ k) (w ≫ z) := by
    apply pullback.hom_ext <;> simp
  simp only [transfer, ← Category.assoc, hh]

lemma ptLift_transfer (i : pullback f t ⟶ pullback g t)
    (hi : i ≫ pullback.snd g t = pullback.snd f t) {D : Type} [CommRing D]
    (k : Spec (CommRingCat.of D) ⟶ T) (z : Spec (CommRingCat.of D) ⟶ X) :
    ptLift (f := g) (t := t) k (transfer i k z) = ptLift (f := f) (t := t) k z ≫ i := by
  apply pullback.hom_ext
  · simp [transfer]
  · simp [hi]

lemma inv_over (e : pullback f t ≅ pullback g t)
    (he : e.hom ≫ pullback.snd g t = pullback.snd f t) :
    e.inv ≫ pullback.snd f t = pullback.snd g t := by
  rw [← he, Iso.inv_hom_id_assoc]

lemma transfer_cancel (e : pullback f t ≅ pullback g t)
    (he : e.hom ≫ pullback.snd g t = pullback.snd f t) {D : Type} [CommRing D]
    (k : Spec (CommRingCat.of D) ⟶ T) (z : Spec (CommRingCat.of D) ⟶ X) :
    transfer e.inv k (transfer e.hom k z) = z := by
  change ptLift (f := g) (t := t) k (transfer e.hom k z) ≫ e.inv ≫ pullback.fst f t = z
  rw [ptLift_transfer e.hom he]
  simp

lemma transfer_unique (e : pullback f t ≅ pullback g t)
    (he : e.hom ≫ pullback.snd g t = pullback.snd f t) {K : Type} [Field K]
    (k : Spec (CommRingCat.of K) ⟶ T) (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : uniqueExtension z) : uniqueExtension (transfer e.hom k z) := by
  let d := sp (Polynomial.C : K →+* Polynomial K)
  let j := sp (Polynomial.evalRingHom (0 : K))
  have hd : j ≫ d = 𝟙 _ := by
    rw [← sp_comp]
    have hh : (Polynomial.evalRingHom (0 : K)).comp Polynomial.C = RingHom.id K := by
      ext a : 1
      simp
    rw [hh]
    exact Scheme.Spec.map_id _
  have hdk : j ≫ d ≫ k = k := by simp [← Category.assoc, hd]
  intro u v hu hv
  have hju : j ≫ transfer e.inv (d ≫ k) u = z := by
    rw [transfer_natural, hdk, hu, transfer_cancel e he]
  have hjv : j ≫ transfer e.inv (d ≫ k) v = z := by
    rw [transfer_natural, hdk, hv, transfer_cancel e he]
  have hh := hz _ _ hju hjv
  have h := congrArg (transfer e.hom (d ≫ k)) hh
  change transfer e.symm.inv (d ≫ k) (transfer e.symm.hom (d ≫ k) u) =
    transfer e.symm.inv (d ≫ k) (transfer e.symm.hom (d ≫ k) v) at h
  rw [transfer_cancel e.symm (inv_over e he), transfer_cancel e.symm (inv_over e he)] at h
  exact h

lemma transfer_unique_iff (e : pullback f t ≅ pullback g t)
    (he : e.hom ≫ pullback.snd g t = pullback.snd f t) {K : Type} [Field K]
    (k : Spec (CommRingCat.of K) ⟶ T) (z : Spec (CommRingCat.of K) ⟶ X) :
    uniqueExtension (transfer e.hom k z) ↔ uniqueExtension z := by
  refine ⟨?_, transfer_unique e he k z⟩
  intro h
  have hh := transfer_unique e.symm (inv_over e he) k (transfer e.hom k z) h
  change uniqueExtension (transfer e.inv k (transfer e.hom k z)) at hh
  rwa [transfer_cancel e he] at hh

end OMA.Mo406114

namespace OMA.Mo406114

lemma unsp_comp {D E F : Type} [CommRing D] [CommRing E] [CommRing F]
    (s : E →+* F) (z : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of D)) :
    unsp (sp s ≫ z) = s.comp (unsp z) := by
  have hh : sp s ≫ z = sp (s.comp (unsp z)) := by rw [sp_comp, sp_unsp]
  rw [hh, unsp_sp]

end OMA.Mo406114

open OMA.Mo406114

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406114.main) := by
  intro H
  let P (p : Nat.Primes) := @PadicInt p.val ⟨p.property⟩
  letI : ∀ p : Nat.Primes, CommRing (P p) := fun p => by
    letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
    exact inferInstanceAs (CommRing (PadicInt p.val))
  let R := ∀ p : Nat.Primes, P p
  let t := st R
  let f := st A
  have hx : ∃ x : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A), x ≫ f = t :=
    ⟨sp (RingHom.pi locMap), sp_st _⟩
  obtain ⟨Y, g, _, _, ⟨e, he⟩, ⟨y, _⟩⟩ := H _ f locFin locCompact hx
  have he' : e.inv ≫ pullback.snd f t = pullback.snd g t := inv_over e he
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  let k₂ : Spec (CommRingCat.of (PadicInt 2)) ⟶ Spec (CommRingCat.of R) :=
    sp (Pi.evalRingHom P p₂)
  let k₃ : Spec (CommRingCat.of (PadicInt 3)) ⟶ Spec (CommRingCat.of R) :=
    sp (Pi.evalRingHom P p₃)
  obtain ⟨K, hK, ⟨r₂, r₃⟩⟩ := commonField
  letI : Field K := hK
  let z₂ := transfer e.inv k₂ (st (PadicInt 2) ≫ y)
  let z₃ := transfer e.inv k₃ (st (PadicInt 3) ≫ y)
  have hz₂ : unsp (sp r₂ ≫ z₂) marker = 0 := by
    rw [unsp_comp, RingHom.comp_apply, atTwo (unsp z₂), map_zero]
  have hz₃ : unsp (sp r₃ ≫ z₃) marker = 1 := by
    rw [unsp_comp, RingHom.comp_apply, atThree (unsp z₃), map_one]
  have h₂ : sp r₂ ≫ z₂ = transfer e.inv (sp r₂ ≫ k₂) (st K ≫ y) := by
    dsimp only [z₂]
    rw [transfer_natural, ← Category.assoc, sp_st]
  have h₃ : sp r₃ ≫ z₃ = transfer e.inv (sp r₃ ≫ k₃) (st K ≫ y) := by
    dsimp only [z₃]
    rw [transfer_natural, ← Category.assoc, sp_st]
  have hno := not_uniqueExtension_of_marker _ hz₂
  have hyes := uniqueExtension_of_marker _ hz₃
  rw [h₂] at hno
  rw [h₃] at hyes
  exact hno ((transfer_unique_iff e.symm he' _ _).mpr
    ((transfer_unique_iff e.symm he' _ _).mp hyes))
