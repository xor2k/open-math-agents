import OMAStatements.S_mo_256171

open OMA.S_mo_256171

namespace P256171

open Polynomial

universe u v w

lemma notunr {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S)
    (hφ : φ.FormallyUnramified) (I : Ideal T) (hI : I ^ 2 = ⊥) (g₁ g₂ : S →+* T)
    (h : ∀ r, g₁ (φ r) = g₂ (φ r)) (hs : ∀ s, g₁ s - g₂ s ∈ I) (s : S) : g₁ s = g₂ s := by
  letI := φ.toAlgebra
  letI := (g₁.comp φ).toAlgebra
  haveI : Algebra.FormallyUnramified R S := hφ
  let G₁ : S →ₐ[R] T := { g₁ with commutes' := fun r => rfl }
  let G₂ : S →ₐ[R] T := { g₂ with commutes' := fun r => (h r).symm }
  have : G₁ = G₂ := Algebra.FormallyUnramified.ext (I := I) ⟨2, hI⟩
    (fun x => Ideal.Quotient.eq.2 (hs x))
  exact congrArg (fun F : S →ₐ[R] T => F s) this

/-- `q ↦ q + q' ε`. -/
noncomputable def tay (k : Type u) [Field k] : k[X] →+* TrivSqZeroExt k[X] k[X] where
  toFun q := TrivSqZeroExt.inl q + TrivSqZeroExt.inr (derivative q)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_mul' p q := by
    ext1
    · simp
    · simp [derivative_mul]; ring

lemma card_ne (G : Type w) [Group G] [Finite G] : Nat.card G ≠ 0 := Nat.card_pos.ne'

lemma tame {G : Type w} [Group G] [Finite G] {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (ρ : G →* (A ≃+* A)) (σ : G →* (B ≃+* B)) (f : A →+* B)
    (h : ∀ g a, f (ρ g a) = σ g (f a)) (hf : Function.Surjective f)
    (hu : IsUnit (Nat.card G : B)) : Function.Surjective (invMap ρ σ f h) := by
  classical
  have := Fintype.ofFinite G
  intro b
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hcinv : ∀ g, σ g c = c := by
    intro g
    have h1 : (Nat.card G : B) * σ g c = 1 := by
      have := congrArg (σ g) hc
      rwa [map_mul, map_natCast, map_one] at this
    calc σ g c = ((Nat.card G : B) * c) * σ g c := by rw [hc, one_mul]
      _ = c * ((Nat.card G : B) * σ g c) := by ring
      _ = c := by rw [h1, mul_one]
  obtain ⟨a, ha⟩ := hf (c * b)
  refine ⟨⟨∑ g, ρ g a, fun g => ?_⟩, Subtype.ext ?_⟩
  · rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
    simp
  · change f (∑ g, ρ g a) = b
    have hb : ∀ g, σ g (b : B) = b := b.2
    simp only [map_sum, h, ha, map_mul, hcinv, hb]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_assoc,
      hc, one_mul]

lemma power {G : Type w} [Group G] [Finite G] {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (ρ : G →* (A ≃+* A)) (σ : G →* (B ≃+* B)) (f : A →+* B)
    (h : ∀ g a, f (ρ g a) = σ g (f a)) (hf : Function.Surjective f) (b : inv σ) :
    ∃ a : inv ρ, invMap ρ σ f h a = b ^ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := hf b
  refine ⟨⟨∏ g, ρ g a, fun g => ?_⟩, Subtype.ext ?_⟩
  · rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun x => ?_
    simp
  · change f (∏ g, ρ g a) = ((b ^ Nat.card G : inv σ) : B)
    have hb : ∀ g, σ g (b : B) = b := b.2
    simp only [map_prod, h, ha, hb]
    simp

section wild
variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

noncomputable def cyc : Multiplicative (ZMod p) →*
    (MvPolynomial (ZMod p) k ≃+* MvPolynomial (ZMod p) k) where
  toFun g := (MvPolynomial.renameEquiv k (Equiv.addLeft g.toAdd)).toRingEquiv
  map_one' := by
    refine RingEquiv.ext fun a => ?_
    change MvPolynomial.rename _ a = a
    have : ((Equiv.addLeft (Multiplicative.toAdd (1 : Multiplicative (ZMod p)))) :
      ZMod p → ZMod p) = id := by ext x; simp
    rw [this, MvPolynomial.rename_id_apply]
  map_mul' g g' := by
    refine RingEquiv.ext fun a => ?_
    change MvPolynomial.rename _ a = MvPolynomial.rename _ (MvPolynomial.rename _ a)
    rw [MvPolynomial.rename_rename]
    congr 2
    ext x
    simp [add_assoc]

noncomputable def dg : MvPolynomial (ZMod p) k →+* k[X] :=
  (MvPolynomial.aeval (fun _ : ZMod p => (X : k[X]))).toRingHom

lemma dg_X (i : ZMod p) : dg p k (MvPolynomial.X i) = X := by simp [dg]
lemma dg_C (c : k) : dg p k (MvPolynomial.C c) = C c := by simp [dg]

lemma dg_cyc (g : Multiplicative (ZMod p)) (a : MvPolynomial (ZMod p) k) :
    dg p k (cyc p k g a) = dg p k a := by
  change MvPolynomial.aeval _ (MvPolynomial.rename _ a) = MvPolynomial.aeval _ a
  rw [MvPolynomial.aeval_rename]
  rfl

lemma chain (a : MvPolynomial (ZMod p) k) :
    derivative (dg p k a) = ∑ i, dg p k (MvPolynomial.pderiv i a) := by
  classical
  induction a using MvPolynomial.induction_on with
  | C c => simp [dg_C]
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | mul_X a j ha =>
    simp only [map_mul, dg_X, derivative_mul, ha, derivative_X, mul_one, MvPolynomial.pderiv_mul,
      map_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [MvPolynomial.pderiv_X_of_ne hij.symm]; simp
    · simp

lemma pderiv_cyc (g : Multiplicative (ZMod p)) (i : ZMod p) (a : MvPolynomial (ZMod p) k) :
    MvPolynomial.pderiv (g.toAdd + i) (cyc p k g a) = cyc p k g (MvPolynomial.pderiv i a) := by
  change MvPolynomial.pderiv (g.toAdd + i) (MvPolynomial.rename (Equiv.addLeft g.toAdd) a) =
    MvPolynomial.rename (Equiv.addLeft g.toAdd) (MvPolynomial.pderiv i a)
  exact MvPolynomial.pderiv_rename (Equiv.addLeft g.toAdd).injective i a

lemma deriv_inv (a : MvPolynomial (ZMod p) k) (ha : ∀ g, cyc p k g a = a) :
    derivative (dg p k a) = 0 := by
  rw [chain]
  have h1 : ∀ i, dg p k (MvPolynomial.pderiv i a) = dg p k (MvPolynomial.pderiv 0 a) := by
    intro i
    have := pderiv_cyc p k (Multiplicative.ofAdd i) 0 a
    rw [ha] at this
    simp only [toAdd_ofAdd, add_zero] at this
    rw [this, dg_cyc]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  have : (p : k[X]) = 0 := CharP.cast_eq_zero _ _
  rw [this, zero_mul]

end wild

section et
variable (k : Type u) [Field k]

noncomputable def sg : ℤˣ →* (k[X] ≃+* k[X]) where
  toFun u := if u = 1 then 1 else (algEquivAevalNegX (R := k)).toRingEquiv
  map_one' := by simp
  map_mul' u v := by
    have hn : ((-1 : ℤˣ) = 1) = False := by simp
    have hsq : (algEquivAevalNegX (R := k)).toRingEquiv * (algEquivAevalNegX (R := k)).toRingEquiv
        = 1 := by
      ext1 a
      change algEquivAevalNegX (algEquivAevalNegX a) = a
      have := AlgHom.congr_fun (algHom_ext (f := ((algEquivAevalNegX (R := k)).toAlgHom.comp
        (algEquivAevalNegX (R := k)).toAlgHom)) (g := AlgHom.id k k[X]) (by simp)) a
      simpa using this
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hn, hsq]

lemma sg_C (g : ℤˣ) (c : k) : sg k g (C c) = C c := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · change algEquivAevalNegX (C c) = C c
    simp

lemma sg_neg (a : k[X]) : sg k (-1) a = a.comp (-X) := by
  change algEquivAevalNegX a = _
  rw [comp_eq_aeval]
  simp

/-- the coinduced action. -/
def coind {G : Type*} [Group G] {A : Type*} [CommRing A] (ρ : G →* (A ≃+* A)) :
    G →* ((G → A) ≃+* (G → A)) where
  toFun g :=
    { toFun := fun F h => ρ g (F (g⁻¹ * h))
      invFun := fun F h => ρ g⁻¹ (F (g * h))
      left_inv := fun F => by
        ext h
        change (ρ g⁻¹ * ρ g) _ = _
        rw [← map_mul]; simp
      right_inv := fun F => by
        ext h
        change (ρ g * ρ g⁻¹) _ = _
        rw [← map_mul]; simp
      map_mul' := fun F F' => by ext h; simp
      map_add' := fun F F' => by ext h; simp }
  map_one' := by
    ext F h
    change ρ 1 (F (1⁻¹ * h)) = F h
    simp
  map_mul' g g' := by
    ext F h
    change ρ (g * g') (F ((g * g')⁻¹ * h)) = ρ g (ρ g' (F (g'⁻¹ * (g⁻¹ * h))))
    rw [map_mul, mul_inv_rev, mul_assoc]; rfl

end et

end P256171

open Polynomial P256171 in
theorem OMA.solution : type_of% @OMA.S_mo_256171.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ A B _ _ ρ σ f h hf
    exact ⟨fun hu => ⟨tame ρ σ f h hf hu,
      RingHom.FormallyUnramified.of_surjective (tame ρ σ f h hf hu)⟩, power ρ σ f h hf⟩
  · intro p _ k _ _
    have h : ∀ g a, dg p k (cyc p k g a) =
        (1 : Multiplicative (ZMod p) →* (k[X] ≃+* k[X])) g (dg p k a) := fun g a => dg_cyc p k g a
    refine ⟨cyc p k, dg p k, h, ?_, ?_, dg_X p k, dg_C p k, ?_, ?_⟩
    · intro g i
      change MvPolynomial.rename _ (MvPolynomial.X i) = _
      simp
    · intro g c
      change MvPolynomial.rename _ (MvPolynomial.C c) = _
      simp
    · intro q
      refine ⟨aeval (MvPolynomial.X 0) q, ?_⟩
      have := AlgHom.congr_fun (algHom_ext (f := ((MvPolynomial.aeval
        (fun _ : ZMod p => (X : k[X]))).comp (aeval (R := k) (MvPolynomial.X (0 : ZMod p)))))
        (g := AlgHom.id k k[X]) (by simp)) q
      exact this
    · intro hu
      let s : inv (1 : Multiplicative (ZMod p) →* (k[X] ≃+* k[X])) := ⟨X, fun g => rfl⟩
      have := notunr _ hu (TrivSqZeroExt.kerIdeal k[X] k[X]) (TrivSqZeroExt.kerIdeal_sq _ _)
        ((TrivSqZeroExt.inlHom k[X] k[X]).comp (Subring.subtype _))
        ((tay k).comp (Subring.subtype _)) (fun r => by
          change TrivSqZeroExt.inl (dg p k r) =
            TrivSqZeroExt.inl (dg p k r) + TrivSqZeroExt.inr (derivative (dg p k r))
          rw [deriv_inv p k r r.2]; simp) (fun s => by
          change TrivSqZeroExt.inl (s : k[X]) -
            (TrivSqZeroExt.inl (s : k[X]) + TrivSqZeroExt.inr (derivative (s : k[X]))) ∈ _
          rw [TrivSqZeroExt.mem_kerIdeal_iff_inr]
          ext <;> simp) s
      have h2 := congrArg TrivSqZeroExt.snd this
      change (0 : k[X]) = 0 + derivative (X : k[X]) at h2
      simp at h2
  · intro k _ h2
    let f : k[X] →+* (ℤˣ → k[X]) := algebraMap _ _
    have h : ∀ g a, f (sg k g a) = coind (sg k) g (f a) := fun g a => rfl
    refine ⟨sg k, coind (sg k), f, h, ?_, sg_C k, fun a u => rfl, ?_, ?_⟩
    · rw [sg_neg]; simp
    · have : Algebra.Etale k[X] (ℤˣ → k[X]) := inferInstance
      exact (RingHom.etale_algebraMap).2 this
    · intro hu
      let ev : (ℤˣ → k[X]) →+* k[X] := Pi.evalRingHom _ 1
      let e0 : TrivSqZeroExt k[X] k[X] →+* TrivSqZeroExt k k := RingHom.id _ |>.comp
        { toFun := fun x => TrivSqZeroExt.inl (eval 0 x.fst) + TrivSqZeroExt.inr (eval 0 x.snd)
          map_one' := by ext <;> simp
          map_zero' := by ext <;> simp
          map_add' := fun x y => by ext <;> simp
          map_mul' := fun x y => by ext <;> simp }
      let s : inv (coind (sg k)) := ⟨fun u => sg k u X, fun g => by
        ext1 u
        change sg k g (sg k (g⁻¹ * u) X) = sg k u X
        change (sg k g * sg k (g⁻¹ * u)) X = _
        rw [← map_mul, mul_inv_cancel_left]⟩
      have := notunr _ hu (TrivSqZeroExt.kerIdeal k k) (TrivSqZeroExt.kerIdeal_sq _ _)
        (((e0.comp (TrivSqZeroExt.inlHom k[X] k[X])).comp ev).comp (Subring.subtype _))
        (((e0.comp (tay k)).comp ev).comp (Subring.subtype _)) (fun r => by
          have h3 : derivative (r : k[X]) = 0 + derivative (r : k[X]) := by simp
          have h4 : eval 0 (derivative (r : k[X])) = 0 := by
            have h5 : sg k (-1) (r : k[X]) = r := r.2 (-1)
            rw [sg_neg] at h5
            have h6 := congrArg (fun q => eval 0 (derivative q)) h5
            simp only [derivative_comp, eval_mul, eval_comp] at h6
            simp only [derivative_neg, derivative_X, eval_neg, eval_one, eval_X, neg_zero] at h6
            have h7 : (2 : k) * eval 0 (derivative (r : k[X])) = 0 := by linear_combination -h6
            exact (mul_eq_zero.1 h7).resolve_left h2
          change TrivSqZeroExt.inl (eval 0 (r : k[X])) + TrivSqZeroExt.inr (eval 0 0) =
            TrivSqZeroExt.inl (eval 0 ((r : k[X]) + 0)) +
              TrivSqZeroExt.inr (eval 0 (0 + derivative (r : k[X])))
          rw [← h3, h4]; simp) (fun s => by
          rw [TrivSqZeroExt.mem_kerIdeal_iff_inr]
          ext <;> simp [e0, tay]) s
      have h8 := congrArg TrivSqZeroExt.snd this
      have h9 : ((s : ℤˣ → k[X]) 1) = X := by
        change sg k 1 X = X
        simp
      change (0 : k) + eval 0 (0 : k[X]) = 0 + eval 0 (0 + derivative ((s : ℤˣ → k[X]) 1)) at h8
      rw [h9] at h8
      simp at h8
