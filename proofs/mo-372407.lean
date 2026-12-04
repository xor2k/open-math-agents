import OMAStatements.S_mo_372407
open OMA.S_mo_372407

def OMA.TupleReps {H A : Type*} [Group H] (ρ : H →* Equiv.Perm A) : Prop :=
  ∀ n : ℕ, ∃ (I : Type) (_ : Finite I) (r : I → Fin n → A),
    ∀ x : Fin n → A, ∃ i : I, ∃ h : H, ∀ j, x j = ρ h (r i j)

lemma OMA.tupleReps_of_distinct {H : Type*} [Group H] (ρ : H →* Equiv.Perm ℕ)
    (hr : ∀ n : ℕ, ∃ R : Finset (Fin n ↪ ℕ),
      ∀ x : Fin n ↪ ℕ, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)) :
    OMA.TupleReps ρ := by
  classical
  choose R hR using hr
  intro n
  let I := Σ m : Fin (n + 1), ↥(R m.val) × (Fin n → Fin m.val)
  refine ⟨I, inferInstance, fun z j => z.2.1.val (z.2.2 j), ?_⟩
  intro x
  let S : Finset ℕ := Finset.univ.image x
  have hc : S.card ≤ n := by
    simpa [S] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x))
  let e : Fin S.card ≃ ↥S := by
    simpa using (Fintype.equivFin ↥S).symm
  let X : Fin S.card ↪ ℕ := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let f : Fin n → Fin S.card := fun j =>
    e.symm ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j)⟩
  have he (j : Fin n) : X (f j) = x j := by
    exact congrArg Subtype.val (e.apply_symm_apply _)
  obtain ⟨y, hy, h, hh⟩ := hR S.card X
  refine ⟨⟨⟨S.card, Nat.lt_succ_of_le hc⟩, ⟨y, hy⟩, f⟩, h, ?_⟩
  intro j
  exact (he j).symm.trans (hh (f j))

lemma OMA.finite_tupleAction (H : Type*) [Group H] [Finite H] :
    ∃ ρ : H →* Equiv.Perm H, Function.Injective ρ ∧ OMA.TupleReps ρ := by
  classical
  letI := Fintype.ofFinite H
  let e := Fintype.equivFin H
  refine ⟨MulAction.toPermHom H H, ?_, ?_⟩
  · intro a b h
    have hh := DFunLike.congr_fun h (1 : H)
    simpa using hh
  · intro n
    refine ⟨Fin n → Fin (Fintype.card H), inferInstance, fun i j => e.symm (i j), ?_⟩
    intro x
    refine ⟨fun j => e (x j), 1, ?_⟩
    intro j
    simp

lemma OMA.prod_tupleAction {H L A B : Type*} [Group H] [Group L]
    [Nonempty A] [Nonempty B]
    (ρA : H →* Equiv.Perm A) (ρB : L →* Equiv.Perm B)
    (hiA : Function.Injective ρA) (hiB : Function.Injective ρB)
    (hrA : OMA.TupleReps ρA) (hrB : OMA.TupleReps ρB) :
    ∃ ρ : H × L →* Equiv.Perm (A × B), Function.Injective ρ ∧ OMA.TupleReps ρ := by
  classical
  let ρ : H × L →* Equiv.Perm (A × B) :=
    { toFun := fun g => Equiv.prodCongr (ρA g.1) (ρB g.2)
      map_one' := by
        apply Equiv.ext
        intro z
        change ((ρA 1) z.1, (ρB 1) z.2) = z
        simp
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro z
        change ((ρA (g.1 * h.1)) z.1, (ρB (g.2 * h.2)) z.2) =
          ((ρA g.1) ((ρA h.1) z.1), (ρB g.2) ((ρB h.2) z.2))
        simp [Equiv.Perm.mul_apply] }
  refine ⟨ρ, ?_, ?_⟩
  · intro g h hh
    apply Prod.ext
    · apply hiA
      apply Equiv.ext
      intro a
      let b : B := Classical.choice inferInstance
      exact congrArg Prod.fst (DFunLike.congr_fun hh (a, b))
    · apply hiB
      apply Equiv.ext
      intro b
      let a : A := Classical.choice inferInstance
      exact congrArg Prod.snd (DFunLike.congr_fun hh (a, b))
  · intro n
    obtain ⟨I, hI, r, hr⟩ := hrA n
    obtain ⟨J, hJ, t, ht⟩ := hrB n
    refine ⟨I × J, inferInstance, fun ij k => (r ij.1 k, t ij.2 k), ?_⟩
    intro x
    obtain ⟨i, g, hg⟩ := hr (fun k => (x k).1)
    obtain ⟨j, h, hh⟩ := ht (fun k => (x k).2)
    exact ⟨(i, j), (g, h), fun k => Prod.ext (hg k) (hh k)⟩

lemma OMA.oligomorphic_of_tupleAction {H A : Type*} [Group H] [Countable A] [Infinite A]
    (ρ : H →* Equiv.Perm A) (hi : Function.Injective ρ) (hr : OMA.TupleReps ρ) :
    Oligomorphic H := by
  classical
  obtain ⟨e⟩ : Nonempty (A ≃ ℕ) := nonempty_equiv_of_countable
  let σ : H →* Equiv.Perm ℕ :=
    { toFun := fun g => e.symm.trans ((ρ g).trans e)
      map_one' := by
        apply Equiv.ext
        intro z
        change e ((ρ 1) (e.symm z)) = z
        simp
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro z
        change e ((ρ (g * h)) (e.symm z)) = e ((ρ g) (e.symm (e ((ρ h) (e.symm z)))))
        simp [Equiv.Perm.mul_apply] }
  refine ⟨σ, ?_, ?_⟩
  · intro g h hh
    apply hi
    apply Equiv.ext
    intro a
    apply e.injective
    have hz := DFunLike.congr_fun hh (e a)
    change e ((ρ g) (e.symm (e a))) = e ((ρ h) (e.symm (e a))) at hz
    simpa only [Equiv.symm_apply_apply] using hz
  · intro n
    obtain ⟨I, hI, r, hR⟩ := hr n
    let J := {i : I // Function.Injective (r i)}
    letI : Fintype J := Fintype.ofFinite J
    let y : J → (Fin n ↪ ℕ) := fun i =>
      ⟨fun j => e (r i.val j), e.injective.comp i.property⟩
    refine ⟨Finset.univ.image y, ?_⟩
    intro x
    obtain ⟨i, g, hg⟩ := hR (fun j => e.symm (x j))
    have hj : Function.Injective (r i) := by
      intro a b hab
      apply x.injective
      apply e.symm.injective
      rw [hg a, hg b, hab]
    refine ⟨y ⟨i, hj⟩, Finset.mem_image_of_mem y (Finset.mem_univ _), g, ?_⟩
    intro j
    change x j = e ((ρ g) (e.symm (e (r i j))))
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using congrArg e (hg j)

lemma OMA.oligomorphic_prod {K Q : Type*} [Group K] [Group Q] [Countable K]
    (hk : Finite K ∨ Oligomorphic K) (hq : Oligomorphic Q) :
    Oligomorphic (K × Q) := by
  obtain ⟨ρQ, hiQ, hrQ⟩ := hq
  have hQ := OMA.tupleReps_of_distinct ρQ hrQ
  rcases hk with hK | ⟨ρK, hiK, hrK⟩
  · letI : Finite K := hK
    obtain ⟨ρK, hiK, hrK⟩ := OMA.finite_tupleAction K
    obtain ⟨ρ, hi, hr⟩ := OMA.prod_tupleAction ρK ρQ hiK hiQ hrK hQ
    exact OMA.oligomorphic_of_tupleAction ρ hi hr
  · obtain ⟨ρ, hi, hr⟩ :=
      OMA.prod_tupleAction ρK ρQ hiK hiQ (OMA.tupleReps_of_distinct ρK hrK) hQ
    exact OMA.oligomorphic_of_tupleAction ρ hi hr

theorem OMA.solution : type_of% @OMA.S_mo_372407.main := by
  intro K G Q _ _ _ _ _ _ i p hi _ hker hq hk hs
  obtain ⟨s, hs, hc⟩ := hs
  have hps (q : Q) : p (s q) = q := DFunLike.congr_fun hs q
  have hip (k : K) : p (i k) = 1 := by
    have hm : i k ∈ i.range := ⟨k, rfl⟩
    rw [hker] at hm
    exact hm
  let f : K × Q →* G :=
    { toFun := fun x => i x.1 * s x.2
      map_one' := by simp
      map_mul' := by
        intro a b
        change i (a.1 * b.1) * s (a.2 * b.2) = (i a.1 * s a.2) * (i b.1 * s b.2)
        rw [map_mul, map_mul]
        calc
          _ = i a.1 * (i b.1 * s a.2) * s b.2 := by simp only [mul_assoc]
          _ = i a.1 * (s a.2 * i b.1) * s b.2 := by rw [(hc b.1 a.2).eq]
          _ = _ := by simp only [mul_assoc] }
  have hpf (x : K × Q) : p (f x) = x.2 := by
    change p (i x.1 * s x.2) = x.2
    rw [map_mul, hip, hps, one_mul]
  have hfi : Function.Injective f := by
    rintro ⟨a, q⟩ ⟨b, r⟩ h
    have hqr : q = r := (hpf (a, q)).symm.trans ((congrArg p h).trans (hpf (b, r)))
    subst r
    change i a * s q = i b * s q at h
    have hab := hi (mul_right_cancel h)
    subst b
    rfl
  have hfs : Function.Surjective f := by
    intro g
    have hm : g * (s (p g))⁻¹ ∈ p.ker := by
      change p (g * (s (p g))⁻¹) = 1
      rw [map_mul, map_inv, hps, mul_inv_cancel]
    rw [← hker] at hm
    obtain ⟨k, hk'⟩ := hm
    refine ⟨(k, p g), ?_⟩
    change i k * s (p g) = g
    rw [hk']
    simp
  let e := MulEquiv.ofBijective f ⟨hfi, hfs⟩
  obtain ⟨ρ, hρ, hr⟩ := OMA.oligomorphic_prod hk hq
  refine ⟨ρ.comp e.symm.toMonoidHom, hρ.comp e.symm.injective, ?_⟩
  intro n
  obtain ⟨R, hR⟩ := hr n
  refine ⟨R, ?_⟩
  intro x
  obtain ⟨y, hy, z, hz⟩ := hR x
  refine ⟨y, hy, e z, ?_⟩
  intro j
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hz j
