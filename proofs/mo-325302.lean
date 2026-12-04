import OMAStatements.S_mo_325302
open OMA.S_mo_325302
open scoped BigOperators

lemma oma325302_telescope {n : ℕ} (f : Fin (n + 1) → ℕ) (d : Fin n → ℕ)
    (h : ∀ i, d i + f i.castSucc = f i.succ) :
    (∑ i, d i) + f 0 = f (Fin.last n) := by
  have hd : (∑ i, d i) + (∑ i : Fin n, f i.castSucc) =
      ∑ i : Fin n, f i.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h i)
  have hs := Fin.sum_univ_succ f
  have ht := Fin.sum_univ_castSucc f
  omega

lemma oma325302_group {P : Type} [DecidableEq P] {n : ℕ} (x : Fin n → P)
    (points : Finset P) (h : ∀ i, x i ∈ points) (d : P → ℕ) :
    (∑ i, d (x i)) = ∑ p ∈ points, (Finset.univ.filter fun i => x i = p).card * d p := by
  calc
    (∑ i, d (x i)) = ∑ i : Fin n, ∑ p ∈ points, if x i = p then d p else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · exact fun hn => (hn (h i)).elim
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp

section
variable {A : Type} [CommRing A]

lemma oma325302_factorSimple (P Q : Submodule A A) (h : P ⋖ Q) :
    IsSimpleModule A (Q ⧸ P.comap Q.subtype) := by
  apply isSimpleModule_iff_isCoatom.mpr
  have hm : (P.comap Q.subtype).map Q.subtype = P := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      exact ⟨⟨a, h.lt.le ha⟩, ha, rfl⟩
  have ht : (⊤ : Submodule A Q).map Q.subtype = Q := by simp
  have hi : Function.Injective (Submodule.map Q.subtype) :=
    Submodule.map_injective_of_injective Subtype.val_injective
  refine ⟨?_, ?_⟩
  · intro he
    rw [he, ht] at hm
    exact h.lt.ne hm.symm
  · intro U hU
    have hu : P < U.map Q.subtype := by
      rw [← hm]
      exact lt_of_le_of_ne (Submodule.map_mono hU.le) (fun he => hU.ne (hi he))
    have hu' : U.map Q.subtype ≤ Q :=
      (Submodule.map_mono (show U ≤ ⊤ from le_top)).trans ht.le
    have he : U.map Q.subtype = Q := by
      by_contra hn
      exact h.2 hu (lt_of_le_of_ne hu' hn)
    exact hi (he.trans ht.symm)

lemma oma325302_simpleResidue (M : Type) [AddCommGroup M] [Module A M]
    [IsSimpleModule A M] :
    ∃ p : MaximalSpectrum A, Nonempty (M ≃ₗ[A] A ⧸ p.asIdeal) := by
  have : IsSimpleOrder (Submodule A M) := (isSimpleModule_iff A M).mp inferInstance
  have hn : ∃ m : M, m ≠ 0 := by
    by_contra! h
    apply (bot_ne_top : (⊥ : Submodule A M) ≠ ⊤)
    ext z
    simp [h z]
  obtain ⟨m, hm⟩ := hn
  let f := LinearMap.toSpanSingleton A M m
  have hf : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective A hm
  let e := f.quotKerEquivOfSurjective hf
  have hs : IsSimpleModule A (A ⧸ f.ker) := by
    exact e.isSimpleModule_iff.mpr inferInstance
  have hc : IsCoatom f.ker := isSimpleModule_iff_isCoatom.mp hs
  exact ⟨⟨f.ker, ⟨hc⟩⟩, ⟨e.symm⟩⟩

end

lemma oma325302_dimension {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [Module.Finite k A] (P Q : Submodule A A) (h : P ≤ Q) :
    Module.finrank k (Q ⧸ P.comap Q.subtype) + Module.finrank k P = Module.finrank k Q := by
  let S := P.comap Q.subtype
  have hq := (Submodule.Quotient.restrictScalarsEquiv k S).finrank_eq
  have hp := ((Submodule.comapSubtypeEquivOfLe h).restrictScalars k).finrank_eq
  have hd := Submodule.finrank_quotient_add_finrank (S.restrictScalars k)
  change Module.finrank k (Q ⧸ S) + Module.finrank k P = Module.finrank k Q
  rw [← hq, ← hp]
  exact hd

theorem OMA.solution : type_of% @OMA.S_mo_325302.main := by
  classical
  intro k A _ _ _ _
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  let : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨s, hhead, hlast⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A A
  have hstep (i : Fin s.length) : s i.castSucc ⋖ s i.succ := s.step i
  have hfactor (i : Fin s.length) :
      ∃ p : MaximalSpectrum A, Nonempty
        ((s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[A] A ⧸ p.asIdeal) := by
    let := oma325302_factorSimple _ _ (hstep i)
    exact oma325302_simpleResidue _
  choose x hx using hfactor
  refine ⟨Finset.univ, s, x, fun p => Finset.mem_univ p, hhead, hlast, hx, ?_⟩
  let f : Fin (s.length + 1) → ℕ := fun i => Module.finrank k (s i)
  let d : Fin s.length → ℕ := fun i => Module.finrank k (A ⧸ (x i).asIdeal)
  have he (i : Fin s.length) : d i + f i.castSucc = f i.succ := by
    obtain ⟨e⟩ := hx i
    have hr := (e.restrictScalars k).finrank_eq
    dsimp [d, f]
    rw [← hr]
    exact oma325302_dimension _ _ (hstep i).lt.le
  have hs := oma325302_telescope f d he
  have h0 : f 0 = 0 := by
    change Module.finrank k s.head = 0
    rw [hhead]
    change Module.finrank k (⊥ : Submodule k A) = 0
    simp
  have htop : f (Fin.last s.length) = Module.finrank k A := by
    change Module.finrank k s.last = Module.finrank k A
    rw [hlast]
    exact ((Submodule.topEquiv : (⊤ : Submodule A A) ≃ₗ[A] A).restrictScalars k).finrank_eq
  rw [h0, Nat.add_zero, htop] at hs
  rw [← hs]
  exact oma325302_group x Finset.univ (fun i => Finset.mem_univ (x i))
    (fun p => Module.finrank k (A ⧸ p.asIdeal))
