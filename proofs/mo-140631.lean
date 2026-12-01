import OMAStatements.S_mo_140631

open OMA.S_mo_140631

private theorem localizationIsField {R : Type} [CommRing R]
    (h : ∀ a : R, ∃ b : R, a * a * b = a) (p : Ideal R) [p.IsPrime] :
    IsField (Localization.AtPrime p) := by
  let S := Localization.AtPrime p
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro z hz
  apply isUnit_iff_exists_inv.mp
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
  apply (IsLocalization.AtPrime.isUnit_mk'_iff S p a s).mpr
  intro ha
  obtain ⟨b, hb⟩ := h a
  have hab : a * b ∈ p := p.mul_mem_right b ha
  have hc : 1 - a * b ∉ p := by
    intro hc
    apply p.one_notMem
    simpa using p.add_mem hc hab
  apply hz
  refine (IsLocalization.mk'_eq_zero_iff a s).mpr ⟨⟨1 - a * b, hc⟩, ?_⟩
  change (1 - a * b) * a = 0
  rw [sub_mul, one_mul, show a * b * a = a * a * b by ac_rfl, hb, sub_self]

private theorem localizedInjective {R : Type} [CommRing R]
    (h : ∀ a : R, ∃ b : R, a * a * b = a)
    (M : Type) [AddCommGroup M] [Module R M] (p : Ideal R) [p.IsPrime] :
    Module.Injective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  let : Field (Localization.AtPrime p) := (localizationIsField h p).toField
  exact Module.injective_of_isSemisimpleRing _ _

private def eventuallyZeroIdeal (K : Type) [Field K] : Ideal (ℕ → K) where
  carrier := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨P, hP⟩
    refine ⟨max N P, fun n hn => ?_⟩
    change x n + y n = 0
    rw [hN n ((le_max_left N P).trans hn), hP n ((le_max_right N P).trans hn), add_zero]
  smul_mem' := by
    rintro r x ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change r n * x n = 0
    rw [hN n hn, mul_zero]

private theorem eventuallyZeroIdeal_not_injective (K : Type) [Field K] :
    ¬ Module.Injective (ℕ → K) (eventuallyZeroIdeal K) := by
  intro h
  let I := eventuallyZeroIdeal K
  obtain ⟨f, hf⟩ := h.out I.subtype Subtype.val_injective (LinearMap.id : I →ₗ[ℕ → K] I)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (f 1 : ℕ → K) n = 0 := (f 1).2
  let e : I := ⟨Pi.single N 1, by
    refine ⟨N + 1, fun n hn => ?_⟩
    exact Pi.single_eq_of_ne (by omega) _⟩
  have he : f (e : ℕ → K) = e := hf e
  have hm : f (e : ℕ → K) = (e : ℕ → K) • f 1 := by
    simpa only [smul_eq_mul, mul_one] using f.map_smul (e : ℕ → K) (1 : ℕ → K)
  have hcoord := congrArg (fun x : I => (x : ℕ → K) N) (hm.symm.trans he)
  change ((e : ℕ → K) N * (f 1 : ℕ → K) N) = (e : ℕ → K) N at hcoord
  rw [hN N le_rfl, mul_zero] at hcoord
  simp [e] at hcoord

theorem OMA.solution : type_of% @OMA.S_mo_140631.main := by
  constructor
  · intro R _ h M _ _ _ p _
    exact localizedInjective h M p
  · intro K _ h
    apply eventuallyZeroIdeal_not_injective K
    apply h (eventuallyZeroIdeal K)
    intro p _
    refine localizedInjective (fun a => ⟨fun n => (a n)⁻¹, ?_⟩) _ p
    funext n
    change a n * a n * (a n)⁻¹ = a n
    by_cases hn : a n = 0
    · simp [hn]
    · rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
