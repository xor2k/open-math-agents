import OMAStatements.S_mo_61689

open OMA.S_mo_61689

namespace W_mo_61689

variable (k K : Type) [Field k] [Field K] [Algebra k K]

def η : ZR k K := ⟨⊤, fun _ => trivial⟩

lemma mem_open (U : Set (ZR k K)) (hU : IsOpen U) : U.Nonempty → η k K ∈ U := by
  change TopologicalSpace.GenerateOpen _ U at hU
  induction hU with
  | basic s hs =>
      obtain ⟨x, rfl⟩ := hs
      intro _
      exact (trivial : x ∈ (⊤ : ValuationSubring K))
  | univ => intro _; trivial
  | inter s t _ _ hs ht =>
      rintro ⟨z, hz⟩
      exact ⟨hs ⟨z, hz.1⟩, ht ⟨z, hz.2⟩⟩
  | sUnion S _ ih =>
      rintro ⟨z, s, hs, hz⟩
      exact ⟨s, hs, ih s hs ⟨z, hz⟩⟩

lemma irr : IrreducibleSpace (ZR k K) := by
  have : Nonempty (ZR k K) := ⟨η k K⟩
  refine { isPreirreducible_univ := ?_, toNonempty := this }
  intro u v hu hv h1 h2
  rw [Set.univ_inter] at h1 h2
  exact ⟨η k K, trivial, mem_open k K u hu h1, mem_open k K v hv h2⟩

lemma contr : ContractibleSpace (ZR k K) := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨η k K, ⟨{ toFun := fun p => if p.1 = 0 then p.2 else η k K
                    continuous_toFun := ?_
                    map_zero_left := fun x => by simp
                    map_one_left := fun x => by simp }⟩⟩
  refine continuous_def.2 fun U hU => ?_
  rcases U.eq_empty_or_nonempty with h | h
  · subst h; simp
  have hη := mem_open k K U hU h
  have e : (fun p : unitInterval × ZR k K => if p.1 = 0 then p.2 else η k K) ⁻¹' U
      = (Prod.fst ⁻¹' {(0 : unitInterval)}ᶜ) ∪ (Prod.snd ⁻¹' U) := by
    ext ⟨t, x⟩
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht, hη]
  rw [e]
  exact (isOpen_compl_singleton.preimage continuous_fst).union (hU.preimage continuous_snd)

lemma alg_top [Algebra.IsAlgebraic k K] (V : ZR k K) : V.1 = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  let f : k →+* V.1 := (algebraMap k K).codRestrict V.1.toSubring V.2
  let g : k →ₐ[k] K := Algebra.ofId k K
  have hx : IsIntegral k x := (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  have : IsIntegral V.1 x := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map f, hp.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap V.1 K).comp f = algebraMap k K := by ext; rfl
    rwa [this]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V.1) (K := K)).1 this
  rw [← hy]; exact y.2

lemma exists_not_mem (x : K) (hx : Transcendental k x) : ∃ V : ZR k K, x ∉ V.1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl; exact hx isAlgebraic_zero
  have hy : Transcendental k x⁻¹ := fun h => hx (by simpa using h.inv)
  set A := Algebra.adjoin k ({x⁻¹} : Set K) with hA
  let y : A.toSubring := ⟨x⁻¹, Algebra.subset_adjoin rfl⟩
  have hnu : ¬ IsUnit y := by
    intro h
    obtain ⟨z, hz⟩ := h.exists_right_inv
    have hz' : x⁻¹ * (z : K) = 1 := congrArg Subtype.val hz
    have hzx : (z : K) = x := by
      field_simp at hz'; exact hz'
    have : x ∈ A := hzx ▸ z.2
    rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    apply hy
    refine ⟨Polynomial.X * p - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    · have hp' : Polynomial.aeval x⁻¹ p = x := hp
      simp [hp', hx0]
  obtain ⟨P, hP, hyP⟩ := exists_max_ideal_of_mem_nonunits hnu
  have : P.IsPrime := hP.isPrime
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime A.toSubring P).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have hAV : A.toSubring ≤ V.toSubring :=
    le_trans (LocalSubring.le_ofPrime A.toSubring P) hle
  refine ⟨⟨V, fun a => hAV (A.algebraMap_mem a)⟩, fun hxV => ?_⟩
  have hyB : x⁻¹ ∈ (LocalSubring.ofPrime A.toSubring P).toSubring :=
    LocalSubring.le_ofPrime A.toSubring P y.2
  have hbu : ¬ IsUnit (⟨x⁻¹, hyB⟩ : (LocalSubring.ofPrime A.toSubring P).toSubring) := by
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (S := (LocalSubring.ofPrime A.toSubring P).toSubring) (I := P) (x := y)).2 hyP
  apply hbu
  refine hloc.map_nonunit _ (isUnit_iff_exists_inv.2 ⟨⟨x, hxV⟩, ?_⟩)
  exact Subtype.ext (inv_mul_cancel₀ hx0)

end W_mo_61689

open W_mo_61689 in
theorem OMA.solution : type_of% @OMA.S_mo_61689.main := by
  intro k K _ _ _
  refine ⟨⟨η k K, rfl, mem_open k K⟩, irr k K, contr k K, ?_, ?_⟩
  · intro h
    refine ⟨fun x => ?_⟩
    by_contra hx
    obtain ⟨V, hV⟩ := exists_not_mem k K x hx
    have := Subsingleton.elim V (η k K)
    exact hV (this ▸ trivial)
  · intro h
    exact ⟨fun a b => Subtype.ext ((alg_top k K a).trans (alg_top k K b).symm)⟩
