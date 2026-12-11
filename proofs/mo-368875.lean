import OMAStatements.S_mo_368875
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace OMA.S_mo_368875_Proof

universe u

private lemma part1 {S ι : Type*} [TopologicalSpace S] (U : ι → Set S)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ) :
    (∀ a, (a, a) ∈ OMA.S_mo_368875.coverRel U) ∧
    (∀ a b, (a, b) ∈ OMA.S_mo_368875.coverRel U → (b, a) ∈ OMA.S_mo_368875.coverRel U) ∧
    (∀ a b c, (a, b) ∈ OMA.S_mo_368875.coverRel U → (b, c) ∈ OMA.S_mo_368875.coverRel U →
      (a, c) ∈ OMA.S_mo_368875.coverRel U) ∧
    IsOpenMap (fun p : OMA.S_mo_368875.coverRel U => p.1.1) ∧
    IsOpenMap (fun p : OMA.S_mo_368875.coverRel U => p.1.2) ∧
    (∃ f : Quot (fun a b => (a, b) ∈ OMA.S_mo_368875.coverRel U) → S, Function.Bijective f) ∧
    (IsClosed (OMA.S_mo_368875.coverRel U) ↔ IsClosed (Set.diagonal S)) := by
  let π : (Σ i, U i) → S := fun a => a.2.1
  have hπ_cont : Continuous π := continuous_sigma (fun _ => continuous_subtype_val)
  have hπ_surj : Function.Surjective π := by
    intro s
    have hs : s ∈ ⋃ i, U i := hcover ▸ Set.mem_univ s
    rcases Set.mem_iUnion.mp hs with ⟨i, hi⟩
    exact ⟨⟨i, ⟨s, hi⟩⟩, rfl⟩
  have hπ_open : IsOpenMap π := by
    intro W hW
    have hW_eq : π '' W = ⋃ i, Subtype.val '' ((Sigma.mk (β := fun j => ↥(U j)) i) ⁻¹' W) := by
      ext s
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Sigma.exists]
      constructor
      · rintro ⟨i, x, hx, rfl⟩
        exact ⟨i, x, hx, rfl⟩
      · rintro ⟨i, x, hx, rfl⟩
        exact ⟨i, x, hx, rfl⟩
    rw [hW_eq]
    exact isOpen_iUnion fun i =>
      (hopen i).isOpenMap_subtype_val _ (isOpen_sigma_iff.mp hW i)
  refine ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2, ?_, ?_, ?_, ?_⟩
  · intro V hV
    rcases isOpen_induced_iff.mp hV with ⟨V', hV', rfl⟩
    rw [isOpen_iff_forall_mem_open]
    rintro a ⟨⟨⟨a', b'⟩, hab⟩, hpV, rfl⟩
    rcases isOpen_prod_iff.mp hV' a' b' hpV with ⟨A, B, hA, hB, haA, hbB, hAB⟩
    rcases b' with ⟨j, y⟩
    let T_B : Set S := Subtype.val '' ((Sigma.mk (β := fun j => ↥(U j)) j) ⁻¹' B)
    have hTB : IsOpen T_B := (hopen j).isOpenMap_subtype_val _ (isOpen_sigma_iff.mp hB j)
    refine ⟨A ∩ π ⁻¹' T_B, ?_, hA.inter (hTB.preimage hπ_cont), haA, ?_⟩
    · rintro z ⟨hzA, hzT⟩
      rcases hzT with ⟨y', hy'B, hy'eq⟩
      have hrel : (z, (⟨j, y'⟩ : Σ i, U i)) ∈ OMA.S_mo_368875.coverRel U := hy'eq.symm
      exact ⟨⟨(z, ⟨j, y'⟩), hrel⟩, hAB ⟨hzA, hy'B⟩, rfl⟩
    · exact ⟨y, hbB, hab.symm⟩
  · intro V hV
    rcases isOpen_induced_iff.mp hV with ⟨V', hV', rfl⟩
    rw [isOpen_iff_forall_mem_open]
    rintro b ⟨⟨⟨a', b'⟩, hab⟩, hpV, rfl⟩
    rcases isOpen_prod_iff.mp hV' a' b' hpV with ⟨A, B, hA, hB, haA, hbB, hAB⟩
    rcases a' with ⟨i, x⟩
    let T_A : Set S := Subtype.val '' ((Sigma.mk (β := fun j => ↥(U j)) i) ⁻¹' A)
    have hTA : IsOpen T_A := (hopen i).isOpenMap_subtype_val _ (isOpen_sigma_iff.mp hA i)
    refine ⟨B ∩ π ⁻¹' T_A, ?_, hB.inter (hTA.preimage hπ_cont), hbB, ?_⟩
    · rintro z ⟨hzB, hzT⟩
      rcases hzT with ⟨x', hx'A, hx'eq⟩
      have hrel : ((⟨i, x'⟩ : Σ k, U k), z) ∈ OMA.S_mo_368875.coverRel U := hx'eq
      exact ⟨⟨(⟨i, x'⟩, z), hrel⟩, hAB ⟨hx'A, hzB⟩, rfl⟩
    · exact ⟨x, haA, hab⟩
  · refine ⟨Quot.lift π (fun _ _ h => h), ?_, ?_⟩
    · intro q1 q2 hq
      induction q1 using Quot.ind with
      | _ a =>
        induction q2 using Quot.ind with
        | _ b =>
          exact Quot.sound hq
    · intro s
      rcases hπ_surj s with ⟨a, rfl⟩
      exact ⟨Quot.mk _ a, rfl⟩
  · have hpre : OMA.S_mo_368875.coverRel U = Prod.map π π ⁻¹' Set.diagonal S := rfl
    rw [hpre]
    constructor
    · intro hcl
      rw [← isOpen_compl_iff] at hcl ⊢
      have himg : (Set.diagonal S)ᶜ = Prod.map π π '' (Prod.map π π ⁻¹' Set.diagonal S)ᶜ := by
        rw [← Set.preimage_compl, Set.image_preimage_eq _ (hπ_surj.prodMap hπ_surj)]
      rw [himg]
      exact (hπ_open.prodMap hπ_open) _ hcl
    · intro hcl
      exact hcl.preimage (hπ_cont.prodMap hπ_cont)

private lemma part2 (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ Function.Surjective (OMA.S_mo_368875.doubledOriginMap K) ∧
    (∀ P : MvPolynomial (Fin 2) K,
      OMA.S_mo_368875.doubledOriginMap K P = 0 ↔
      ∃ Q : MvPolynomial (Fin 2) K, P = (MvPolynomial.X 1 - MvPolynomial.X 0) * Q) := by
  let ι : MvPolynomial (Fin 1) K →+* AddMonoidAlgebra K ℤ :=
    MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
      (fun _ => AddMonoidAlgebra.single (1 : ℤ) (1 : K))
  have hι_mon : ∀ d : Fin 1 →₀ ℕ, ∀ c : K,
      ι (MvPolynomial.monomial d c) = AddMonoidAlgebra.single ((d 0 : ℤ)) c := by
    intro d c
    have hmon : MvPolynomial.monomial d c = MvPolynomial.C c * MvPolynomial.X 0 ^ d 0 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
    rw [hmon, map_mul, map_pow]
    simp [ι, AddMonoidAlgebra.singleZeroRingHom, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    ext d
    have h0 : (ι Q).coeff (d 0 : ℤ) = 0 := by rw [hQ]; simp
    rw [MvPolynomial.as_sum Q, map_sum] at h0
    simp only [hι_mon, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h0
    rw [Finset.sum_eq_single d] at h0
    · simpa using h0
    · intro b _ hbne
      rw [if_neg]
      intro heq
      apply hbne
      exact Finsupp.ext fun i => by fin_cases i; exact Nat.cast_injective heq
    · intro hd
      simp [MvPolynomial.notMem_support_iff.mp hd]
  let π₁ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 1) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun _ => MvPolynomial.X 0)
  have hcomp : OMA.S_mo_368875.doubledOriginMap K = ι.comp π₁ := by
    apply MvPolynomial.ringHom_ext
    · intro k; simp [OMA.S_mo_368875.doubledOriginMap, ι, π₁]
    · intro i; simp [OMA.S_mo_368875.doubledOriginMap, ι, π₁]
  constructor
  · intro hsurj
    rcases hsurj (AddMonoidAlgebra.single (-1 : ℤ) (1 : K)) with ⟨P, hP⟩
    rw [hcomp, RingHom.comp_apply] at hP
    have hneg : (ι (π₁ P)).coeff (-1 : ℤ) = 0 := by
      rw [MvPolynomial.as_sum (π₁ P), map_sum]
      simp only [hι_mon, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      apply Finset.sum_eq_zero
      intro d _
      rw [if_neg]
      omega
    have h1 : (AddMonoidAlgebra.single (-1 : ℤ) (1 : K)).coeff (-1 : ℤ) = (1 : K) := by
      simp [AddMonoidAlgebra.coeff_single]
    rw [← hP, hneg] at h1
    exact zero_ne_one h1
  · intro P
    constructor
    · intro hP
      rw [hcomp, RingHom.comp_apply] at hP
      have hπ : π₁ P = 0 := hι_inj (by rw [hP, map_zero])
      let incl : MvPolynomial (Fin 1) K →+* MvPolynomial (Fin 2) K :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun _ => MvPolynomial.X 0)
      let I : Ideal (MvPolynomial (Fin 2) K) :=
        Ideal.span {MvPolynomial.X 1 - MvPolynomial.X 0}
      let q : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K ⧸ I :=
        Ideal.Quotient.mk I
      have hq : q.comp (incl.comp π₁) = q := by
        apply MvPolynomial.ringHom_ext
        · intro k; simp [incl, π₁]
        · intro i
          fin_cases i
          · simp [incl, π₁]
          · simp only [RingHom.comp_apply, π₁, incl, MvPolynomial.eval₂Hom_X']
            symm
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span rfl
      have hmem : P ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change q P = 0
        rw [← hq, RingHom.comp_apply, RingHom.comp_apply, hπ, map_zero, map_zero]
      rcases Ideal.mem_span_singleton.mp hmem with ⟨Q, hQ⟩
      exact ⟨Q, hQ⟩
    · rintro ⟨Q, rfl⟩
      simp only [OMA.S_mo_368875.doubledOriginMap, map_mul, map_sub,
        MvPolynomial.eval₂Hom_X', sub_self, zero_mul]

private lemma part3 (K : Type u) [CommRing K] [Nontrivial K] :
    (∀ P : MvPolynomial (Fin 4) K,
      OMA.S_mo_368875.blowupDiagMap K P = 0 ↔
      ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
        P = (MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
            (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) ∧
    (∀ P : MvPolynomial (Fin 4) K,
      OMA.S_mo_368875.blowupDiagMap K P = 0 ↔ OMA.S_mo_368875.closureQuotMap K P = 0) ∧
    Function.Surjective (OMA.S_mo_368875.closureQuotMap K) ∧
    (OMA.S_mo_368875.closureQuotMap K).comp (OMA.S_mo_368875.firstChartIncl K) =
      OMA.S_mo_368875.blowupProjMap K ∧
    (∃ (D : Type u) (_ : CommRing D) (q : D →+* K),
      Function.Surjective q ∧
      (∀ a b : D, q a = 0 → q b = 0 → a * b = 0) ∧
      ∃ α₀ α₁ : MvPolynomial (Fin 2) K →+* D,
        α₀.comp (OMA.S_mo_368875.blowupProjMap K) =
          α₁.comp (OMA.S_mo_368875.blowupProjMap K) ∧
        q.comp α₀ = q.comp α₁ ∧
        α₀ ≠ α₁) ∧
    (∃ ev : K → (MvPolynomial (Fin 2) K →+* K),
      Function.Injective ev ∧
      ∀ a : K, ev a (OMA.S_mo_368875.blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
               ev a (OMA.S_mo_368875.blowupProjMap K (MvPolynomial.X 1)) = 0) ∧
    (¬ ∃ φ : MvPolynomial (Fin 2) K →+* K,
      φ (OMA.S_mo_368875.blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
      φ (OMA.S_mo_368875.blowupProjMap K (MvPolynomial.X 1)) = 1) := by
  let ι : MvPolynomial (Fin 2) K →+* AddMonoidAlgebra K (ℤ × ℕ) :=
    MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
      (fun i => match i with
        | ⟨0, _⟩ => AddMonoidAlgebra.single ((1 : ℤ), (0 : ℕ)) (1 : K)
        | ⟨1, _⟩ => AddMonoidAlgebra.single ((0 : ℤ), (1 : ℕ)) (1 : K))
  have hι_mon : ∀ d : Fin 2 →₀ ℕ, ∀ c : K,
      ι (MvPolynomial.monomial d c) = AddMonoidAlgebra.single ((d 0 : ℤ), d 1) c := by
    intro d c
    have hmon : MvPolynomial.monomial d c =
        MvPolynomial.C c * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        mul_assoc]
    rw [hmon, map_mul, map_mul, map_pow, map_pow]
    simp [ι, AddMonoidAlgebra.singleZeroRingHom, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    ext d
    have h0 : (ι Q).coeff ((d 0 : ℤ), d 1) = 0 := by rw [hQ]; simp
    rw [MvPolynomial.as_sum Q, map_sum] at h0
    simp only [hι_mon, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h0
    rw [Finset.sum_eq_single d] at h0
    · simpa using h0
    · intro b _ hbne
      rw [if_neg]
      intro heq
      apply hbne
      have h0eq : b 0 = d 0 := Nat.cast_injective (congrArg Prod.fst heq)
      have h1eq : b 1 = d 1 := congrArg Prod.snd heq
      exact Finsupp.ext fun i => by fin_cases i <;> assumption
    · intro hd
      simp [MvPolynomial.notMem_support_iff.mp hd]
  have hcomp : OMA.S_mo_368875.blowupDiagMap K = ι.comp (OMA.S_mo_368875.closureQuotMap K) := by
    apply MvPolynomial.ringHom_ext
    · intro k; simp [OMA.S_mo_368875.blowupDiagMap, OMA.S_mo_368875.closureQuotMap, ι]
    · intro i
      fin_cases i <;>
        simp [OMA.S_mo_368875.blowupDiagMap, OMA.S_mo_368875.closureQuotMap, ι,
          AddMonoidAlgebra.single_mul_single]
  have hequiv : ∀ P : MvPolynomial (Fin 4) K,
      OMA.S_mo_368875.blowupDiagMap K P = 0 ↔ OMA.S_mo_368875.closureQuotMap K P = 0 := by
    intro P
    rw [hcomp, RingHom.comp_apply]
    constructor
    · intro h; exact hι_inj (by rw [h, map_zero])
    · intro h; rw [h, map_zero]
  let incl : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 4) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => match i with
        | ⟨0, _⟩ => MvPolynomial.X 0
        | ⟨1, _⟩ => MvPolynomial.X 3)
  refine ⟨?_, hequiv, ?_, ?_, ?_, ?_, ?_⟩
  · intro P
    rw [hequiv]
    constructor
    · intro hP
      let I : Ideal (MvPolynomial (Fin 4) K) :=
        Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0,
          MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3}
      let q : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K ⧸ I :=
        Ideal.Quotient.mk I
      have hq : q.comp (incl.comp (OMA.S_mo_368875.closureQuotMap K)) = q := by
        apply MvPolynomial.ringHom_ext
        · intro k; simp [incl, OMA.S_mo_368875.closureQuotMap]
        · intro i
          fin_cases i
          · simp [incl, OMA.S_mo_368875.closureQuotMap]
          · simp only [RingHom.comp_apply, OMA.S_mo_368875.closureQuotMap, incl,
              MvPolynomial.eval₂Hom_X', map_mul]
            symm
            rw [← sub_eq_zero, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          · simp only [RingHom.comp_apply, OMA.S_mo_368875.closureQuotMap, incl,
              MvPolynomial.eval₂Hom_X']
            symm
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span (Set.mem_insert _ _)
          · simp [incl, OMA.S_mo_368875.closureQuotMap]
      have hmem : P ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change q P = 0
        rw [← hq, RingHom.comp_apply, RingHom.comp_apply, hP, map_zero, map_zero]
      rcases Ideal.mem_span_pair.mp hmem with ⟨Q₁, Q₂, hQ⟩
      refine ⟨Q₁, Q₂, ?_⟩
      rw [← hQ, mul_comm Q₁, mul_comm Q₂]
    · rintro ⟨Q₁, Q₂, rfl⟩
      simp only [OMA.S_mo_368875.closureQuotMap, map_add, map_mul, map_sub,
        MvPolynomial.eval₂Hom_X']
      ring
  · intro Q
    refine ⟨incl Q, ?_⟩
    have hsec : (OMA.S_mo_368875.closureQuotMap K).comp incl = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro k; simp [incl, OMA.S_mo_368875.closureQuotMap]
      · intro i
        fin_cases i <;> simp [incl, OMA.S_mo_368875.closureQuotMap]
    exact DFunLike.congr_fun hsec Q
  · apply MvPolynomial.ringHom_ext
    · intro k; simp [OMA.S_mo_368875.closureQuotMap, OMA.S_mo_368875.firstChartIncl,
        OMA.S_mo_368875.blowupProjMap]
    · intro i
      fin_cases i <;>
        simp [OMA.S_mo_368875.closureQuotMap, OMA.S_mo_368875.firstChartIncl,
          OMA.S_mo_368875.blowupProjMap]
  · let q : TrivSqZeroExt K K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
    refine ⟨TrivSqZeroExt K K, inferInstance, q, ?_, ?_, ?_⟩
    · intro k
      exact ⟨TrivSqZeroExt.inl k, rfl⟩
    · intro a b ha hb
      have haf : a.fst = 0 := ha
      have hbf : b.fst = 0 := hb
      ext <;> simp [haf, hbf]
    · let α₀ : MvPolynomial (Fin 2) K →+* TrivSqZeroExt K K :=
        MvPolynomial.eval₂Hom (algebraMap K (TrivSqZeroExt K K)) (fun _ => 0)
      let α₁ : MvPolynomial (Fin 2) K →+* TrivSqZeroExt K K :=
        MvPolynomial.eval₂Hom (algebraMap K (TrivSqZeroExt K K))
          (fun i => match i with
            | ⟨0, _⟩ => 0
            | ⟨1, _⟩ => TrivSqZeroExt.inr 1)
      refine ⟨α₀, α₁, ?_, ?_, ?_⟩
      · apply MvPolynomial.ringHom_ext
        · intro k; simp [α₀, α₁, OMA.S_mo_368875.blowupProjMap]
        · intro i
          fin_cases i <;> simp [α₀, α₁, OMA.S_mo_368875.blowupProjMap]
      · apply MvPolynomial.ringHom_ext
        · intro k; simp [α₀, α₁, q]
        · intro i
          fin_cases i <;> simp [α₀, α₁, q]
      · intro hne
        have h1 := DFunLike.congr_fun hne (MvPolynomial.X 1)
        simp only [α₀, α₁, MvPolynomial.eval₂Hom_X'] at h1
        have h2 := congrArg TrivSqZeroExt.snd h1
        simp at h2
  · let ev : K → (MvPolynomial (Fin 2) K →+* K) := fun a =>
      MvPolynomial.eval₂Hom (RingHom.id K)
        (fun i => match i with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => a)
    refine ⟨ev, ?_, ?_⟩
    · intro a b hab
      have h := DFunLike.congr_fun hab (MvPolynomial.X 1)
      simpa [ev] using h
    · intro a
      simp [ev, OMA.S_mo_368875.blowupProjMap]
  · rintro ⟨φ, h0, h1⟩
    simp only [OMA.S_mo_368875.blowupProjMap, MvPolynomial.eval₂Hom_X', map_mul] at h0 h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1

end OMA.S_mo_368875_Proof

theorem OMA.solution : type_of% @OMA.S_mo_368875.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S ι _ U hopen hcover
    exact OMA.S_mo_368875_Proof.part1 U hopen hcover
  · intro K _ _
    exact OMA.S_mo_368875_Proof.part2 K
  · intro K _ _
    exact OMA.S_mo_368875_Proof.part3 K
