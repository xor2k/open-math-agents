import OMAStatements.S_mo_322164

open OMA.S_mo_322164

theorem OMA.solution : type_of% @OMA.S_mo_322164.main := by
  classical
  intro K _ x
  constructor
  · intro maximal
    have : x.p.IsPrime := x.isPrime
    let L := LocalSubring.ofPrime x.R x.p
    have hRL : x.R ≤ L.toSubring := LocalSubring.le_ofPrime x.R x.p
    obtain ⟨A, hA⟩ := L.exists_le_valuationSubring
    obtain ⟨hLA, hlocal⟩ := LocalSubring.le_def.mp hA
    have : IsLocalHom (Subring.inclusion hLA) := hlocal
    let y : Pair K :=
      ⟨A.toSubring, IsLocalRing.maximalIdeal A, inferInstance⟩
    have hxy : x.R ≤ y.R := hRL.trans hLA
    have hcontract : y.p.comap (Subring.inclusion hxy) = x.p := by
      ext r
      change Subring.inclusion hxy r ∈ IsLocalRing.maximalIdeal A ↔ r ∈ x.p
      have hloc := IsLocalization.AtPrime.to_map_mem_maximal_iff
        (↥L.toSubring) x.p r
      change Subring.inclusion hRL r ∈ IsLocalRing.maximalIdeal (↥L.toSubring) ↔
        r ∈ x.p at hloc
      rw [← hloc]
      change (¬ IsUnit (Subring.inclusion hLA (Subring.inclusion hRL r))) ↔
        ¬ IsUnit (Subring.inclusion hRL r)
      exact not_congr (isUnit_map_iff (Subring.inclusion hLA) _)
    obtain ⟨hyx, _⟩ := maximal y ⟨hxy, hcontract⟩
    refine ⟨A, le_antisymm hyx hxy, ?_⟩
    intro r
    rw [← hcontract]
    exact (ValuationSubring.coe_mem_nonunits_iff
      (a := Subring.inclusion hxy r)).symm
  · rintro ⟨A, hring, hp⟩ y ⟨hxy, hcontract⟩
    have hyx : y.R ≤ x.R := by
      intro a ha
      by_contra hn
      have hnA : a ∉ A := by
        change a ∉ A.toSubring
        rwa [hring]
      have hiA : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hnA
      have hiR : a⁻¹ ∈ x.R := hring ▸ hiA
      let r : x.R := ⟨a⁻¹, hiR⟩
      have hr : r ∈ x.p := (hp r).2 <|
        (A.mem_nonunits_iff_or).2 (Or.inr (by
          change (a⁻¹)⁻¹ ∉ A
          simpa only [inv_inv] using hnA))
      have hrq : Subring.inclusion hxy r ∈ y.p := by
        change r ∈ y.p.comap (Subring.inclusion hxy)
        rwa [hcontract]
      have hne : a ≠ 0 := fun h => hn (h ▸ x.R.zero_mem)
      have hone : (⟨a, ha⟩ : y.R) * Subring.inclusion hxy r = 1 := by
        apply Subtype.ext
        exact mul_inv_cancel₀ hne
      have hOneMem : (1 : y.R) ∈ y.p :=
        hone ▸ y.p.mul_mem_left (⟨a, ha⟩ : y.R) hrq
      apply y.isPrime.ne_top
      apply top_unique
      intro z _
      simpa only [mul_one] using y.p.mul_mem_left z hOneMem
    refine ⟨hyx, ?_⟩
    ext r
    have h := SetLike.ext_iff.mp hcontract (Subring.inclusion hyx r)
    exact h.symm
