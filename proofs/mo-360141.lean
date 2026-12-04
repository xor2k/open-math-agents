import OMAStatements.S_mo_360141

open OMA.S_mo_360141
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_360141.main := by
  intro R _ _ P f hzero hmap
  let φ := Polynomial.mapRingHom (algebraMap R (FractionRing R))
  let S := Submonoid.map (C : R →+* Polynomial R) (nonZeroDivisors R)
  letI : Algebra (Polynomial R) (Polynomial (FractionRing R)) :=
    Polynomial.algebra R (FractionRing R)
  letI : IsLocalization S (Polynomial (FractionRing R)) :=
    Polynomial.isLocalization (nonZeroDivisors R) (FractionRing R)
  have hsat (I : Ideal (Polynomial R)) (g : Polynomial R) :
      φ g ∈ Ideal.map φ I ↔ ∃ a : R, a ≠ 0 ∧ C a * g ∈ I := by
    have hloc : φ g ∈ Ideal.map φ I ↔ ∃ m ∈ S, m * g ∈ I :=
      IsLocalization.algebraMap_mem_map_algebraMap_iff S (Polynomial (FractionRing R)) I g
    rw [hloc]
    constructor
    · rintro ⟨m, hm, hmg⟩
      change m ∈ Submonoid.map (C : R →+* Polynomial R) (nonZeroDivisors R) at hm
      rcases Submonoid.mem_map.mp hm with ⟨a, ha, rfl⟩
      exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha, hmg⟩
    · rintro ⟨a, ha, hag⟩
      exact ⟨C a, Submonoid.mem_map_of_mem C (mem_nonZeroDivisors_of_ne_zero ha), hag⟩
  have hspan : Ideal.map φ (Ideal.span {f}) = Ideal.span {φ f} := by
    rw [Ideal.map_span, Set.image_singleton]
  change Ideal.map φ P = Ideal.span {φ f} at hmap
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [← hsat P g, ← hsat (Ideal.span {f}) g, hmap, hspan]
  · apply (hsat P f).mp
    rw [hmap]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro hprime
    change P = Ideal.comap φ (Ideal.span {φ f})
    apply le_antisymm
    · exact Ideal.le_comap_of_map_le (le_of_eq hmap)
    · intro g hg
      change φ g ∈ Ideal.span {φ f} at hg
      rw [← hmap] at hg
      obtain ⟨a, ha, hag⟩ := (hsat P g).mp hg
      refine (hprime.mem_or_mem hag).resolve_left ?_
      intro hCa
      have haP : a ∈ Ideal.comap (C : R →+* Polynomial R) P := hCa
      rw [hzero] at haP
      exact ha (by simpa using haP)
