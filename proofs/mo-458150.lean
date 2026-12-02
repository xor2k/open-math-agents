import OMAStatements.S_mo_458150

namespace OMA

private lemma exists_pow_le_of_adicTopology_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I.adicTopology = J.adicTopology) : ∃ n : ℕ, J ^ n ≤ I := by
  have hI : (I : Set R) ∈ @nhds R I.adicTopology 0 := by
    rw [@Ideal.hasBasis_nhds_zero_adic R _ I |>.mem_iff]
    exact ⟨1, trivial, by simp⟩
  rw [h, @Ideal.hasBasis_nhds_zero_adic R _ J |>.mem_iff] at hI
  rcases hI with ⟨n, -, hn⟩
  exact ⟨n, hn⟩

private lemma X_pow_not_mem_span_p (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (PowerSeries.X : PowerSeries ℤ_[p]) ^ n ∉ Ideal.span {((p : ℕ) : PowerSeries ℤ_[p])} := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨f, hf⟩
  have hcoeff := congrArg (PowerSeries.coeff n) hf
  rw [PowerSeries.coeff_X_pow_self] at hcoeff
  have hnat : ((p : ℕ) : PowerSeries ℤ_[p]) * f = (p : ℕ) • f := by simp
  rw [hnat, map_nsmul] at hcoeff
  have hmap := congrArg PadicInt.toZMod hcoeff
  simp only [map_one, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hmap
  exact one_ne_zero hmap

private lemma p_pow_not_mem_span_X (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((p : ℕ) : PowerSeries ℤ_[p]) ^ m ∉ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨f, hf⟩
  have hconst := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) hf
  simp only [map_pow, map_natCast, map_mul, PowerSeries.constantCoeff_X, zero_mul] at hconst
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero m hp_ne hconst

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_458150.main := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases exists_pow_le_of_adicTopology_eq h with ⟨n, hn⟩
    have hX : (PowerSeries.X : PowerSeries ℤ_[p]) ∈
        Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])} :=
      Ideal.subset_span rfl
    exact X_pow_not_mem_span_p p n (hn (Ideal.pow_mem_pow hX n))
  · intro h
    rcases exists_pow_le_of_adicTopology_eq h with ⟨n, hn⟩
    have hX : (PowerSeries.X : PowerSeries ℤ_[p]) ∈
        Ideal.span {((p : ℕ) : PowerSeries ℤ_[p]), PowerSeries.X} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    exact X_pow_not_mem_span_p p n (hn (Ideal.pow_mem_pow hX n))
  · intro h
    rcases exists_pow_le_of_adicTopology_eq h with ⟨m, hm⟩
    have hp_mem : ((p : ℕ) : PowerSeries ℤ_[p]) ∈
        Ideal.span {((p : ℕ) : PowerSeries ℤ_[p]), PowerSeries.X} :=
      Ideal.subset_span (Set.mem_insert _ _)
    exact p_pow_not_mem_span_X p m (hm (Ideal.pow_mem_pow hp_mem m))
