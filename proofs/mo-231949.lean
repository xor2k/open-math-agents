import OMAStatements.S_mo_231949
import Mathlib

open scoped Pointwise

namespace OMA

private theorem exists_monic_multiple {R : Type*} [CommRing R] (f : PowerSeries R)
    [Module.Finite R (PowerSeries R ⧸ Ideal.span {f})] :
    ∃ p : Polynomial R, p.Monic ∧ f ∣ (p : PowerSeries R) := by
  let I : Ideal (PowerSeries R) := Ideal.span {f}
  let q := Ideal.Quotient.mk I
  obtain ⟨p, hp, heval⟩ := IsIntegral.of_finite R (q PowerSeries.X)
  refine ⟨p, hp, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  change q (p : PowerSeries R) = 0
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂]
  exact heval

private theorem exists_multiplier_at {R : Type*} [CommRing R] (f : PowerSeries R)
    [Module.Finite R (PowerSeries R ⧸ Ideal.span {f})]
    (m : Ideal R) [m.IsMaximal] (p₀ : Polynomial R) (hp₀ : p₀.Monic)
    (hf₀ : f ∣ (p₀ : PowerSeries R)) :
    ∃ (g : PowerSeries R) (p : Polynomial R),
      (p : PowerSeries R) = f * g ∧ PowerSeries.constantCoeff g ∉ m := by
  classical
  let I : Ideal (PowerSeries R) := Ideal.span {f}
  let A := PowerSeries R ⧸ I
  let : CommRing A := inferInstanceAs (CommRing (PowerSeries R ⧸ I))
  let q : PowerSeries R →ₐ[R] A := Ideal.Quotient.mkₐ R I
  let J : Ideal A := m.map (algebraMap R A)
  let q' : PowerSeries R →+* A ⧸ J := (Ideal.Quotient.mk J).comp q.toRingHom
  let ρ := Ideal.Quotient.mk m
  let F := PowerSeries.map ρ
  have hfF : F f ≠ 0 := by
    intro hz
    obtain ⟨g, hg⟩ := hf₀
    have h : F (p₀ : PowerSeries R) = 0 := by simp [hg, hz]
    have hcoeff := congrArg (PowerSeries.coeff p₀.natDegree) h
    change PowerSeries.coeff p₀.natDegree (PowerSeries.map ρ ↑p₀) = _ at hcoeff
    simp [PowerSeries.coeff_map, Polynomial.coeff_natDegree, hp₀.leadingCoeff] at hcoeff
  have hex : ∃ n, PowerSeries.coeff n f ∉ m := by
    by_contra! h
    apply hfF
    ext n
    simpa [F, PowerSeries.coeff_map] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr (h n) : ρ (PowerSeries.coeff n f) = 0)
  -- Below d the coefficients vanish modulo m, and the shifted tail is a unit modulo mA.
  let d := Nat.find hex
  have hd : PowerSeries.coeff d f ∉ m := Nat.find_spec hex
  have hlt : ∀ i < d, PowerSeries.coeff i f ∈ m := by
    intro i hi
    by_contra h
    exact (Nat.not_lt_of_ge (Nat.find_min' hex h)) hi
  let tail (t : PowerSeries R) := PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + d) t)
  have hsplit (t : PowerSeries R) :
      t = PowerSeries.X ^ d * tail t + (PowerSeries.trunc d t : PowerSeries R) :=
    PowerSeries.eq_X_pow_mul_shift_add_trunc d t
  have hC (a : R) (ha : a ∈ m) : q' (PowerSeries.C a) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change q (PowerSeries.C a) ∈ J
    have heq : PowerSeries.C a = algebraMap R (PowerSeries R) a := by
      simp
    rw [heq, AlgHom.commutes]
    exact Ideal.mem_map_of_mem _ ha
  have htrunc : q' (PowerSeries.trunc d f : PowerSeries R) = 0 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.trunc_apply,
      Nat.Ico_zero_eq_range, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow, map_mul, hC _ (hlt i (Finset.mem_range.mp hi)),
      zero_mul]
  have htail0 : PowerSeries.constantCoeff (tail f) = PowerSeries.coeff d f := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [tail]
  have htailUnit : IsUnit (q' (tail f)) := by
    obtain ⟨a, b, hb, hab⟩ := Ideal.IsMaximal.exists_inv (I := m) inferInstance hd
    have hu : IsUnit (PowerSeries.C a * tail f + PowerSeries.C b) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_C, htail0, hab]
      exact isUnit_one
    have hu' := hu.map q'
    rw [map_add, map_mul, hC _ hb, add_zero] at hu'
    exact isUnit_of_mul_isUnit_right hu'
  have hXd : q' (PowerSeries.X ^ d) = 0 := by
    have hf : q' f = 0 := by
      change Ideal.Quotient.mk J (Ideal.Quotient.mk I f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]
    rw [hsplit f, map_add, htrunc, add_zero, map_mul] at hf
    exact htailUnit.mul_left_eq_zero.mp hf
  let T : PowerSeries R →ₗ[R] A :=
    q.toLinearMap.comp ((Polynomial.coeToPowerSeries.algHom R).toLinearMap.comp
      (PowerSeries.trunc d))
  have hT (t : PowerSeries R) : T t = q (PowerSeries.trunc d t : PowerSeries R) := by
    simp [T, Polynomial.coeToPowerSeries.algHom_apply]
  have hgen : (⊤ : Submodule R A) ≤ T.range ⊔ m • ⊤ := by
    intro x _
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    refine Submodule.mem_sup.mpr ⟨T t, ⟨t, rfl⟩, q (PowerSeries.X ^ d * tail t), ?_, ?_⟩
    · rw [Ideal.smul_top_eq_map]
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q' (PowerSeries.X ^ d * tail t) = 0
      rw [map_mul, hXd, zero_mul]
    · change T t + q (PowerSeries.X ^ d * tail t) = q t
      rw [hT, add_comm, ← map_add, ← hsplit]
  -- Nakayama's determinant argument turns the spanning result modulo m into a relation over R.
  obtain ⟨s, hs, hsL⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := R) (M := A)) le_rfl hgen
  have hs' : s ∉ m := by
    intro h
    exact Ideal.one_notMem m (by simpa using m.sub_mem h hs)
  obtain ⟨t, ht⟩ := hsL (Submodule.smul_mem_pointwise_smul
    (q (PowerSeries.X ^ d)) s (⊤ : Submodule R A) Submodule.mem_top)
  let p := Polynomial.monomial d s - PowerSeries.trunc d t
  have hp : q (p : PowerSeries R) = 0 := by
    rw [hT] at ht
    dsimp only [p]
    rw [Polynomial.coe_sub, map_sub, Polynomial.coe_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow, map_mul, ht, Algebra.smul_def]
    have hCs : q (PowerSeries.C s) = algebraMap R A s := by
      exact q.commutes s
    rw [hCs, sub_self]
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  refine ⟨g, p, hg, ?_⟩
  intro hg0
  have hFtrunc : F (PowerSeries.trunc d f : PowerSeries R) = 0 := by
    ext i
    change PowerSeries.coeff i (PowerSeries.map ρ ↑(PowerSeries.trunc d f)) = _
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hi
    · simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr (hlt i hi) :
        ρ (PowerSeries.coeff i f) = 0)
    · simp
  have hFsplit : F f = PowerSeries.X ^ d * F (tail f) := by
    conv_lhs => rw [hsplit f, map_add, hFtrunc, add_zero, map_mul, map_pow]
    simp [F]
  have hcoeff := congrArg (PowerSeries.coeff d) (congrArg F hg)
  rw [map_mul, hFsplit, mul_assoc] at hcoeff
  have hshift (v : PowerSeries (R ⧸ m)) :
      PowerSeries.coeff d (PowerSeries.X ^ d * v) = PowerSeries.constantCoeff v := by
    simpa only [Nat.zero_add, PowerSeries.coeff_zero_eq_constantCoeff] using
      PowerSeries.coeff_X_pow_mul v d 0
  rw [hshift] at hcoeff
  have hFg : PowerSeries.constantCoeff (F g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 0 (PowerSeries.map ρ g) = 0
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hg0
  apply hs'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [F, p, PowerSeries.coeff_map, PowerSeries.coeff_trunc, hFg] using hcoeff

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_231949.main := by
  intro R _ f hfinite _
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨1, Polynomial.monic_one, congrArg (fun t : PowerSeries R ↦ Ideal.span {t})
      (Subsingleton.elim _ _)⟩
  obtain ⟨p₀, hp₀, hf₀⟩ := exists_monic_multiple f
  -- Take the ideal of constant coefficients of multipliers that turn f into a polynomial.
  let K : Ideal R :=
    { carrier := {a | ∃ (g : PowerSeries R) (p : Polynomial R),
        (p : PowerSeries R) = f * g ∧ PowerSeries.constantCoeff g = a}
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨g, p, hp, hg⟩ ⟨h, q, hq, hh⟩
        exact ⟨g + h, p + q, by simp [hp, hq, mul_add], by simp [hg, hh]⟩
      smul_mem' := by
        rintro a b ⟨g, p, hp, hg⟩
        refine ⟨PowerSeries.C a * g, Polynomial.C a * p, ?_, ?_⟩
        · simp [hp, mul_left_comm]
        · simp [hg, smul_eq_mul] }
  have hK : K = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hKm⟩ := Ideal.exists_le_maximal K h
    obtain ⟨g, p, hp, hg⟩ := exists_multiplier_at f m p₀ hp₀ hf₀
    exact hg (hKm (show PowerSeries.constantCoeff g ∈ K from ⟨g, p, hp, rfl⟩))
  obtain ⟨g, p, hp, hg⟩ : 1 ∈ K := hK ▸ Submodule.mem_top
  obtain ⟨g₀, hg₀⟩ := hf₀
  -- Add a shifted monic multiple to make the polynomial monic while preserving the multiplier at 0.
  let n := p.natDegree + 1
  let q : Polynomial R := Polynomial.X ^ n * p₀
  have hq : q.Monic := (Polynomial.monic_X_pow n).mul hp₀
  have hdeg : p.degree < q.degree := by
    calc
      p.degree ≤ (p.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ < (q.natDegree : WithBot ℕ) := by
        have hNat : p.natDegree < q.natDegree := by
          change p.natDegree < (Polynomial.X ^ n * p₀).natDegree
          rw [(Polynomial.monic_X_pow n).natDegree_mul hp₀, Polynomial.natDegree_X_pow]
          dsimp [n]
          omega
        exact_mod_cast hNat
      _ = q.degree := (Polynomial.degree_eq_natDegree hq.ne_zero).symm
  let u := g + PowerSeries.X ^ n * g₀
  have hu : IsUnit u := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [u, hg, n, pow_succ]
  refine ⟨p + q, hq.add_of_right hdeg, ?_⟩
  have heq : ((p + q : Polynomial R) : PowerSeries R) = f * u := by
    simp [q, u, hp, hg₀, mul_add, mul_left_comm]
  rw [heq]
  apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
  · exact hu.dvd_mul_right.mp dvd_rfl
  · exact dvd_mul_right f u
