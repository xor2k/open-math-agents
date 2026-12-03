import OMAStatements.S_mo_423012
open OMA.S_mo_423012
open AlgebraicGeometry CategoryTheory
open scoped Polynomial

universe u

namespace OMA.Mo423012

private abbrev R := MvPolynomial (ULift.{u} ℕ) ℚ

private noncomputable def a (i : ℕ) : R.{u} := MvPolynomial.X (ULift.up i)

private noncomputable def cut (n : ℕ) : R.{u} →+* R.{u} :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i.down < n then 0 else MvPolynomial.X i)

private lemma cut_a (n i : ℕ) : cut.{u} n (a i) = if i < n then 0 else a i := by
  simp [cut, a, MvPolynomial.eval₂Hom]

private noncomputable def p (n : ℕ) : PrimeSpectrum R.{u} :=
  ⟨RingHom.ker (cut n), RingHom.ker_isPrime _⟩

private lemma a_mem_p (n i : ℕ) : a.{u} i ∈ (p n).asIdeal ↔ i < n := by
  change cut n (a i) = 0 ↔ _
  rw [cut_a]
  split <;> simp_all [a, MvPolynomial.X_ne_zero]

private lemma p_mono : Monotone (p.{u}) := by
  intro m n hmn
  have hc : (cut.{u} n).comp (cut m) = cut n := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [cut]
    · intro i
      obtain ⟨i⟩ := i
      change cut n (cut m (a i)) = cut n (a i)
      rw [cut_a m]
      split
      · rw [map_zero, cut_a, if_pos (by omega)]
      · rfl
  intro r hr
  change cut.{u} m r = 0 at hr
  change cut.{u} n r = 0
  rw [← hc, RingHom.comp_apply, hr, map_zero]

private noncomputable def P (n : ℕ) : R.{u}[X] :=
  ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (k : R.{u}))

private noncomputable def g (n : ℕ) : R.{u}[X] →+* R.{u} :=
  (cut n).comp (Polynomial.evalRingHom (n : R.{u}))

private lemma g_P (n m : ℕ) :
    g.{u} n (P m) = ∏ k ∈ Finset.range m, ((n : R.{u}) - (k : R.{u})) := by
  simp [P, g, Polynomial.evalRingHom]

private noncomputable def z (n : ℕ) : PrimeSpectrum R.{u}[X] :=
  ⟨RingHom.ker (g n), RingHom.ker_isPrime _⟩

private noncomputable def Z : Set (PrimeSpectrum R.{u}[X]) :=
  PrimeSpectrum.zeroLocus (Set.range fun i : ℕ => Polynomial.C (a i) * P (i + 1))

private noncomputable def U : Set (PrimeSpectrum R.{u}[X]) :=
  ⋃ i : ℕ, ⋃ (_ : Even i), (PrimeSpectrum.basicOpen (Polynomial.C (a i) * P i) : Set _)

private lemma z_mem_Z (n : ℕ) : z.{u} n ∈ Z := by
  rw [Z, PrimeSpectrum.mem_zeroLocus]
  rintro _ ⟨i, rfl⟩
  change g n (Polynomial.C (a i) * P (i + 1)) = 0
  rw [map_mul]
  by_cases h : i < n
  · have hga : g.{u} n (Polynomial.C (a i)) = 0 := by
      simp [g, Polynomial.evalRingHom, cut_a, h]
    rw [hga, zero_mul]
  · have hp : g.{u} n (P (i + 1)) = 0 := by
      rw [g_P]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega) : n ∈ Finset.range (i + 1))
        (sub_self _)
    rw [hp, mul_zero]

private lemma z_mem_U (n : ℕ) (hn : Even n) : z.{u} n ∈ U := by
  apply Set.mem_iUnion.mpr
  refine ⟨n, Set.mem_iUnion.mpr ⟨hn, ?_⟩⟩
  change z n ∈ PrimeSpectrum.basicOpen (Polynomial.C (a n) * P n)
  rw [PrimeSpectrum.mem_basicOpen]
  change g n (Polynomial.C (a n) * P n) ≠ 0
  rw [map_mul, g_P]
  apply mul_ne_zero
  · change cut n (Polynomial.eval (n : R.{u}) (Polynomial.C (a n))) ≠ 0
    rw [Polynomial.eval_C, cut_a, if_neg (Nat.lt_irrefl n)]
    exact MvPolynomial.X_ne_zero _
  · apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hkn := Finset.mem_range.mp hk
    apply sub_ne_zero.mpr
    exact fun h => (Nat.ne_of_gt hkn) (Nat.cast_injective h)

private noncomputable abbrev f : Spec (CommRingCat.of R.{u}[X]) ⟶ Spec (CommRingCat.of R.{u}) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : R.{u} →+* R.{u}[X]))

private lemma f_z (n : ℕ) : f.{u} (z n) = p n := by
  apply PrimeSpectrum.ext
  ext r
  change g n (Polynomial.C r) = 0 ↔ cut n r = 0
  simp [g, Polynomial.evalRingHom]

private lemma image_iff (n : ℕ) :
    p.{u} n ∈ (f.{u} '' (Z ∩ U)) ↔ Even n := by
  constructor
  · rintro ⟨q, ⟨hqZ, hqU⟩, hq⟩
    change PrimeSpectrum.comap (Polynomial.C : R.{u} →+* R.{u}[X]) q = p n at hq
    have hc (i : ℕ) : Polynomial.C (a i) ∈ q.asIdeal ↔ i < n := by
      change a i ∈ (PrimeSpectrum.comap Polynomial.C q).asIdeal ↔ _
      rw [hq, a_mem_p]
    change q ∈ U at hqU
    rcases Set.mem_iUnion.mp hqU with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨he, hi⟩
    have hnmem := (PrimeSpectrum.mem_basicOpen _ _).mp hi
    have hle : n ≤ i := by
      by_contra! h
      exact hnmem (q.isPrime.mul_mem_iff_mem_or_mem.mpr (Or.inl ((hc i).mpr h)))
    have hge : i ≤ n := by
      by_contra! h
      have hz := (PrimeSpectrum.mem_zeroLocus q _).mp hqZ
        (Set.mem_range_self n)
      have hp : P (n + 1) ∈ q.asIdeal :=
        ((q.isPrime.mul_mem_iff_mem_or_mem.mp hz).resolve_left ((hc n).not.mpr (Nat.lt_irrefl n)))
      have hd : P (n + 1) ∣ P i :=
        Finset.prod_dvd_prod_of_subset (Finset.range (n + 1)) (Finset.range i) _
          (by
            intro k hk
            exact Finset.mem_range.mpr (by
              have hk' := Finset.mem_range.mp hk
              omega))
      obtain ⟨b, hb⟩ := hd
      exact hnmem (q.isPrime.mul_mem_iff_mem_or_mem.mpr (Or.inr (by
        rw [hb]
        exact q.isPrime.mul_mem_iff_mem_or_mem.mpr (Or.inl hp))))
    rwa [Nat.le_antisymm hge hle] at he
  · intro hn
    exact ⟨z n, ⟨z_mem_Z n, z_mem_U n hn⟩, f_z n⟩

private lemma f_ft : LocallyOfFiniteType f.{u} := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (Q := @RingHom.FiniteType)).2
  change RingHom.FiniteType (Polynomial.C : R.{u} →+* R.{u}[X])
  change (algebraMap R.{u} R.{u}[X]).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

private lemma input_lc : IsLocallyClosed (Z.{u} ∩ U) := by
  apply (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
  exact (isOpen_iUnion fun i => isOpen_iUnion fun _ => (PrimeSpectrum.basicOpen _).isOpen).isLocallyClosed

private lemma not_output_lc : ¬ IsFiniteUnionOfLocallyClosed (f.{u} '' (Z ∩ U)) := by
  classical
  rintro ⟨S, hS, hloc, heq⟩
  let T (s : Set (PrimeSpectrum R.{u})) : Set ℕ := {n | p (2 * n) ∈ s}
  have hs (s : Set (PrimeSpectrum R.{u})) (hsS : s ∈ S) : (T s).Finite := by
    apply Set.Subsingleton.finite
    intro m hm n hn
    by_contra hmn
    have convex (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k)
        (hi : p i ∈ s) (hk : p k ∈ s) : p j ∈ s := by
      obtain ⟨V, F, hV, hF, hs⟩ := hloc s hsS
      rw [hs] at hi hk ⊢
      exact ⟨((PrimeSpectrum.le_iff_specializes _ _).mp (p_mono hjk)).mem_open hV hk.1,
        ((PrimeSpectrum.le_iff_specializes _ _).mp (p_mono hij)).mem_closed hF hi.2⟩
    have reject (j : ℕ) (hj : p (2 * j + 1) ∈ s) : False := by
      have hh : p (2 * j + 1) ∈ f '' (Z ∩ U) := by
        rw [heq]
        exact Set.mem_sUnion_of_mem hj hsS
      obtain ⟨k, hk⟩ := (image_iff _).mp hh
      omega
    rcases lt_or_gt_of_ne hmn with h | h
    · exact reject m (convex (2 * m) (2 * m + 1) (2 * n) (by omega) (by omega) hm hn)
    · exact reject n (convex (2 * n) (2 * n + 1) (2 * m) (by omega) (by omega) hn hm)
  have hall : (⋃ s ∈ S, T s) = (Set.univ : Set ℕ) := by
    apply Set.eq_univ_of_forall
    intro n
    have hn : p (2 * n) ∈ f '' (Z ∩ U) := (image_iff _).mpr ⟨n, by omega⟩
    rw [heq] at hn
    obtain ⟨s, hsS, hns⟩ := Set.mem_sUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hsS, hns⟩⟩
  have hf := hS.biUnion hs
  rw [hall] at hf
  exact Set.infinite_univ hf

end OMA.Mo423012

open OMA.Mo423012 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423012.main) := by
  intro h
  apply not_output_lc
  apply h _ _ f f_ft (by infer_instance) (Z ∩ U)
  change IsFiniteUnionOfLocallyClosed (Z ∩ U)
  refine ⟨{Z ∩ U}, Set.finite_singleton _, ?_, by simp⟩
  intro s hs
  rw [Set.mem_singleton_iff.mp hs]
  exact input_lc
