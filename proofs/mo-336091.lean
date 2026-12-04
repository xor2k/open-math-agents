import OMAStatements.S_mo_336091
open OMA.S_mo_336091
open CategoryTheory AlgebraicGeometry

universe u

abbrev mo336091_Z := CommRingCat.of (ULift.{u} ℤ)
abbrev mo336091_Q := CommRingCat.of (ULift.{u} ℚ)

def mo336091_cast : ULift.{u} ℤ →+* ULift.{u} ℚ :=
  (Int.castRingHom (ULift.{u} ℚ)).comp ULift.ringEquiv.toRingHom

abbrev mo336091_q : PrimeSpectrum (ULift.{u} ℚ) := ⊥

lemma mo336091_local {Y : Scheme} {R : CommRingCat}
    (j : Spec mo336091_Q.{u} ⟶ Y)
    (g : Y ⟶ Spec mo336091_Z.{u})
    (e : Spec R ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion e]
    (he : j mo336091_q ∈ Set.range e) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ z : Spec R, e z ∈ closure {j mo336091_q} →
      e z ≠ j mo336091_q → (n : ULift.{u} ℤ) ∈ (g (e z)).asIdeal := by
  classical
  have hj : Set.range j = {j mo336091_q} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [Subsingleton.elim x mo336091_q]
      exact Set.mem_singleton _
    · rintro (rfl : y = j mo336091_q)
      exact ⟨mo336091_q, rfl⟩
  have hsub : Set.range j ⊆ Set.range e := by
    rw [hj]
    exact Set.singleton_subset_iff.mpr he
  let l := IsOpenImmersion.lift e j hsub
  have hl : l ≫ e = j := IsOpenImmersion.lift_fac e j hsub
  obtain ⟨b, hb⟩ := Spec.map_surjective (e ≫ g)
  obtain ⟨c, hc⟩ := Spec.map_surjective l
  let q := l mo336091_q
  have hq : e q = j mo336091_q := by
    exact congrArg (fun (m : Spec mo336091_Q.{u} ⟶ Y) => m mo336091_q) hl
  have ho : IsOpen (e ⁻¹' ({j mo336091_q} : Set Y)) := by
    apply e.continuous.isOpen_preimage
    rw [← hj]
    exact j.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨a, rfl⟩, ha, ha'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show q ∈ e ⁻¹' ({j mo336091_q} : Set Y) from hq) ho
  have hqideal (r : R) : r ∈ q.asIdeal ↔ (c.hom r).down = 0 := by
    change r ∈ (l mo336091_q).asIdeal ↔ _
    rw [← hc]
    change c.hom r ∈ (⊥ : Ideal (ULift.{u} ℚ)) ↔ _
    rw [Ideal.mem_bot]
    exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext _ _ h⟩
  let v : ℚ := (c.hom a).down
  have hv : v ≠ 0 := fun hv => (PrimeSpectrum.mem_basicOpen a q).mp ha ((hqideal a).mpr hv)
  let n : ℤ := v.num
  have hn : n ≠ 0 := Rat.num_ne_zero.mpr hv
  have hrel : (v.den : R) * a - b.hom (n : ULift.{u} ℤ) ∈ q.asIdeal := by
    apply (hqideal _).mpr
    change ULift.ringEquiv.toRingHom (c.hom ((v.den : R) * a - b.hom (n : ULift.{u} ℤ))) = 0
    simp only [map_sub, map_mul, map_natCast, map_intCast, sub_eq_zero]
    change (v.den : ℚ) * v = (v.num : ℚ)
    calc
      (v.den : ℚ) * v = v * (v.den : ℚ) := mul_comm _ _
      _ = ((v.num : ℚ) / (v.den : ℚ)) * (v.den : ℚ) :=
        congrArg (fun r : ℚ => r * (v.den : ℚ)) (Rat.num_div_den v).symm
      _ = (v.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr v.den_nz)
  refine ⟨n, hn, fun z hz hne => ?_⟩
  have hz' : z ∈ closure {q} := by
    rw [e.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton, hq]
    exact hz
  have hle : q.asIdeal ≤ z.asIdeal := by
    let q' : PrimeSpectrum R := q
    let z' : PrimeSpectrum R := z
    have hz'' : z' ∈ closure {q'} := hz'
    rw [PrimeSpectrum.closure_singleton] at hz''
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp hz''
  have haz : a ∈ z.asIdeal := by
    by_contra haZ
    exact hne (ha' ((PrimeSpectrum.mem_basicOpen a z).mpr haZ))
  have hzrel := hle hrel
  have hbz : b.hom (n : ULift.{u} ℤ) ∈ z.asIdeal := by
    have hm := z.asIdeal.mul_mem_left (v.den : R) haz
    have hs := z.asIdeal.sub_mem hm hzrel
    simpa using hs
  change (n : ULift.{u} ℤ) ∈ ((e ≫ g) z).asIdeal
  rw [← hb]
  exact hbz

lemma mo336091_prime (n : ℤ) (hn : n ≠ 0) :
    ∃ p : PrimeSpectrum ℤ, p.asIdeal ≠ ⊥ ∧ n ∉ p.asIdeal := by
  obtain ⟨a, ha, hap⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  have ha0 : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hap.ne_zero
  have hp : (Ideal.span ({(a : ℤ)} : Set ℤ)).IsPrime := by
    apply (Ideal.span_singleton_prime ha0).mpr
    simpa [Int.prime_iff_natAbs_prime] using hap
  let p : PrimeSpectrum ℤ := ⟨_, hp⟩
  refine ⟨p, ?_, ?_⟩
  · intro h
    apply ha0
    apply Ideal.mem_bot.mp
    rw [← h]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro h
    have hd : (a : ℤ) ∣ n := Ideal.mem_span_singleton.mp h
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
    omega

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336091.main) := by
  classical
  intro H
  let f := Spec.map (CommRingCat.ofHom mo336091_cast.{u_1})
  obtain ⟨Y, g, j, h, _, hclosed, hopen, _⟩ :=
    H _ _ f inferInstance inferInstance inferInstance inferInstance
  let _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  let y : Y := j mo336091_q
  let C : Set Y := closure {y}
  let A := Y.affineOpenCover
  let I := {i : A.I₀ // y ∈ Set.range (A.f i)}
  let U (i : I) := Set.range (A.f i.1)
  have hU (i : I) : IsOpen (U i) := (A.f i.1).isOpenEmbedding.isOpen_range
  have hcover : C ⊆ ⋃ i, U i := by
    intro x hx
    let i := A.idx x
    have hxi : x ∈ Set.range (A.f i) := A.covers x
    obtain ⟨w, hw, hwy⟩ := mem_closure_iff.mp hx _ (A.f i).isOpenEmbedding.isOpen_range hxi
    have hyi : y ∈ Set.range (A.f i) := (Set.mem_singleton_iff.mp hwy) ▸ hw
    exact Set.mem_iUnion.mpr ⟨⟨i, hyi⟩, hxi⟩
  have hC : IsCompact C := isClosed_closure.isCompact
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU hcover
  have hlocal (i : I) :
      ∃ n : ℤ, n ≠ 0 ∧ ∀ z : Spec (A.X i.1), A.f i.1 z ∈ C →
        A.f i.1 z ≠ y → (n : ULift.{u_1} ℤ) ∈ (g (A.f i.1 z)).asIdeal :=
    mo336091_local j g (A.f i.1) i.2
  choose n hn hzn using hlocal
  let N := ∏ i ∈ s, n i
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hgy : (g y).asIdeal = ⊥ := by
    have hh : g y = f mo336091_q := congrArg
      (fun (m : Spec mo336091_Q.{u_1} ⟶ Spec mo336091_Z.{u_1}) => m mo336091_q) h
    rw [hh]
    ext a
    change mo336091_cast a ∈ (⊥ : Ideal (ULift ℚ)) ↔ a ∈ (⊥ : Ideal (ULift ℤ))
    rw [Ideal.mem_bot, Ideal.mem_bot]
    constructor
    · intro ha
      apply ULift.ext
      exact Int.cast_eq_zero.mp (congrArg ULift.down ha)
    · intro ha
      rw [ha, map_zero]
  have hsurj : g '' C = Set.univ := by
    have hh : closure {g y} ⊆ g '' C := by
      apply closure_minimal _ (g.isClosedMap C isClosed_closure)
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact ⟨y, subset_closure (Set.mem_singleton _), rfl⟩
    let t : PrimeSpectrum (ULift.{u_1} ℤ) := g y
    have hh' : closure {t} ⊆ (show Set (PrimeSpectrum (ULift.{u_1} ℤ)) from g '' C) := hh
    have ht : t.asIdeal = ⊥ := hgy
    rw [PrimeSpectrum.closure_singleton, ht, PrimeSpectrum.zeroLocus_bot] at hh'
    exact Set.Subset.antisymm (Set.subset_univ _) hh'
  obtain ⟨p₀, hp₀, hpN₀⟩ := mo336091_prime N hN
  let p := PrimeSpectrum.comap (ULift.ringEquiv.toRingHom : ULift ℤ →+* ℤ) p₀
  have hp : p.asIdeal ≠ ⊥ := by
    intro he
    apply hp₀
    ext a
    change a ∈ p₀.asIdeal ↔ a ∈ (⊥ : Ideal ℤ)
    have ha : ULift.up a ∈ p.asIdeal ↔ a ∈ p₀.asIdeal := Iff.rfl
    rw [he, Ideal.mem_bot] at ha
    rw [Ideal.mem_bot, ← ha]
    exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext _ _ h⟩
  have hpN : (N : ULift ℤ) ∉ p.asIdeal := hpN₀
  have hm : (show ↥(Spec mo336091_Z.{u_1}) from p) ∈ g '' C :=
    hsurj.symm ▸ Set.mem_univ _
  obtain ⟨x, hx, hxp⟩ := hm
  have hxy : x ≠ y := by
    intro heq
    apply hp
    rw [← hxp, heq, hgy]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨his, z, hz⟩ := Set.mem_iUnion.mp hi
  have hni : (n i : ULift ℤ) ∈ p.asIdeal := by
    rw [← hxp, ← hz]
    exact hzn i z (hz ▸ hx) (hz ▸ hxy)
  apply hpN
  apply p.asIdeal.mem_of_dvd _ hni
  exact map_dvd (Int.castRingHom (ULift ℤ)) (Finset.dvd_prod_of_mem n his)
