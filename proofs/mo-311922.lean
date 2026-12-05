import OMAStatements.S_mo_311922

open OMA.S_mo_311922

namespace Mo311922

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

lemma scale_mul_scale {n : ℕ} (z w : ℂ) (A B : Mat n) :
    (z • A) * (w • B) = (z * w) • (A * B) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma scale_mem_unitary {n : ℕ} {z : ℂ} {A : Mat n}
    (hz : z ∈ unitary ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    z • A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hz' : star z * z = 1 := hz.1
  have hA' : A.conjTranspose * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (z • A).conjTranspose * (z • A) = 1
  rw [Matrix.conjTranspose_smul, scale_mul_scale, hz', hA', one_smul]

lemma mem_unitary_of_pow {n : ℕ} {z : ℂ} (hn : 0 < n)
    (hz : z ^ n ∈ unitary ℂ) : z ∈ unitary ℂ := by
  have hconj (w : ℂ) : (Complex.normSq w : ℂ) = star w * w :=
    Complex.normSq_eq_conj_mul_self
  have hnorm : Complex.normSq (z ^ n) = 1 := by
    have h : (Complex.normSq (z ^ n) : ℂ) = 1 :=
      (hconj (z ^ n)).trans hz.1
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
  have hpow : Complex.normSq z ^ n = (1 : ℝ) ^ n := by
    simpa only [map_pow, one_pow] using hnorm
  have hnorm' : Complex.normSq z = 1 :=
    (pow_left_inj₀ (Complex.normSq_nonneg z) zero_le_one (Nat.ne_of_gt hn)).mp hpow
  have hstar : star z * z = 1 := by
    rw [← hconj z, hnorm', Complex.ofReal_one]
  exact ⟨hstar, (mul_comm z (star z)).trans hstar⟩

lemma exists_special_of_det {n : ℕ} (z : unitary ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hdet : (z : ℂ) ^ n = (U : Mat n).det) :
    ∃ A : Matrix.specialUnitaryGroup (Fin n) ℂ,
      (z : ℂ) • (A : Mat n) = (U : Mat n) := by
  have hleft : star (z : ℂ) * (z : ℂ) = 1 := z.property.1
  have hright : (z : ℂ) * star (z : ℂ) = 1 := z.property.2
  have hz : star (z : ℂ) ∈ unitary ℂ := (star z).property
  have hdet' : (star (z : ℂ) • (U : Mat n)).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, ← hdet, ← mul_pow, hleft, one_pow]
  have hA : star (z : ℂ) • (U : Mat n) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨scale_mem_unitary hz U.property, hdet'⟩
  refine ⟨⟨star (z : ℂ) • (U : Mat n), hA⟩, ?_⟩
  change (z : ℂ) • (star (z : ℂ) • (U : Mat n)) = (U : Mat n)
  rw [smul_smul, hright, one_smul]

end Mo311922

open Mo311922

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_311922.main := by
  intro n hn
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let φ : unitary ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ →*
      Matrix.unitaryGroup (Fin n) ℂ :=
    { toFun := fun p =>
        ⟨(p.1 : ℂ) • (p.2 : Mat n),
          scale_mem_unitary p.1.property
            (Matrix.mem_specialUnitaryGroup_iff.mp p.2.property).1⟩
      map_one' := by
        apply Subtype.ext
        change (1 : ℂ) • (1 : Mat n) = 1
        exact one_smul ℂ _
      map_mul' := by
        intro p q
        apply Subtype.ext
        change ((p.1 : ℂ) * (q.1 : ℂ)) • ((p.2 : Mat n) * (q.2 : Mat n)) =
          ((p.1 : ℂ) • (p.2 : Mat n)) * ((q.1 : ℂ) • (q.2 : Mat n))
        exact (scale_mul_scale _ _ _ _).symm }
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro U
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (U : Mat n).det hn
    have hmem : z ^ n ∈ unitary ℂ := by
      rw [hz]
      exact Matrix.det_of_mem_unitary U.property
    let u : unitary ℂ := ⟨z, mem_unitary_of_pow hn hmem⟩
    obtain ⟨A, hA⟩ := exists_special_of_det u U hz
    exact ⟨(u, A), Subtype.ext hA⟩
  · have hker (x : φ.ker) : (x.val.1 : ℂ) • (x.val.2 : Mat n) = 1 := by
      have hx : φ x.val = 1 := MonoidHom.mem_ker.mp x.property
      exact congrArg (fun U : Matrix.unitaryGroup (Fin n) ℂ => (U : Mat n)) hx
    have hpow (x : φ.ker) : (x.val.1 : ℂ) ^ n = 1 := by
      have hd : ((x.val.1 : ℂ) • (x.val.2 : Mat n)).det = (1 : Mat n).det :=
        congrArg (fun A : Mat n => A.det) (hker x)
      have hs : (x.val.2 : Mat n).det = 1 :=
        (Matrix.mem_specialUnitaryGroup_iff.mp x.val.2.property).2
      rw [Matrix.det_smul, Fintype.card_fin, hs, mul_one, Matrix.det_one] at hd
      exact hd
    have hsecond (x : φ.ker) :
        (x.val.2 : Mat n) = star (x.val.1 : ℂ) • (1 : Mat n) := by
      have hz : star (x.val.1 : ℂ) * (x.val.1 : ℂ) = 1 := x.val.1.property.1
      calc
        (x.val.2 : Mat n) =
            star (x.val.1 : ℂ) • ((x.val.1 : ℂ) • (x.val.2 : Mat n)) := by
              rw [smul_smul, hz, one_smul]
        _ = _ := congrArg (fun A : Mat n => star (x.val.1 : ℂ) • A) (hker x)
    let f : φ.ker →* rootsOfUnity n ℂ :=
      { toFun := fun x => rootsOfUnity.mkOfPowEq (x.val.1 : ℂ) (hpow x)
        map_one' := by
          apply rootsOfUnity.coe_injective
          rfl
        map_mul' := by
          intro x y
          apply rootsOfUnity.coe_injective
          rfl }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hfirst : x.val.1 = y.val.1 := by
        apply Subtype.ext
        exact congrArg (fun r : rootsOfUnity n ℂ => r.val.val) hxy
      have hA : x.val.2 = y.val.2 := by
        apply Subtype.ext
        change (x.val.2 : Mat n) = (y.val.2 : Mat n)
        rw [hsecond x, hsecond y, hfirst]
      exact Subtype.ext (Prod.ext hfirst hA)
    have hf_surj : Function.Surjective f := by
      intro r
      have hr : (r.val : ℂ) ^ n = 1 := (mem_rootsOfUnity' n r.val).mp r.property
      have hmem : (r.val : ℂ) ^ n ∈ unitary ℂ := by
        rw [hr]
        exact (unitary ℂ).one_mem
      let u : unitary ℂ := ⟨(r.val : ℂ), mem_unitary_of_pow hn hmem⟩
      have hu : (u : ℂ) ^ n = ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Mat n).det := by
        change (r.val : ℂ) ^ n = (1 : Mat n).det
        rw [Matrix.det_one, hr]
      obtain ⟨A, hA⟩ := exists_special_of_det u (1 : Matrix.unitaryGroup (Fin n) ℂ) hu
      have hp : φ (u, A) = 1 := Subtype.ext hA
      refine ⟨⟨(u, A), MonoidHom.mem_ker.mpr hp⟩, ?_⟩
      apply rootsOfUnity.coe_injective
      rfl
    have hcard : Nat.card (rootsOfUnity n ℂ) = n := by
      first
      | exact Complex.card_rootsOfUnity n
      | rw [Nat.card_eq_fintype_card]
        exact Complex.card_rootsOfUnity n
    have e : rootsOfUnity n ℂ ≃* Multiplicative (ZMod (Nat.card (rootsOfUnity n ℂ))) :=
      (zmodCyclicMulEquiv (inferInstance : IsCyclic (rootsOfUnity n ℂ))).symm
    rw [hcard] at e
    exact ⟨(MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).trans e⟩
