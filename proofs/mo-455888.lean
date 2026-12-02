import OMAStatements.S_mo_455888

/-!
The counterexample is the primitive second exterior power of the defining representation of
`Sp(2)`, as in testaccount's comment on MathOverflow question 455888. Its matrix model uses
skew-symmetric matrices with zero symplectic contraction. An extension would have incompatible
traces on the three nonidentity elements of a Klein four subgroup of `U(4)`.
-/

open Matrix OMA.S_mo_455888

namespace OMA.Mo455888

noncomputable section

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec5 := Fin 5 → ℂ

private def coordinates : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private def changeIndex : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ ≃+* Mat4 :=
  Matrix.reindexRingEquiv ℂ coordinates

private def form : Mat4 :=
  !![0, 0, -1, 0;
     0, 0, 0, -1;
     1, 0, 0, 0;
     0, 1, 0, 0]

private theorem changeIndex_form : changeIndex (Matrix.J (Fin 2) ℂ) = form := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [changeIndex, coordinates, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv, Fin.addCases, Matrix.J, Matrix.fromBlocks, form]

private theorem changeIndex_transpose (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    changeIndex Aᵀ = (changeIndex A)ᵀ := rfl

private theorem changeIndex_conjTranspose
    (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    changeIndex Aᴴ = (changeIndex A)ᴴ := rfl

private theorem preserves_form (g : Sp 2) :
    (changeIndex g.1)ᵀ * form * changeIndex g.1 = form := by
  simpa only [map_mul, changeIndex_form, changeIndex_transpose] using
    congrArg changeIndex (SymplecticGroup.mem_iff'.mp g.2.1)

private def asUnitary (A : Mat4) (h : A * Aᴴ = 1) :
    Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
  ⟨changeIndex.symm A, Matrix.mem_unitaryGroup_iff.mpr (changeIndex.injective (by
    simpa only [map_mul, map_one, Matrix.star_eq_conjTranspose, changeIndex_conjTranspose,
      RingEquiv.apply_symm_apply] using h))⟩

private def asSymplectic (A : Mat4) (h : A * form * Aᵀ = form) (hu : A * Aᴴ = 1) :
    Sp 2 :=
  ⟨changeIndex.symm A, SymplecticGroup.mem_iff.mpr (changeIndex.injective (by
    simpa only [map_mul, changeIndex_form, changeIndex_transpose,
      RingEquiv.apply_symm_apply] using h)), (asUnitary A hu).2⟩

private def pack (v : Vec5) : Mat4 :=
  !![0, v 0, v 4, v 1;
     -v 0, 0, v 2, -v 4;
     -v 4, -v 2, 0, v 3;
     -v 1, v 4, -v 3, 0]

private def unpack (A : Mat4) : Vec5 :=
  ![A 0 1, A 0 3, A 1 2, A 2 3, A 0 2]

private theorem unpack_pack (v : Vec5) : unpack (pack v) = v := by
  funext i
  fin_cases i <;> rfl

private theorem pack_skew (v : Vec5) : (pack v)ᵀ = -pack v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack, Matrix.transpose_apply, Matrix.neg_apply]

private theorem trace_form (A : Mat4) :
    trace (form * A) = -(A 2 0) - A 3 1 + A 0 2 + A 1 3 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, form]
  ring

private theorem pack_trace (v : Vec5) : trace (form * pack v) = 0 := by
  rw [trace_form]
  simp [pack]

private theorem pack_unpack {A : Mat4} (hs : Aᵀ = -A)
    (ht : trace (form * A) = 0) : pack (unpack A) = A := by
  have skew (i j : Fin 4) : A j i = -A i j := congr_fun (congr_fun hs i) j
  have diag_zero (i : Fin 4) : A i i = 0 := by linear_combination (1 / 2 : ℂ) * skew i i
  have h13 : A 1 3 = -A 0 2 := by
    rw [trace_form, skew 0 2, skew 1 3] at ht
    linear_combination (1 / 2 : ℂ) * ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pack, unpack, diag_zero, skew 0 1, skew 0 2, skew 0 3, skew 1 2, skew 1 3,
      skew 2 3, h13]

private def transport (G A : Mat4) : Mat4 := G * A * Gᵀ

private theorem transport_skew (G : Mat4) {A : Mat4} (h : Aᵀ = -A) :
    (transport G A)ᵀ = -transport G A := by
  simp [transport, Matrix.transpose_mul, h, Matrix.mul_assoc]

private theorem transport_trace {G : Mat4} (A : Mat4) (h : Gᵀ * form * G = form) :
    trace (form * transport G A) = trace (form * A) := by
  calc
    trace (form * transport G A) = trace ((form * (G * A)) * Gᵀ) := by
      simp only [transport, Matrix.mul_assoc]
    _ = trace (Gᵀ * (form * (G * A))) := Matrix.trace_mul_comm _ _
    _ = trace ((Gᵀ * form * G) * A) := by simp only [Matrix.mul_assoc]
    _ = trace (form * A) := by rw [h]

private def packLinear : Vec5 →ₗ[ℂ] Mat4 where
  toFun := pack
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pack, Pi.add_apply, Matrix.add_apply, add_comm]
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pack, Pi.smul_apply, Matrix.smul_apply]

private def unpackLinear : Mat4 →ₗ[ℂ] Vec5 where
  toFun := unpack
  map_add' A B := by funext i; fin_cases i <;> rfl
  map_smul' c A := by funext i; fin_cases i <;> rfl

private def action (G : Mat4) : Vec5 →ₗ[ℂ] Vec5 :=
  unpackLinear.comp ((LinearMap.mulRight ℂ Gᵀ).comp ((LinearMap.mulLeft ℂ G).comp packLinear))

private theorem action_apply (G : Mat4) (v : Vec5) :
    action G v = unpack (transport G (pack v)) := rfl

private theorem action_one : action (1 : Mat4) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp [action_apply, transport, unpack_pack]

private theorem action_mul (G H : Mat4) (h : Hᵀ * form * H = form) :
    action (G * H) = (action G).comp (action H) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, action_apply]
  rw [pack_unpack (transport_skew H (pack_skew v))
    ((transport_trace (pack v) h).trans (pack_trace v))]
  simp only [transport, Matrix.transpose_mul, Matrix.mul_assoc]

private def representation : (Sp 2) →* Matrix (Fin 5) (Fin 5) ℂ where
  toFun g := LinearMap.toMatrix' (action (changeIndex g.1))
  map_one' := by
    change LinearMap.toMatrix' (action (changeIndex 1)) = 1
    rw [map_one, action_one, LinearMap.toMatrix'_id]
  map_mul' g h := by
    change LinearMap.toMatrix' (action (changeIndex (g.1 * h.1))) = _
    rw [map_mul, action_mul _ _ (preserves_form h), LinearMap.toMatrix'_comp]

private theorem representation_mulVec (g : Sp 2) (v : Vec5) :
    (representation g).mulVec v = action (changeIndex g.1) v :=
  LinearMap.toMatrix'_mulVec _ _

private theorem continuous_representation : Continuous representation := by
  have hg : Continuous (fun g : Sp 2 => changeIndex g.1) :=
    continuous_matrix fun i j =>
      continuous_subtype_val.matrix_elem (coordinates.symm i) (coordinates.symm j)
  refine continuous_matrix fun i j => ?_
  have h := (hg.matrix_mul (continuous_const (y := pack (Pi.single j 1)))).matrix_mul
    hg.matrix_transpose
  change Continuous (fun g : Sp 2 => action (changeIndex g.1) (Pi.single j 1) i)
  simp only [action_apply, transport]
  fin_cases i <;> exact h.matrix_elem _ _

/-- A diagonal matrix acts on the exterior coordinates by pairwise products. -/
private def wedgeDiagonal (d : Fin 4 → ℂ) : Vec5 :=
  ![d 0 * d 1, d 0 * d 3, d 1 * d 2, d 2 * d 3, d 0 * d 2]

private theorem action_diagonal (d : Fin 4 → ℂ) (v : Vec5) :
    action (diagonal d) v = (diagonal (wedgeDiagonal d)).mulVec v := by
  funext i
  fin_cases i <;>
    simp [action_apply, transport, unpack, pack, diagonal_transpose, mul_diagonal, diagonal_mul,
      mulVec_diagonal, wedgeDiagonal] <;> ring

private theorem diagonal_unitary (d : Fin 4 → ℂ) (h : ∀ i, d i * star (d i) = 1) :
    diagonal d * (diagonal d)ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Pi.star_apply] using h i
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private def phaseValue : ℂ := ⟨3 / 5, 4 / 5⟩

private def phaseEntries : Fin 4 → ℂ :=
  ![phaseValue, Complex.I, star phaseValue, -Complex.I]

private theorem phase_form :
    diagonal phaseEntries * form * (diagonal phaseEntries)ᵀ = form := by
  rw [diagonal_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mul_diagonal, diagonal_mul, form, phaseEntries, phaseValue, Complex.star_def,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem phase_unitary : diagonal phaseEntries * (diagonal phaseEntries)ᴴ = 1 := by
  apply diagonal_unitary
  intro i
  fin_cases i <;>
    norm_num [phaseEntries, phaseValue, Complex.star_def, Complex.ext_iff, Complex.mul_re,
      Complex.mul_im]

private def phaseElement : Sp 2 :=
  asSymplectic (diagonal phaseEntries) phase_form phase_unitary

private theorem phase_mulVec (v : Vec5) :
    (representation phaseElement).mulVec v = (diagonal (wedgeDiagonal phaseEntries)).mulVec v := by
  rw [representation_mulVec]
  change action (changeIndex (changeIndex.symm (diagonal phaseEntries))) v = _
  rw [RingEquiv.apply_symm_apply, action_diagonal]

private theorem phase_distinct : Function.Injective (wedgeDiagonal phaseEntries) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    simp [wedgeDiagonal, phaseEntries, phaseValue, Complex.ext_iff, Complex.mul_re,
      Complex.mul_im] at h <;> norm_num at h

/-- A real orthogonal symplectic matrix whose action mixes every pair of exterior coordinates. -/
private def mixer : Mat4 :=
  !![1 / 3, 2 / 3, 0, -2 / 3;
     2 / 3, -1 / 3, 2 / 3, 0;
     0, 2 / 3, 1 / 3, 2 / 3;
     -2 / 3, 0, 2 / 3, -1 / 3]

private theorem mixer_form : mixer * form * mixerᵀ = form := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixer, form, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> norm_num

private theorem mixer_unitary : mixer * mixerᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixer, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      Complex.conj_ofNat] <;> norm_num

private def mixerElement : Sp 2 :=
  asSymplectic mixer mixer_form mixer_unitary

private theorem mixer_mulVec_nonzero (i j : Fin 5) :
    ((representation mixerElement).mulVec (Pi.single j 1)) i ≠ 0 := by
  rw [representation_mulVec]
  change action (changeIndex (changeIndex.symm mixer)) (Pi.single j 1) i ≠ 0
  rw [RingEquiv.apply_symm_apply, action_apply]
  fin_cases i <;> fin_cases j <;>
    simp [unpack, transport, pack, mixer, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.ext_iff] <;> norm_num

/-- A subspace invariant under a diagonal matrix with distinct entries contains the
coordinate components of all its vectors. -/
private theorem coordinate_mem (p : Submodule ℂ Vec5) (d : Vec5) (hd : Function.Injective d)
    (hinv : ∀ v ∈ p, (diagonal d).mulVec v ∈ p) {v : Vec5} (hv : v ∈ p) (i : Fin 5) :
    Pi.single i (v i) ∈ p := by
  classical
  have isolate (s : Finset (Fin 5)) (hi : i ∉ s) :
      ∃ w ∈ p, w i = v i ∧ ∀ j ∈ s, w j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, rfl, by simp⟩
    | @insert j s hj ih =>
      have hij : i ≠ j := by
        intro he
        exact hi (Finset.mem_insert.mpr (Or.inl he))
      obtain ⟨w, hw, hwi, hws⟩ := ih (fun hs => hi (Finset.mem_insert_of_mem hs))
      let w' := (d i - d j)⁻¹ • ((diagonal d).mulVec w - d j • w)
      have hw' (k : Fin 5) : w' k = (d i - d j)⁻¹ * ((d k - d j) * w k) := by
        simp only [w', Pi.smul_apply, Pi.sub_apply, mulVec_diagonal, smul_eq_mul, sub_mul]
      refine ⟨w', p.smul_mem _ (p.sub_mem (hinv w hw) (p.smul_mem _ hw)), ?_, ?_⟩
      · rw [hw', ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hd.ne hij)), one_mul, hwi]
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [hw', sub_self, zero_mul, mul_zero]
        · rw [hw', hws k hk, mul_zero, mul_zero]
  obtain ⟨w, hw, hwi, hws⟩ := isolate (Finset.univ.erase i) (by simp)
  have heq : w = Pi.single i (v i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa using hwi
    · simpa [Pi.single_apply, hj] using hws j (by simp [hj])
  exact heq ▸ hw

private theorem scale_single (c a : ℂ) (i : Fin 5) :
    c • (Pi.single i a : Vec5) = Pi.single i (c * a) := by
  funext j
  by_cases h : j = i <;> simp [Pi.smul_apply, h]

private theorem irreducible_representation : IsIrreducibleRep representation := by
  refine ⟨by decide, ?_⟩
  intro p hp
  by_cases hp0 : p = ⊥
  · exact Or.inl hp0
  right
  have hdiag (v : Vec5) (hv : v ∈ p) :
      (diagonal (wedgeDiagonal phaseEntries)).mulVec v ∈ p := by
    rw [← phase_mulVec]
    exact hp phaseElement v hv
  have basis_mem {w : Vec5} {i : Fin 5} (hw : w ∈ p) (hi : w i ≠ 0) :
      Pi.single i (1 : ℂ) ∈ p := by
    have h := p.smul_mem (w i)⁻¹ (coordinate_mem p _ phase_distinct hdiag hw i)
    rwa [scale_single, inv_mul_cancel₀ hi] at h
  obtain ⟨v, hv, hv0⟩ : ∃ v : Vec5, v ∈ p ∧ v ≠ 0 := by
    by_contra! h
    exact hp0 ((Submodule.eq_bot_iff p).mpr h)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  have hm := hp mixerElement _ (basis_mem hv hi)
  have hall (j : Fin 5) : Pi.single j (1 : ℂ) ∈ p :=
    basis_mem hm (mixer_mulVec_nonzero j i)
  apply top_unique
  intro w _
  have hw : (∑ j : Fin 5, Pi.single j (w j)) = w := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  rw [← hw]
  apply p.sum_mem
  intro j _
  simpa only [scale_single, mul_one] using p.smul_mem (w j) (hall j)

private def pairSigns : Fin 4 → ℂ := ![-1, 1, -1, 1]

private def adjacentSigns : Fin 4 → ℂ := ![-1, -1, 1, 1]

private def signEigenvalues : Vec5 := ![-1, -1, -1, -1, 1]

private theorem pairSigns_form : diagonal pairSigns * form * (diagonal pairSigns)ᵀ = form := by
  rw [diagonal_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairSigns, form]

private theorem pairSigns_unitary : diagonal pairSigns * (diagonal pairSigns)ᴴ = 1 := by
  apply diagonal_unitary
  intro i
  fin_cases i <;> simp [pairSigns]

private theorem adjacentSigns_unitary : diagonal adjacentSigns * (diagonal adjacentSigns)ᴴ = 1 := by
  apply diagonal_unitary
  intro i
  fin_cases i <;> simp [adjacentSigns]

private def signElement : Sp 2 :=
  asSymplectic (diagonal pairSigns) pairSigns_form pairSigns_unitary

private theorem representation_sign : representation signElement = diagonal signEigenvalues := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (representation signElement).mulVec v = (diagonal signEigenvalues).mulVec v
  rw [representation_mulVec]
  change action (changeIndex (changeIndex.symm (diagonal pairSigns))) v = _
  rw [RingEquiv.apply_symm_apply, action_diagonal]
  have h : wedgeDiagonal pairSigns = signEigenvalues := by
    funext i
    fin_cases i <;> simp [wedgeDiagonal, pairSigns, signEigenvalues]
  rw [h]

private abbrev U4 := Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ

private def unitaryCoordinates : U4 →* Mat4 :=
  changeIndex.toMonoidHom.comp (Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ).subtype

private theorem unitaryCoordinates_injective : Function.Injective unitaryCoordinates :=
  changeIndex.injective.comp Subtype.val_injective

private theorem unitaryCoordinates_asUnitary (A : Mat4) (h : A * Aᴴ = 1) :
    unitaryCoordinates (asUnitary A h) = A :=
  changeIndex.apply_symm_apply A

private def permUnitary (e : Equiv.Perm (Fin 4)) : U4 :=
  asUnitary (e.permMatrix ℂ) (by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one])

private theorem perm_diagonal (e : Equiv.Perm (Fin 4)) (d : Fin 4 → ℂ) :
    e.permMatrix ℂ * diagonal d = diagonal (d ∘ e) * e.permMatrix ℂ := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hij : e i = j
  · subst j
    exact mul_comm _ _
  · simp [hij]

private theorem trace_of_intertwiner (f : U4 →* Matrix (Fin 5) (Fin 5) ℂ)
    {s a b : U4} (h : s * a = b * s) : trace (f a) = trace (f b) := by
  have hb : s * a * s⁻¹ = b := by rw [h, mul_assoc, mul_inv_cancel, mul_one]
  rw [← hb, map_mul, map_mul, Matrix.trace_mul_comm (f s * f a) (f s⁻¹),
    ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

/-- The trace constraints on the two commuting involutions contradict the
one-dimensional fixed space of the first involution. -/
private theorem incompatible_traces (B : Matrix (Fin 5) (Fin 5) ℂ) (hB : B * B = 1)
    (hcomm : diagonal signEigenvalues * B = B * diagonal signEigenvalues)
    (htB : trace B = -3) (htAB : trace (diagonal signEigenvalues * B) = -3) : False := by
  have hsum : trace B + trace (diagonal signEigenvalues * B) = 2 * B 4 4 := by
    simp [Matrix.trace, Matrix.diag, signEigenvalues, Fin.sum_univ_succ]
    ring
  have h44 : B 4 4 = -3 := by
    rw [htB, htAB] at hsum
    linear_combination -(1 / 2 : ℂ) * hsum
  have hoff (i : Fin 5) (hi : i ≠ 4) : B 4 i = 0 := by
    have he : (diagonal signEigenvalues * B) 4 i = (B * diagonal signEigenvalues) 4 i :=
      congr_fun (congr_fun hcomm 4) i
    have hi' : signEigenvalues i = -1 := by
      fin_cases i
      all_goals first | rfl | exact (hi rfl).elim
    rw [diagonal_mul, mul_diagonal, hi', show signEigenvalues 4 = 1 from rfl, one_mul] at he
    linear_combination (1 / 2 : ℂ) * he
  have hprod : (B * B) 4 4 = B 4 4 * B 4 4 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (4 : Fin 5)]
    · intro i _ hi
      rw [hoff i hi, zero_mul]
    · simp
  rw [hB, Matrix.one_apply_eq, h44] at hprod
  norm_num at hprod

private theorem no_extension (f : U4 →* Matrix (Fin 5) (Fin 5) ℂ)
    (hf : ∀ g : Sp 2, f ⟨g.1, g.2.2⟩ = representation g) : False := by
  let a := asUnitary (diagonal pairSigns) pairSigns_unitary
  let b := asUnitary (diagonal adjacentSigns) adjacentSigns_unitary
  have ha : f a = diagonal signEigenvalues := (hf signElement).trans representation_sign
  have hab : a * b = b * a := by
    apply unitaryCoordinates_injective
    simp only [map_mul, a, b, unitaryCoordinates_asUnitary]
    exact (Matrix.commute_diagonal pairSigns adjacentSigns).eq
  have hbb : b * b = 1 := by
    apply unitaryCoordinates_injective
    simp only [map_mul, map_one, b, unitaryCoordinates_asUnitary, diagonal_mul_diagonal]
    have h : (fun i => adjacentSigns i * adjacentSigns i) = 1 := by
      funext i
      fin_cases i <;> simp [adjacentSigns]
    rw [h]
    exact Matrix.diagonal_one
  have h12 : permUnitary (Equiv.swap 1 2) * a = b * permUnitary (Equiv.swap 1 2) := by
    apply unitaryCoordinates_injective
    simp only [map_mul, a, b, permUnitary, unitaryCoordinates_asUnitary, perm_diagonal]
    have h : pairSigns ∘ Equiv.swap 1 2 = adjacentSigns := by
      funext i
      fin_cases i <;> rfl
    rw [h]
  have h01 : permUnitary (Equiv.swap 0 1) * a = (a * b) * permUnitary (Equiv.swap 0 1) := by
    apply unitaryCoordinates_injective
    simp only [map_mul, a, b, permUnitary, unitaryCoordinates_asUnitary, perm_diagonal,
      diagonal_mul_diagonal]
    have h : pairSigns ∘ Equiv.swap 0 1 = fun i => pairSigns i * adjacentSigns i := by
      funext i
      fin_cases i <;> simp [Function.comp_apply, Equiv.swap_apply_def, pairSigns, adjacentSigns,
        Fin.ext_iff]
    rw [h]
  have htA : trace (f a) = -3 := by
    rw [ha]
    simp [signEigenvalues, Fin.sum_univ_succ]
    norm_num
  apply incompatible_traces (f b)
  · rw [← map_mul, hbb, map_one]
  · simpa only [map_mul, ha] using congrArg f hab
  · exact (trace_of_intertwiner f h12).symm.trans htA
  · simpa only [map_mul, ha] using (trace_of_intertwiner f h01).symm.trans htA

end

end OMA.Mo455888

theorem OMA.solution : type_of% @OMA.S_mo_455888.main := by
  refine ⟨2, 5, OMA.Mo455888.representation, OMA.Mo455888.continuous_representation, ?_, ?_⟩
  · exact OMA.Mo455888.irreducible_representation
  · rintro ⟨f, _, hf⟩
    exact OMA.Mo455888.no_extension f hf
