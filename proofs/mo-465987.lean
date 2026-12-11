import OMAStatements.S_mo_465987

namespace OMA.S_mo_465987.Helper

open scoped BigOperators

private abbrev V := Fin 4 → ℂ
private abbrev B := Fin 6 → ℂ

private def minor (p : B) : Fin 4 → V :=
  ![![0, p 0, p 1, p 2],
    ![-p 0, 0, p 3, p 4],
    ![-p 1, -p 3, 0, p 5],
    ![-p 2, -p 4, -p 5, 0]]

private lemma minor_plucker (v w : V) (i j : Fin 4) :
    minor (pluckerVec v w) i j = v i * w j - v j * w i := by
  fin_cases i <;> fin_cases j <;> simp [minor, pluckerVec]

private lemma minor_smul (c : ℂ) (p : B) (i j : Fin 4) :
    minor (c • p) i j = c * minor p i j := by
  fin_cases i <;> fin_cases j <;> simp [minor, Pi.smul_apply, smul_eq_mul]

private lemma minor_inj {p q : B} (h : ∀ i j, minor p i j = minor q i j) : p = q := by
  funext k
  fin_cases k
  · exact h 0 1
  · exact h 0 2
  · exact h 0 3
  · exact h 1 2
  · exact h 1 3
  · exact h 2 3

private lemma minor_zero (i j : Fin 4) : minor 0 i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [minor]

private lemma exists_pivot {p : B} (hp : p ≠ 0) : ∃ i j, minor p i j ≠ 0 := by
  by_contra! h
  exact hp (minor_inj fun i j => (h i j).trans (minor_zero i j).symm)

private lemma quadric_eval (p : B) :
    MvPolynomial.eval p pluckerQuadricPoly =
      p 0 * p 5 - p 1 * p 4 + p 2 * p 3 := by
  simp [pluckerQuadricPoly]

private lemma quadric_smul (c : ℂ) (p : B) :
    MvPolynomial.eval (c • p) pluckerQuadricPoly =
      c ^ 2 * MvPolynomial.eval p pluckerQuadricPoly := by
  simp only [quadric_eval, Pi.smul_apply, smul_eq_mul]
  ring

private lemma quadric_plucker (v w : V) :
    MvPolynomial.eval (pluckerVec v w) pluckerQuadricPoly = 0 := by
  rw [quadric_eval]
  simp [pluckerVec]
  ring

private lemma quadric_homogeneous : pluckerQuadricPoly.IsHomogeneous 2 := by
  unfold pluckerQuadricPoly
  exact (((MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin 6)).mul
    (MvPolynomial.isHomogeneous_X (R := ℂ) 5)).sub
    ((MvPolynomial.isHomogeneous_X (R := ℂ) 1).mul (MvPolynomial.isHomogeneous_X (R := ℂ) 4))).add
    ((MvPolynomial.isHomogeneous_X (R := ℂ) 2).mul (MvPolynomial.isHomogeneous_X (R := ℂ) 3))

private lemma eval_rep_iff (p : B) (hp : p ≠ 0) :
    Projectivization.mk ℂ p hp ∈ PluckerQuadric ↔
      MvPolynomial.eval p pluckerQuadricPoly = 0 := by
  let q := Projectivization.mk ℂ p hp
  change MvPolynomial.eval q.rep pluckerQuadricPoly = 0 ↔ _
  have h := Projectivization.mk_rep q
  change Projectivization.mk ℂ q.rep q.rep_nonzero = Projectivization.mk ℂ p hp at h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have hc0 : c ≠ 0 := by
    intro h0
    exact q.rep_nonzero (by simpa [h0] using hc.symm)
  rw [← hc, quadric_smul]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc0),
    fun h => by rw [h, mul_zero]⟩

private lemma closure_subset {S : Set P5} (hS : S ⊆ PluckerQuadric) :
    zariskiClosure S ⊆ PluckerQuadric := by
  intro q hq
  exact hq 2 pluckerQuadricPoly quadric_homogeneous
    (fun p hp h => (eval_rep_iff p hp).mp (hS h))
    q.rep q.rep_nonzero (Projectivization.mk_rep q)

private lemma plucker_ne_zero {v w : V} (hli : LinearIndependent ℂ ![v, w]) :
    pluckerVec v w ≠ 0 := by
  intro h
  have hv : v ≠ 0 := by simpa using hli.ne_zero (0 : Fin 2)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hs : (∑ k : Fin 2, ![-w i, v i] k • ![v, w] k) = 0 := by
    funext j
    have hj := minor_plucker v w i j
    rw [h] at hj
    rw [minor_zero] at hj
    simp [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    linear_combination -hj
  have hv0 := Fintype.linearIndependent_iff.mp hli _ hs (1 : Fin 2)
  exact hi (by simpa using hv0)

private lemma independent_of_plucker_ne_zero {v w : V} (h : pluckerVec v w ≠ 0) :
    LinearIndependent ℂ ![v, w] := by
  obtain ⟨i, j, hij⟩ := exists_pivot h
  rw [minor_plucker] at hij
  refine Fintype.linearIndependent_iff.mpr fun g hg k => ?_
  have eqn (l : Fin 4) : g 0 * v l + g 1 * w l = 0 := by
    simpa [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] using congr_fun hg l
  have h0 : g 0 * (v i * w j - v j * w i) = 0 := by
    linear_combination w j * eqn i - w i * eqn j
  have h1 : g 1 * (v i * w j - v j * w i) = 0 := by
    linear_combination v i * eqn j - v j * eqn i
  fin_cases k
  · exact (mul_eq_zero.mp h0).resolve_right hij
  · exact (mul_eq_zero.mp h1).resolve_right hij

set_option maxHeartbeats 3000000 in
private lemma minor_relation (p : B) (h : MvPolynomial.eval p pluckerQuadricPoly = 0)
    (i j k l : Fin 4) :
    minor p i j * minor p k l =
      minor p i k * minor p j l - minor p i l * minor p j k := by
  rw [quadric_eval] at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [minor] <;> first | ring1 | linear_combination h | linear_combination -h

private lemma decomposable (p : B) (hp : p ≠ 0)
    (hq : MvPolynomial.eval p pluckerQuadricPoly = 0) :
    ∃ v w : V, pluckerVec v w = p := by
  obtain ⟨i, j, hij⟩ := exists_pivot hp
  refine ⟨minor p i, (minor p i j)⁻¹ • minor p j, minor_inj fun k l => ?_⟩
  rw [minor_plucker]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    _ = (minor p i j)⁻¹ * (minor p i k * minor p j l - minor p i l * minor p j k) := by
      ring
    _ = minor p k l := by
      rw [← minor_relation p hq, ← mul_assoc, inv_mul_cancel₀ hij, one_mul]

private lemma plucker_change (a b c d : ℂ) (v w : V) :
    pluckerVec (a • v + b • w) (c • v + d • w) =
      (a * d - b * c) • pluckerVec v w := by
  funext j
  fin_cases j <;> simp [pluckerVec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma projective_eq_of_span_eq {v w v' w' : V}
    (h : Submodule.span ℂ {v, w} = Submodule.span ℂ {v', w'})
    (hp : pluckerVec v w ≠ 0) (hp' : pluckerVec v' w' ≠ 0) :
    Projectivization.mk ℂ (pluckerVec v w) hp =
      Projectivization.mk ℂ (pluckerVec v' w') hp' := by
  have hv : v ∈ Submodule.span ℂ {v', w'} :=
    h ▸ Submodule.subset_span (by simp : v ∈ ({v, w} : Set V))
  have hw : w ∈ Submodule.span ℂ {v', w'} :=
    h ▸ Submodule.subset_span (by simp : w ∈ ({v, w} : Set V))
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hv
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hw
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨a * d - b * c, by rw [← hab, ← hcd, plucker_change]⟩

private def rowSpan (p : B) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (minor p))

private lemma rowSpan_smul {c : ℂ} (hc : c ≠ 0) (p : B) :
    rowSpan (c • p) = rowSpan p := by
  have hs (i : Fin 4) : minor (c • p) i = c • minor p i :=
    funext fun j => minor_smul c p i j
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hs]
    exact (rowSpan p).smul_mem c (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply ((rowSpan (c • p)).smul_mem_iff hc).mp
    rw [← hs]
    exact Submodule.subset_span ⟨i, rfl⟩

private lemma rowSpan_plucker {v w : V} (hp : pluckerVec v w ≠ 0) :
    rowSpan (pluckerVec v w) = Submodule.span ℂ {v, w} := by
  let p := pluckerVec v w
  have hr (i : Fin 4) : minor p i = v i • w - w i • v := by
    funext j
    rw [show minor p i j = v i * w j - v j * w i from minor_plucker v w i j]
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  change rowSpan p = Submodule.span ℂ {v, w}
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hr]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · obtain ⟨i, j, hij⟩ := exists_pivot hp
    have mem_row (k : Fin 4) : minor p k ∈ rowSpan p :=
      Submodule.subset_span ⟨k, rfl⟩
    have mem_of_eq (u : V)
        (he : minor p i j • u = u j • minor p i - u i • minor p j) :
        u ∈ rowSpan p := by
      apply ((rowSpan p).smul_mem_iff hij).mp
      rw [he]
      exact (rowSpan p).sub_mem
        ((rowSpan p).smul_mem _ (mem_row i)) ((rowSpan p).smul_mem _ (mem_row j))
    apply Submodule.span_le.mpr
    rw [Set.pair_subset_iff]
    constructor <;> apply mem_of_eq <;> rw [hr i, hr j] <;>
      funext k <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private lemma span_eq_of_projective_eq {v w v' w' : V}
    (hp : pluckerVec v w ≠ 0) (hp' : pluckerVec v' w' ≠ 0)
    (h : Projectivization.mk ℂ (pluckerVec v w) hp =
      Projectivization.mk ℂ (pluckerVec v' w') hp') :
    Submodule.span ℂ {v, w} = Submodule.span ℂ {v', w'} := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have hc0 : c ≠ 0 := by
    intro h0
    exact hp (by simpa [h0] using hc.symm)
  rw [← rowSpan_plucker hp, ← rowSpan_plucker hp', ← hc, rowSpan_smul hc0]

private lemma pair_rank {v w : V} (h : LinearIndependent ℂ ![v, w]) :
    Module.finrank ℂ (Submodule.span ℂ {v, w}) = 2 := by
  have hr := finrank_span_eq_card h
  rw [Matrix.range_cons_cons_empty] at hr
  simpa using hr

private lemma plane_basis (W : Grassmannian24) :
    ∃ v w : V, Submodule.span ℂ {v, w} = W.1 ∧ LinearIndependent ℂ ![v, w] := by
  let b := Module.finBasisOfFinrankEq ℂ W.1 W.2
  let v : V := b 0
  let w : V := b 1
  have hvec : ![v, w] = W.1.subtype ∘ b := by
    funext i
    fin_cases i <;> rfl
  have hli : LinearIndependent ℂ ![v, w] := by
    rw [hvec]
    exact b.linearIndependent.map' W.1.subtype (Submodule.ker_subtype W.1)
  refine ⟨v, w, Submodule.eq_of_le_of_finrank_le ?_ ?_, hli⟩
  · exact Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨(b 0).2, (b 1).2⟩)
  · rw [W.2, pair_rank hli]

private lemma plucker_mix (a b : ℂ) (v w z : V) :
    a • pluckerVec v w + b • pluckerVec v z = pluckerVec v (a • w + b • z) := by
  funext j
  fin_cases j <;> simp [pluckerVec, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma tangent_jet (v w z : V) : tangentLineJet v w z ⊆ PluckerQuadric := by
  rintro q ⟨a, b, h, rfl⟩
  apply (eval_rep_iff _ h).mpr
  rw [← mul_smul, plucker_mix, quadric_plucker]

private lemma tangent_derivation {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (v : Fin 4 → A) (x : A →ₐ[ℂ] ℂ) :
    tangentLineAt D v x ⊆ PluckerQuadric := by
  rintro q ⟨a, b, h, rfl⟩
  apply (eval_rep_iff _ h).mpr
  have h₁ : (fun j => x (pluckerVec v (fun i => D (v i)) j)) =
      pluckerVec (evalVec x v) (evalVec x (fun i => D (v i))) := by
    funext j
    fin_cases j <;> simp [pluckerVec, evalVec]
  have h₂ : (fun j => x (D (pluckerVec v (fun i => D (v i)) j))) =
      pluckerVec (evalVec x v) (evalVec x (fun i => D (D (v i)))) := by
    funext j
    fin_cases j <;>
      simp [pluckerVec, evalVec, Derivation.leibniz, smul_eq_mul] <;> ring
  rw [h₁, h₂, plucker_mix, quadric_plucker]

end OMA.S_mo_465987.Helper

open OMA.S_mo_465987 OMA.S_mo_465987.Helper

theorem OMA.solution : type_of% @OMA.S_mo_465987.main := by
  classical
  choose v w hspan hli using plane_basis
  let Φ : Grassmannian24 → PluckerQuadric := fun W =>
    ⟨Projectivization.mk ℂ (pluckerVec (v W) (w W)) (plucker_ne_zero (hli W)),
      (eval_rep_iff _ _).mpr (quadric_plucker (v W) (w W))⟩
  refine ⟨⟨Φ, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro W W' h
    apply Subtype.ext
    exact (hspan W).symm.trans
      ((span_eq_of_projective_eq (plucker_ne_zero (hli W)) (plucker_ne_zero (hli W'))
        (congrArg Subtype.val h)).trans (hspan W'))
  · intro q
    obtain ⟨u, z, huz⟩ := decomposable q.1.rep q.1.rep_nonzero q.2
    have hp : pluckerVec u z ≠ 0 := by
      rw [huz]
      exact q.1.rep_nonzero
    let W : Grassmannian24 := ⟨Submodule.span ℂ {u, z},
      pair_rank (independent_of_plucker_ne_zero hp)⟩
    refine ⟨W, Subtype.ext ?_⟩
    calc
      (Φ W).1 = Projectivization.mk ℂ (pluckerVec u z) hp :=
        projective_eq_of_span_eq (hspan W) (plucker_ne_zero (hli W)) hp
      _ = Projectivization.mk ℂ q.1.rep q.1.rep_nonzero :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by simpa using huz.symm⟩
      _ = q.1 := Projectivization.mk_rep q.1
  · intro W u z huz hi
    exact ⟨plucker_ne_zero hi, projective_eq_of_span_eq
      ((hspan W).trans huz.symm) (plucker_ne_zero (hli W)) (plucker_ne_zero hi)⟩
  · intro A _ _ D v
    apply closure_subset
    intro q hq
    simp only [Set.mem_iUnion] at hq
    obtain ⟨x, _, hx⟩ := hq
    exact tangent_derivation D v x hx
  · intro v₀ v₁ v₂ _
    exact closure_subset (tangent_jet v₀ v₁ v₂)
