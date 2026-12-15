import OMAStatements.S_mo_211961

namespace BottProof
open OMA.S_mo_211961 Matrix
noncomputable section

private lemma det_realify (n : ℕ) (M : U n) : (realify n M.1).det = 1 := by
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks 1 (Complex.I • 1) 0 1
  let A := M.1.map (fun z => (z.re : ℂ))
  let B := M.1.map (fun z => (z.im : ℂ))
  have hr : Complex.ofRealHom.mapMatrix (realify n M.1) = fromBlocks A (-B) B A := by
    change (realify n M.1).map Complex.ofRealHom = _
    ext i j : 1
    cases i <;> cases j <;> simp [realify, A, B]
  have h : P * Complex.ofRealHom.mapMatrix (realify n M.1) =
      fromBlocks M.1 0 B ((starRingEnd ℂ).mapMatrix M.1) * P := by
    rw [hr]
    change P * _ = fromBlocks M.1 0 B (M.1.map (starRingEnd ℂ)) * P
    simp only [P, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    ext i j : 1
    cases i <;> cases j <;> apply Complex.ext <;> simp [A, B]
  have hp : P.det = 1 := by simp [P]
  have hu : M.1 * M.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp M.2
  have hd := congrArg Matrix.det hu
  rw [det_mul, det_conjTranspose, det_one] at hd
  apply Complex.ofReal_injective
  change Complex.ofRealHom (realify n M.1).det = Complex.ofRealHom 1
  rw [map_one, RingHom.map_det, ← one_mul (Complex.ofRealHom.mapMatrix (realify n M.1)).det, ← hp,
    ← det_mul, h, det_mul, hp, mul_one, det_fromBlocks_zero₁₂, ← RingHom.map_det]
  exact hd

private lemma det_stab (n : ℕ) (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (stabMatrix n A).det = A.det := by
  let e : (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit) ≃ (Fin (n + 1) ⊕ Fin (n + 1)) :=
    { toFun := fun x =>
        match x with
        | Sum.inl (Sum.inl r) => Sum.inl r.castSucc
        | Sum.inl (Sum.inr r) => Sum.inr r.castSucc
        | Sum.inr (Sum.inl ()) => Sum.inl (Fin.last n)
        | Sum.inr (Sum.inr ()) => Sum.inr (Fin.last n)
      invFun := fun y =>
        match y with
        | Sum.inl r => Fin.lastCases (Sum.inr (Sum.inl ())) (fun r' => Sum.inl (Sum.inl r')) r
        | Sum.inr r => Fin.lastCases (Sum.inr (Sum.inr ())) (fun r' => Sum.inl (Sum.inr r')) r
      left_inv := by
        rintro ((r | r) | (⟨⟩ | ⟨⟩)) <;> simp
      right_inv := by
        rintro (r | r) <;> induction r using Fin.lastCases <;> simp }
  have hre : Matrix.reindex e.symm e.symm (stabMatrix n A) =
      fromBlocks A (0 : Matrix (Fin n ⊕ Fin n) (Unit ⊕ Unit) ℝ) 0 1 := by
    ext i j
    rcases i with (r | r) | (⟨⟩ | ⟨⟩) <;> rcases j with (c | c) | (⟨⟩ | ⟨⟩) <;>
      simp [e, stabMatrix, Matrix.reindex_apply]
  rw [← det_reindex_self e.symm (stabMatrix n A), hre,
    det_fromBlocks_zero₂₁, det_one, mul_one]

private lemma continuous_sign (n : ℕ) :
    Continuous (fun A : O n => decide (0 < A.1.det)) := by
  have hc : Continuous (fun A : O n => A.1.det) := continuous_subtype_val.matrix_det
  rw [continuous_discrete_rng]
  intro b
  cases b
  · have heq : (fun A : O n => decide (0 < A.1.det)) ⁻¹' {false} =
        (fun A : O n => A.1.det) ⁻¹' Set.Iio 0 := by
      ext A
      have ha := Matrix.mem_unitaryGroup_iff.mp A.2
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at ha
      have hd := congrArg Matrix.det ha
      rw [det_mul, det_transpose, det_one, ← sq] at hd
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, Set.mem_Iio]
      rcases sq_eq_one_iff.mp hd with h | h <;> rw [h] <;> norm_num
    rw [heq]
    exact isOpen_Iio.preimage hc
  · have heq : (fun A : O n => decide (0 < A.1.det)) ⁻¹' {true} =
        (fun A : O n => A.1.det) ⁻¹' Set.Ioi 0 := by
      ext A
      simp
    rw [heq]
    exact isOpen_Ioi.preimage hc

private lemma both_signs (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B : O n, 0 < A.1.det ∧ ¬ (0 < B.1.det) := by
  let i₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
  let d : Fin n ⊕ Fin n → ℝ := fun i => if i = i₀ then -1 else 1
  have hB : Matrix.diagonal d ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      diagonal_transpose, diagonal_mul_diagonal]
    have hdd : (fun i => d i * d i) = fun _ => (1 : ℝ) := by
      ext i
      by_cases hi : i = i₀ <;> simp [d, hi]
    rw [hdd, diagonal_one]
  refine ⟨1, ⟨Matrix.diagonal d, hB⟩, ?_, ?_⟩
  · change 0 < (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det
    simp
  · change ¬ (0 < (Matrix.diagonal d).det)
    simp [det_diagonal, d, Finset.prod_ite_eq']

private lemma separate {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
    (g : C(Z, X)) (f : X → Bool) (hf : Continuous f) (a b : Z) (hab : f (g a) ≠ f (g b)) :
    (∃ x y : Z, ConnectedComponents.mk (g x) ≠ ConnectedComponents.mk (g y)) ∧
    (∀ y : X, ¬ ContinuousMap.Homotopic g (ContinuousMap.const Z y)) := by
  have hne : ConnectedComponents.mk (g a) ≠ ConnectedComponents.mk (g b) := by
    intro heq
    have hc : connectedComponent (g a) = connectedComponent (g b) :=
      Quotient.exact heq
    have hb : g b ∈ connectedComponent (g a) := hc.symm ▸ mem_connectedComponent (x := g b)
    exact hab ((isPreconnected_connectedComponent.image f hf.continuousOn).subsingleton
      ⟨g a, mem_connectedComponent, rfl⟩ ⟨g b, hb, rfl⟩)
  refine ⟨⟨a, b, hne⟩, ?_⟩
  rintro y ⟨H⟩
  have hcc (z : Z) : ConnectedComponents.mk (g z) = ConnectedComponents.mk y := by
    let γ : unitInterval → X := fun t => H (t, z)
    have hγ : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
    have hg : g z ∈ Set.range γ := ⟨0, H.map_zero_left z⟩
    have hy : y ∈ Set.range γ := ⟨1, H.map_one_left z⟩
    exact Quotient.sound (connectedComponent_eq
      ((isPreconnected_range hγ).subset_connectedComponent hg hy))
  exact hne ((hcc a).trans (hcc b).symm)

private lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    (∃ A B : O n,
      ConnectedComponents.mk (quotMap n A) ≠ ConnectedComponents.mk (quotMap n B)) ∧
    (∀ y : OU n, ¬ ContinuousMap.Homotopic (quotMap n) (ContinuousMap.const (O n) y)) := by
  let f : OU n → Bool :=
    Quot.lift (fun A : O n => decide (0 < A.1.det)) (by
      intro A B ⟨M, hM⟩
      rw [← hM, det_mul, det_realify, mul_one])
  have hf : Continuous f := continuous_coinduced_dom.mpr (continuous_sign n)
  obtain ⟨A, B, hA, hB⟩ := both_signs n hn
  apply separate (quotMap n) f hf A B
  change decide (0 < A.1.det) ≠ decide (0 < B.1.det)
  simp [hA, hB]

private lemma part2 :
    (∃ x y : BottO,
        ConnectedComponents.mk (bottQuotMap x) ≠ ConnectedComponents.mk (bottQuotMap y)) ∧
    (∀ y : BottOU, ¬ ContinuousMap.Homotopic bottQuotMap (ContinuousMap.const BottO y)) := by
  let f : BottOU → Bool :=
    Quot.lift (fun p : (Σ n : ℕ, O n) => decide (0 < p.2.1.det)) (by
      intro p q h
      cases h with
      | step A B hAB => simp [← hAB, det_stab]
      | rightU A B M hM => simp [← hM, det_mul, det_realify])
  have hf : Continuous f := by
    apply continuous_coinduced_dom.mpr
    rw [continuous_sigma_iff]
    intro n
    exact continuous_sign n
  obtain ⟨A, B, hA, hB⟩ := both_signs 1 le_rfl
  apply separate bottQuotMap f hf (Quot.mk stabRel ⟨1, A⟩) (Quot.mk stabRel ⟨1, B⟩)
  change decide (0 < A.1.det) ≠ decide (0 < B.1.det)
  simp [hA, hB]

open scoped Quaternion

private def iQ : Quaternion ℝ := ⟨0, 1, 0, 0⟩

private def jQ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

private lemma unit_iff (q : Quaternion ℝ) : q * star q = 1 ↔ ‖q‖ = 1 := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [norm_mul, Quaternion.norm_star, norm_one] at hn
    nlinarith [norm_nonneg q]
  · intro h
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h, one_mul,
      Quaternion.coe_one]

private lemma sp_inv (p : Sp1) : star p.1 * p.1 = 1 := by
  rw [Quaternion.star_mul_self, ← Quaternion.self_mul_star, p.2]

private lemma hopf_mem (p : Sp1) :
    (hopfVal p.1).re = 0 ∧ hopfVal p.1 * star (hopfVal p.1) = 1 := by
  change (p.1 * iQ * star p.1).re = 0 ∧ _
  have hi : star iQ = -iQ := Quaternion.star_eq_neg.mpr rfl
  have hn : ‖iQ‖ = 1 := (unit_iff iQ).mp (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_def']
    simp [iQ])
  constructor
  · rw [← Quaternion.star_eq_neg, star_mul, star_mul, star_star, hi, neg_mul, mul_neg,
      mul_assoc]
  · change p.1 * iQ * star p.1 * star (p.1 * iQ * star p.1) = 1
    rw [unit_iff, norm_mul, norm_mul, Quaternion.norm_star, hn, (unit_iff _).mp p.2,
      one_mul, one_mul]

private lemma hopf_rel (p q : Sp1) (h : sp1Rel p q) : hopfVal p.1 = hopfVal q.1 := by
  obtain ⟨u, hu⟩ := h
  have hc : u.1 * iQ = iQ * u.1 := by
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> simp [iQ, u.2.2.1, u.2.2.2]
  change p.1 * iQ * star p.1 = q.1 * iQ * star q.1
  rw [← hu, star_mul, mul_assoc p.1 u.1, hc, ← mul_assoc p.1 iQ, mul_assoc (p.1 * iQ),
    ← mul_assoc u.1, u.2.1, one_mul]

private def hopfMap : Sp1ModU1 → PureUnitQuat :=
  Quot.lift (fun q : Sp1 => ⟨hopfVal q.1, hopf_mem q⟩)
    (fun p q h => Subtype.ext (hopf_rel p q h))

private lemma continuous_hopf : Continuous hopfMap := by
  apply continuous_coinduced_dom.mpr
  have hq : Continuous (fun q : Sp1 => q.1) := continuous_subtype_val
  have hc : Continuous (fun q : Sp1 => q.1 * iQ * star q.1) :=
    (hq.mul continuous_const).mul hq.star
  exact hc.subtype_mk hopf_mem

private lemma injective_hopf : Function.Injective hopfMap := by
  intro x y
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      intro h
      have hv : p.1 * iQ * star p.1 = q.1 * iQ * star q.1 := congrArg Subtype.val h
      let u := star p.1 * q.1
      have hu : u * star u = 1 := by
        rw [unit_iff]
        simp only [u, norm_mul, Quaternion.norm_star, (unit_iff _).mp p.2,
          (unit_iff _).mp q.2, one_mul]
      have hc : iQ * u = u * iQ := by
        have he := congrArg (fun z => star p.1 * z * q.1) hv
        simp only [mul_assoc, sp_inv q, mul_one] at he
        rw [← mul_assoc (star p.1) p.1, sp_inv, one_mul] at he
        simpa only [u, mul_assoc] using he
      have hj : u.imJ = 0 := by
        have ht := congrArg (fun z : Quaternion ℝ => z.imK) hc
        simp only [Quaternion.imK_mul] at ht
        simp [iQ] at ht
        linarith
      have hk : u.imK = 0 := by
        have ht := congrArg (fun z : Quaternion ℝ => z.imJ) hc
        simp only [Quaternion.imJ_mul] at ht
        simp [iQ] at ht
        linarith
      have hpu : p.1 * u = q.1 := by
        simp only [u, ← mul_assoc, p.2, one_mul]
      exact Quot.sound ⟨⟨u, hu, hj, hk⟩, hpu⟩

private lemma surjective_hopf : Function.Surjective hopfMap := by
  intro v
  by_cases hv : v.1 = -iQ
  · let q : Sp1 := ⟨jQ, by
      rw [Quaternion.self_mul_star, Quaternion.normSq_def']
      simp [jQ]⟩
    refine ⟨Quot.mk sp1Rel q, Subtype.ext ?_⟩
    change hopfVal q.1 = v.1
    rw [hv]
    change jQ * iQ * star jQ = -iQ
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg] <;> simp [iQ, jQ]
  let w := v.1 + iQ
  have hw : w ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_left h)
  have he : w * iQ = v.1 * w := by
    have hi : iQ * iQ = -1 := by
      ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul] <;> simp [iQ]
    have hs := v.2.2
    rw [Quaternion.star_eq_neg.mpr v.2.1, mul_neg, neg_eq_iff_eq_neg] at hs
    dsimp [w]
    rw [add_mul, mul_add, hi, hs, add_comm]
  let q := ‖w‖⁻¹ • w
  have hq : q * star q = 1 := by
    rw [unit_iff]
    simp [q, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hc : q * iQ = v.1 * q := by
    dsimp [q]
    rw [smul_mul_assoc, mul_smul_comm, he]
  refine ⟨Quot.mk sp1Rel ⟨q, hq⟩, Subtype.ext ?_⟩
  change q * iQ * star q = v.1
  rw [hc, mul_assoc, hq, mul_one]

private lemma compact_sp : CompactSpace Sp1 := by
  have hs : {q : Quaternion ℝ | q * star q = 1} = Metric.sphere (0 : Quaternion ℝ) 1 := by
    ext q
    simp [Metric.mem_sphere, unit_iff]
  have hc : IsCompact {q : Quaternion ℝ | q * star q = 1} := by
    rw [hs]
    exact isCompact_sphere _ _
  exact isCompact_iff_compactSpace.mp hc

private lemma part3 :
    ∃ e : Sp1ModU1 ≃ₜ PureUnitQuat, ∀ q : Sp1, (e (sp1QuotMap q)).1 = hopfVal q.1 := by
  have : CompactSpace Sp1 := compact_sp
  have : CompactSpace Sp1ModU1 := by
    rw [← isCompact_univ_iff]
    have hr : Set.range (sp1QuotMap : Sp1 → Sp1ModU1) = Set.univ :=
      Set.range_eq_univ.mpr Quot.exists_rep
    rw [← hr]
    exact isCompact_range sp1QuotMap.continuous
  have : T2Space PureUnitQuat := by unfold PureUnitQuat; infer_instance
  let e : Sp1ModU1 ≃ₜ PureUnitQuat :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective hopfMap ⟨injective_hopf, surjective_hopf⟩) continuous_hopf
  exact ⟨e, fun _ => rfl⟩

end
end BottProof

theorem OMA.solution : type_of% @OMA.S_mo_211961.main :=
  ⟨BottProof.part1, BottProof.part2, BottProof.part3⟩
