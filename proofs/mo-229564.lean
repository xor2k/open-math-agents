import OMAStatements.S_mo_229564
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_229564

variable {k : Type*} [CommRing k]

lemma hom_odd {d : ℤ} {f : MvPolynomial (Fin 2) k} (h : IsHomPoly d f) (hd : ¬ Even d) :
    f = 0 := by
  by_contra hf
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hf
  exact hd ⟨(s 1 : ℤ), by have := h s hs; omega⟩

lemma homU_odd {d : ℤ} {f : Polynomial k} (h : IsHomUPoly d f) (hd : ¬ Even d) :
    f = 0 := by
  by_contra hf
  obtain ⟨s, hs⟩ := Polynomial.support_nonempty.mpr hf
  exact hd ⟨(s : ℤ), by have := h s hs; omega⟩

lemma hom_mul {d e : ℤ} {f g : MvPolynomial (Fin 2) k} (hf : IsHomPoly d f)
    (hg : IsHomPoly e g) : IsHomPoly (d + e) (f * g) := by
  classical
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hs)
  have h1 := hf a ha
  have h2 := hg b hb
  simp only [Finsupp.add_apply]
  push_cast
  omega

lemma homU_mul {d e : ℤ} {f g : Polynomial k} (hf : IsHomUPoly d f)
    (hg : IsHomUPoly e g) : IsHomUPoly (d + e) (f * g) := by
  intro s hs
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hs
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have h1 := hf a (Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h2 := hg b (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  simp only at this
  omega

lemma hom_X1 : IsHomPoly 2 (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) := by
  classical
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X'] at hs
  have : Finsupp.single 1 1 = s := by by_contra h; simp [h] at hs
  subst this
  simp

lemma hom_pderiv {d : ℤ} {f : MvPolynomial (Fin 2) k} (hf : IsHomPoly d f) :
    IsHomPoly d (MvPolynomial.pderiv 0 f) := by
  classical
  intro s hs
  rw [MvPolynomial.mem_support_iff, f.as_sum, map_sum, MvPolynomial.coeff_sum] at hs
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial] at hne
  have : t - Finsupp.single 0 1 = s := by by_contra h; simp [h] at hne
  subst this
  have := hf t ht
  simpa using this

lemma hom_aeval {d : ℤ} {f : MvPolynomial (Fin 2) k} (hf : IsHomPoly d f) :
    IsHomUPoly d (MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X] f) := by
  intro b hb
  rw [Polynomial.mem_support_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finset_sum_coeff] at hb
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have := hf t ht
  have hb : b = t 1 := by
    by_contra h
    apply hne
    rw [Fin.prod_univ_two]
    rcases Nat.eq_zero_or_pos (t 0) with h0 | h0
    · simp [h0, Polynomial.algebraMap_eq, Polynomial.coeff_X_pow, h]
    · simp [zero_pow h0.ne']
  rw [hb]; exact this

lemma homU_zero (d : ℤ) : IsHomUPoly d (0 : Polynomial k) := by intro b hb; simp at hb
lemma hom_zero (d : ℤ) : IsHomPoly d (0 : MvPolynomial (Fin 2) k) := by intro b hb; simp at hb

lemma homU_zero_const {p : Polynomial k} (h : IsHomUPoly 0 p) : p = Polynomial.C (p.eval 0) := by
  ext n
  rw [Polynomial.coeff_C, ← Polynomial.coeff_zero_eq_eval_zero]
  split_ifs with hn
  · rw [hn]
  · by_contra hne
    have := h n (Polynomial.mem_support_iff.mpr hne)
    omega

lemma diff_x : diffAu (xVar (k := k)) = uVar * yVar := by
  apply TrivSqZeroExt.ext <;> simp [diffAu, xVar, uVar, yVar]

lemma embedX : embedU (Polynomial.X : Polynomial k) = uVar := by simp [embedU, uVar]

lemma part1 :
    (diffAu (xVar (k := k)) = uVar * yVar ∧
     diffAu (yVar (k := k)) = 0 ∧
     diffAu (uVar (k := k)) = 0 ∧
     (∀ a : Au k, diffAu (uVar * a) = uVar * diffAu a) ∧
     (∀ d : ℤ, ∀ a : Au k, IsHomAu d a → IsHomAu (d + 1) (diffAu a)) ∧
     (∀ a : Au k, diffAu (diffAu a) = 0) ∧
     (∀ d : ℤ, ∀ a b : Au k, IsHomAu d a →
       diffAu (a * b) = diffAu a * b + (if Even d then (1 : ℤ) else -1) • (a * diffAu b)) ∧
     (∀ a : Au k, evalUZeroAu (diffAu a) = 0)) := by
  refine ⟨diff_x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply TrivSqZeroExt.ext <;> simp [diffAu, yVar]
  · apply TrivSqZeroExt.ext <;> simp [diffAu, uVar, MvPolynomial.pderiv_X]
  · intro a
    apply TrivSqZeroExt.ext
    · simp [diffAu, uVar, MvPolynomial.pderiv_X]
    · simp [diffAu, uVar, MvPolynomial.pderiv_X]
      try ring
  · intro d a ha
    refine ⟨by simpa [diffAu] using hom_zero _, ?_⟩
    have := hom_mul hom_X1 (hom_pderiv ha.1)
    rw [show d + 1 + 1 = 2 + d by ring]
    simpa [diffAu] using this
  · intro a
    apply TrivSqZeroExt.ext <;> simp [diffAu]
  · intro d a b ha
    split_ifs with hd
    · apply TrivSqZeroExt.ext
      · simp [diffAu]
      · simp [diffAu]; ring
    · have h0 := hom_odd ha.1 hd
      apply TrivSqZeroExt.ext <;> simp [diffAu, h0]
  · intro a
    apply TrivSqZeroExt.ext <;> simp [diffAu, evalUZeroAu]

lemma key [Nontrivial k] (act : Module (Au k) (Mu k))
    (hy : act.smul (yVar (k := k)) (1 : Mu k) = TrivSqZeroExt.inr 1)
    (hp : ∀ p : Polynomial k, ∀ m : Mu k,
      act.smul (embedU p) m = TrivSqZeroExt.inl (p * m.fst) + TrivSqZeroExt.inr (p * m.snd))
    (h : act.smul (diffAu (xVar (k := k))) (1 : Mu k) = 0) : False := by
  rw [diff_x] at h
  have h2 : act.smul (uVar * yVar : Au k) (1 : Mu k) = act.smul uVar (act.smul yVar 1) :=
    act.mul_smul _ _ _
  rw [h2, hy, ← embedX, hp] at h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

lemma part2 [Nontrivial k] :
    ¬ ∃ (act : Module (Au k) (Mu k)) (dM : Mu k →ₗ[k] Mu k), ExtendsGraded act dM := by
  rintro ⟨act, dM, -, hp, hg, hx, hy, hd, hL⟩
  have h1 : IsHomMu 0 (1 : Mu k) := by
    refine ⟨?_, by simpa using homU_zero _⟩
    intro b hb
    by_contra hne
    have : b ≠ 0 := by omega
    simp [Polynomial.coeff_one, this] at hb
  have hxh : IsHomAu 0 (xVar (k := k)) := by
    classical
    refine ⟨?_, by simpa [xVar] using hom_zero _⟩
    intro s hs
    simp only [xVar, TrivSqZeroExt.fst_inl] at hs
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X'] at hs
    have : Finsupp.single 0 1 = s := by by_contra h; simp [h] at hs
    subst this
    simp
  have hyh : IsHomAu (-1) (yVar (k := k)) := by
    classical
    refine ⟨by simpa [yVar] using hom_zero _, ?_⟩
    intro s hs
    simp only [yVar, TrivSqZeroExt.snd_inr] at hs
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hs
    have : 0 = s := by by_contra h; simp [h] at hs
    subst this
    simp
  have gx := hg _ _ _ _ hxh h1
  have gy := hg _ _ _ _ hyh h1
  have ex : act.smul (xVar (k := k)) (1 : Mu k) = 0 := by
    apply TrivSqZeroExt.ext
    · rw [homU_zero_const gx.1]
      have := congrArg TrivSqZeroExt.fst hx
      simp [evalUZeroMu] at this
      simp [this]
    · rw [homU_odd gx.2 (by decide)]; rfl
  have ey : act.smul (yVar (k := k)) (1 : Mu k) = TrivSqZeroExt.inr 1 := by
    apply TrivSqZeroExt.ext
    · rw [homU_odd gy.1 (by decide)]; rfl
    · rw [homU_zero_const gy.2]
      have := congrArg TrivSqZeroExt.snd hy
      simp [evalUZeroMu] at this
      simp [this]
  have hd1 := homU_odd (hd _ _ h1).1 (by decide)
  have e1 : dM 1 = act.smul (embedU (dM 1).snd * yVar) (1 : Mu k) := by
    have h2 : act.smul (embedU (dM 1).snd * yVar : Au k) (1 : Mu k)
      = act.smul (embedU (dM 1).snd) (act.smul yVar 1) := act.mul_smul _ _ _
    rw [h2, ey, hp]
    apply TrivSqZeroExt.ext
    · rw [hd1]; simp
    · simp
  have e2 : act.smul (xVar (k := k)) (dM 1) = 0 := by
    rw [e1]
    generalize (embedU (dM 1).snd * yVar : Au k) = z
    have h2 : act.smul (xVar * z : Au k) (1 : Mu k) = act.smul xVar (act.smul z 1) :=
      act.mul_smul _ _ _
    have h3 : act.smul (z * xVar : Au k) (1 : Mu k) = act.smul z (act.smul xVar 1) :=
      act.mul_smul _ _ _
    rw [← h2, mul_comm, h3, ex]
    exact act.smul_zero _
  rw [ex, e2, map_zero, add_zero] at hL
  exact key act ey hp hL.symm

lemma part3 [Nontrivial k] :
    ¬ ∃ (act : Module (Au k) (Mu k)) (dM : Mu k →+ Mu k), ExtendsUngraded act dM := by
  rintro ⟨act, dM, hx, hy, hp, hL⟩
  rw [hx, hx, map_zero, add_zero] at hL
  exact key act hy hp hL.symm

noncomputable def fstA (k : Type*) [CommRing k] : Au k →+* MvPolynomial (Fin 2) k :=
  (TrivSqZeroExt.fstHom (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)
    (MvPolynomial (Fin 2) k)).toRingHom

lemma part4a : ∃ (act1 : Module (Au k) (MvPolynomial (Fin 2) k)),
      IsGradedDGMod (IsHomPoly (k := k)) act1 0 ∧
      act1.smul (yVar (k := k)) (1 : MvPolynomial (Fin 2) k) = 0 ∧
      act1.smul (xVar (k := k)) (1 : MvPolynomial (Fin 2) k) = MvPolynomial.X 0 := by
  have hs : ∀ (a : Au k) (m : MvPolynomial (Fin 2) k),
    (Module.compHom (MvPolynomial (Fin 2) k) (fstA k)).smul a m = a.fst * m := fun a m => rfl
  refine ⟨Module.compHom _ (fstA k), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c m
    rw [hs, MvPolynomial.smul_eq_C_mul]; rfl
  · intro d e a m ha hm
    rw [hs]; exact hom_mul ha.1 hm
  · intro d m _; exact hom_zero _
  · intro m; rfl
  · intro d a m _
    rw [LinearMap.zero_apply, LinearMap.zero_apply, hs (diffAu a), hs a 0]
    simp [diffAu]
  · rw [hs]; simp [yVar]
  · rw [hs]; simp [xVar]

lemma part4b : ∃ (act2 : Module (Au k) (Polynomial k)),
      IsGradedDGMod (IsHomUPoly (k := k)) act2 0 ∧
      act2.smul (xVar (k := k)) (1 : Polynomial k) = 0 ∧
      act2.smul (yVar (k := k)) (1 : Polynomial k) = 0 ∧
      act2.smul (uVar (k := k)) (1 : Polynomial k) = Polynomial.X := by
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval ![(0 : Polynomial k), Polynomial.X]
  have hs : ∀ (a : Au k) (m : Polynomial k),
    (Module.compHom (Polynomial k) (φ.toRingHom.comp (fstA k))).smul a m = φ a.fst * m :=
      fun a m => rfl
  refine ⟨Module.compHom _ (φ.toRingHom.comp (fstA k)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro c m
    rw [hs, Algebra.smul_def, ← φ.commutes c]; rfl
  · intro d e a m ha hm
    rw [hs]; exact homU_mul (hom_aeval ha.1) hm
  · intro d m _; exact homU_zero _
  · intro m; rfl
  · intro d a m _
    rw [LinearMap.zero_apply, LinearMap.zero_apply, hs (diffAu a), hs a 0]
    simp [diffAu]
  · rw [hs]; simp [xVar, φ]
  · rw [hs]; simp [yVar]
  · rw [hs]; simp [uVar, φ]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_229564.main := by
  intro k _ _
  exact ⟨OMA_Helpers.part1, OMA_Helpers.part2, OMA_Helpers.part3,
    OMA_Helpers.part4a, OMA_Helpers.part4b⟩
