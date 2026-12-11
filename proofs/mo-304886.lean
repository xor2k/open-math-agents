import OMAStatements.S_mo_304886
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.Mo304886Helper

open OMA.S_mo_304886

private lemma inner_zero_right {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (ξ : V) : H.inner ξ 0 = 0 := by
  rw [H.inner_symm]
  simpa using H.inner_smul_left 0 0 ξ

private lemma inner_neg_left {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (ξ v : V) : H.inner (-ξ) v = -H.inner ξ v := by
  simpa using H.inner_smul_left (-1) ξ v

private lemma le_conj {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (y : M) (ξ : V) :
    ((H.inner ξ (H.log y) - F y : ℝ) : EReal) ≤ fenchelConj H F ξ :=
  le_iSup (fun z : M => ((H.inner ξ (H.log z) - F z : ℝ) : EReal)) y

private lemma le_biconj {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) (ξ : V) :
    (H.inner ξ (H.log x) : EReal) - fenchelConj H F ξ ≤ fenchelBiconj H F x :=
  le_iSup (fun η : V => (H.inner η (H.log x) : EReal) - fenchelConj H F η) ξ

private lemma fenchel_young {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (y : M) (ξ : V) :
    (H.inner ξ (H.log y) : EReal) ≤ (F y : EReal) + fenchelConj H F ξ := by
  have h := add_le_add_right (le_conj H F y ξ) (F y : EReal)
  rw [← EReal.coe_add, add_sub_cancel] at h
  exact h

private lemma subgrad_iff {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (ξ : V) :
    fenchelConj H F ξ = ((-F H.p : ℝ) : EReal) ↔ IsSubgradient H F ξ := by
  constructor
  · intro h y
    have hy := le_conj H F y ξ
    rw [h, EReal.coe_le_coe_iff] at hy
    linarith
  · intro h
    refine le_antisymm (iSup_le fun y => EReal.coe_le_coe_iff.mpr ?_) ?_
    · have hy := h y
      linarith
    · simpa only [H.log_p, inner_zero_right H, zero_sub] using le_conj H F H.p ξ

private lemma conj_mono {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F G : M → ℝ)
    (hFG : ∀ y : M, F y ≤ G y) (ξ : V) :
    fenchelConj H G ξ ≤ fenchelConj H F ξ :=
  iSup_mono fun y => EReal.coe_le_coe_iff.mpr (sub_le_sub_left (hFG y) _)

private lemma conj_convex {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ)
    (ξ₁ ξ₂ : V) (t a₁ a₂ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : fenchelConj H F ξ₁ ≤ (a₁ : EReal))
    (h2 : fenchelConj H F ξ₂ ≤ (a₂ : EReal)) :
    fenchelConj H F (t • ξ₁ + (1 - t) • ξ₂) ≤ ((t * a₁ + (1 - t) * a₂ : ℝ) : EReal) := by
  refine iSup_le fun y => EReal.coe_le_coe_iff.mpr ?_
  have h1y := EReal.coe_le_coe_iff.mp ((le_conj H F y ξ₁).trans h1)
  have h2y := EReal.coe_le_coe_iff.mp ((le_conj H F y ξ₂).trans h2)
  have h1t := mul_le_mul_of_nonneg_left h1y ht0
  have h2t := mul_le_mul_of_nonneg_left h2y (sub_nonneg.mpr ht1)
  rw [H.inner_add_left, H.inner_smul_left, H.inner_smul_left]
  nlinarith only [h1t, h2t]

private lemma biconj_le {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) :
    fenchelBiconj H F x ≤ (F x : EReal) :=
  iSup_le fun ξ => EReal.sub_le_of_le_add (fenchel_young H F x ξ)

private lemma biconj_at_p {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (h : ∃ ξ : V, IsSubgradient H F ξ) :
    fenchelBiconj H F H.p = (F H.p : EReal) := by
  refine le_antisymm (biconj_le H F H.p) ?_
  obtain ⟨ξ, hξ⟩ := h
  have hle := le_biconj H F H.p ξ
  rw [H.log_p, inner_zero_right H, (subgrad_iff H F ξ).mpr hξ, ← EReal.coe_sub,
    zero_sub, neg_neg] at hle
  exact hle

private lemma weak_duality {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F G : M → ℝ) (x : M) (ξ : V) :
    (-fenchelConj H F ξ) + (-fenchelConj H G (-ξ)) ≤ ((F x + G x : ℝ) : EReal) := by
  have h1 := le_conj H F x ξ
  have h2 := le_conj H G x (-ξ)
  rw [inner_neg_left H] at h2
  have h := add_le_add (EReal.neg_le_neg_iff.mpr h1) (EReal.neg_le_neg_iff.mpr h2)
  rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add] at h
  apply h.trans
  apply EReal.coe_le_coe_iff.mpr
  linarith

private lemma posReal_conj (ξ : ℝ) :
    fenchelConj posRealHadamard halfLogSq ξ = ((ξ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y => EReal.coe_le_coe_iff.mpr ?_
    change ξ * Real.log y.1 - (Real.log y.1) ^ 2 / 2 ≤ ξ ^ 2 / 2
    nlinarith [sq_nonneg (ξ - Real.log y.1)]
  · have h := le_conj posRealHadamard halfLogSq (posRealHadamard.exp ξ) ξ
    have hval : posRealHadamard.inner ξ (posRealHadamard.log (posRealHadamard.exp ξ)) -
        halfLogSq (posRealHadamard.exp ξ) = ξ ^ 2 / 2 := by
      change ξ * Real.log (Real.exp ξ) - (Real.log (Real.exp ξ)) ^ 2 / 2 = ξ ^ 2 / 2
      rw [Real.log_exp]
      ring
    rwa [hval] at h

private lemma posReal_biconj (x : {x : ℝ // 0 < x}) :
    fenchelBiconj posRealHadamard halfLogSq x = (halfLogSq x : EReal) := by
  refine le_antisymm (biconj_le posRealHadamard halfLogSq x) ?_
  have h := le_biconj posRealHadamard halfLogSq x (Real.log x.1)
  rw [posReal_conj (Real.log x.1), ← EReal.coe_sub] at h
  have hval : posRealHadamard.inner (Real.log x.1) (posRealHadamard.log x) -
      (Real.log x.1) ^ 2 / 2 = halfLogSq x := by
    change Real.log x.1 * Real.log x.1 - (Real.log x.1) ^ 2 / 2 = (Real.log x.1) ^ 2 / 2
    ring
  rwa [hval] at h

end OMA.Mo304886Helper

theorem OMA.solution : type_of% @OMA.S_mo_304886.main := by
  refine ⟨fun H F G => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact OMA.Mo304886Helper.fenchel_young H F
  · exact OMA.Mo304886Helper.subgrad_iff H F
  · exact OMA.Mo304886Helper.conj_mono H F G
  · exact OMA.Mo304886Helper.conj_convex H F
  · exact OMA.Mo304886Helper.biconj_le H F
  · exact OMA.Mo304886Helper.biconj_at_p H F
  · exact OMA.Mo304886Helper.weak_duality H F G
  · exact OMA.Mo304886Helper.posReal_conj
  · exact OMA.Mo304886Helper.posReal_biconj
