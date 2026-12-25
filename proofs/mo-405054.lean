import OMAStatements.S_mo_405054
import Mathlib

open OMA.S_mo_405054
open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA405054

lemma int_unit_eq (x y : ℤ) (h : x * y = 1) : x = 1 ∨ x = -1 :=
  Int.isUnit_iff.mp (IsUnit.of_mul_eq_one y h)

lemma laurent_C_mul_T_eq (ε k : ℤ) :
    LaurentPolynomial.C ε * LaurentPolynomial.T k = AddMonoidAlgebra.single k ε := by
  change AddMonoidAlgebra.single 0 ε * AddMonoidAlgebra.single k 1 = AddMonoidAlgebra.single k ε
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma laurent_single_mul_single (k₁ k₂ : ℤ) (c₁ c₂ : ℤ) :
    (AddMonoidAlgebra.single k₁ c₁ : LaurentPolynomial ℤ) * AddMonoidAlgebra.single k₂ c₂ =
      AddMonoidAlgebra.single (k₁ + k₂) (c₁ * c₂) :=
  AddMonoidAlgebra.single_mul_single k₁ k₂ c₁ c₂

lemma units_laurent (u : (LaurentPolynomial ℤ)ˣ) :
    ∃ (ε k : ℤ), (ε = 1 ∨ ε = -1) ∧
      u.val = LaurentPolynomial.C ε * LaurentPolynomial.T k ∧
      ∀ (ε' k' : ℤ), (ε' = 1 ∨ ε' = -1) →
        u.val = LaurentPolynomial.C ε' * LaurentPolynomial.T k' → ε' = ε ∧ k' = k := by
  let p : AddMonoidAlgebra ℤ ℤ := u.val
  let q : AddMonoidAlgebra ℤ ℤ := u.inv
  have hpq : p * q = 1 := u.val_inv
  have hp_ne : p.coeff.support.Nonempty := by
    by_contra h
    have hp0 : p = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact AddMonoidAlgebra.ext (Finsupp.ext fun x =>
        by simpa using DFunLike.congr_fun (Finsupp.support_eq_empty.mp h) x)
    rw [hp0, zero_mul] at hpq
    exact zero_ne_one hpq
  have hq_ne : q.coeff.support.Nonempty := by
    by_contra h
    have hq0 : q = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact AddMonoidAlgebra.ext (Finsupp.ext fun x =>
        by simpa using DFunLike.congr_fun (Finsupp.support_eq_empty.mp h) x)
    rw [hq0, mul_zero] at hpq
    exact zero_ne_one hpq
  let pMin := p.coeff.support.min' hp_ne
  let pMax := p.coeff.support.max' hp_ne
  let qMin := q.coeff.support.min' hq_ne
  let qMax := q.coeff.support.max' hq_ne
  have hsum_min : (p * q).coeff (pMin + qMin) = p.coeff pMin * q.coeff qMin := by
    rw [AddMonoidAlgebra.coeff_mul]
    have h1 : ∀ x ∈ p.coeff.support, ∀ y ∈ q.coeff.support, x + y = pMin + qMin → x = pMin ∧ y = qMin := by
      intro x hx y hy hxy
      have hx' : pMin ≤ x := Finset.min'_le _ _ hx
      have hy' : qMin ≤ y := Finset.min'_le _ _ hy
      constructor <;> omega
    rw [Finsupp.sum_eq_single pMin]
    · rw [Finsupp.sum_eq_single qMin]
      · simp
      · intro y hy hyne
        rw [if_neg (fun h => hyne (h1 pMin (Finset.min'_mem _ _) y (Finsupp.mem_support_iff.mpr hy) h).2)]
      · intro _; simp
    · intro x hx hxne
      apply Finset.sum_eq_zero; intro y hy
      dsimp only
      rw [if_neg (fun h => hxne (h1 x (Finsupp.mem_support_iff.mpr hx) y hy h).1)]
    · intro _; simp
  have hsum_max : (p * q).coeff (pMax + qMax) = p.coeff pMax * q.coeff qMax := by
    rw [AddMonoidAlgebra.coeff_mul]
    have h1 : ∀ x ∈ p.coeff.support, ∀ y ∈ q.coeff.support, x + y = pMax + qMax → x = pMax ∧ y = qMax := by
      intro x hx y hy hxy
      have hx' : x ≤ pMax := Finset.le_max' _ _ hx
      have hy' : y ≤ qMax := Finset.le_max' _ _ hy
      constructor <;> omega
    rw [Finsupp.sum_eq_single pMax]
    · rw [Finsupp.sum_eq_single qMax]
      · simp
      · intro y hy hyne
        rw [if_neg (fun h => hyne (h1 pMax (Finset.max'_mem _ _) y (Finsupp.mem_support_iff.mpr hy) h).2)]
      · intro _; simp
    · intro x hx hxne
      apply Finset.sum_eq_zero; intro y hy
      dsimp only
      rw [if_neg (fun h => hxne (h1 x (Finsupp.mem_support_iff.mpr hx) y hy h).1)]
    · intro _; simp
  have hmin_ne : (p * q).coeff (pMin + qMin) ≠ 0 := by
    rw [hsum_min]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
      (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
  have hmax_ne : (p * q).coeff (pMax + qMax) ≠ 0 := by
    rw [hsum_max]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _))
  rw [hpq] at hmin_ne hmax_ne
  have h1_zero : ∀ z : ℤ, (1 : AddMonoidAlgebra ℤ ℤ).coeff z ≠ 0 → z = 0 := by
    intro z hz
    by_contra hne
    apply hz
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ)).coeff z = 0
    exact Finsupp.single_eq_of_ne hne
  have hmin0 : pMin + qMin = 0 := h1_zero _ hmin_ne
  have hmax0 : pMax + qMax = 0 := h1_zero _ hmax_ne
  have hp_le : pMin ≤ pMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hq_le : qMin ≤ qMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hp_eq : pMin = pMax := by omega
  have hp_single : p = AddMonoidAlgebra.single pMin (p.coeff pMin) := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro z
    by_cases hz : z = pMin
    · subst hz; change p.coeff pMin = (Finsupp.single pMin (p.coeff pMin)) pMin
      rw [Finsupp.single_eq_same]
    · change p.coeff z = (Finsupp.single pMin (p.coeff pMin)) z
      rw [Finsupp.single_eq_of_ne hz]
      by_contra hne
      have hmem : z ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hne
      have hl := Finset.min'_le _ _ hmem
      have hu := Finset.le_max' _ _ hmem
      omega
  have hmul1 : p.coeff pMin * q.coeff qMin = 1 := by
    have := hsum_min
    rw [hpq, hmin0] at this
    have hone : (1 : AddMonoidAlgebra ℤ ℤ).coeff 0 = 1 := by
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ)).coeff 0 = 1
      exact Finsupp.single_eq_same
    rw [hone] at this; exact this.symm
  have hε : p.coeff pMin = 1 ∨ p.coeff pMin = -1 := int_unit_eq _ _ hmul1
  refine ⟨p.coeff pMin, pMin, hε, ?_, ?_⟩
  · rw [laurent_C_mul_T_eq]; exact hp_single
  · intro ε' k' hε' heq
    rw [laurent_C_mul_T_eq] at heq
    have h1 : (AddMonoidAlgebra.single pMin (p.coeff pMin) : AddMonoidAlgebra ℤ ℤ) =
        AddMonoidAlgebra.single k' ε' := hp_single.symm.trans heq
    have hne0 : p.coeff pMin ≠ 0 := by rcases hε with h | h <;> omega
    have hk : k' = pMin := by
      by_contra hne
      have := congrArg (fun f : AddMonoidAlgebra ℤ ℤ => f.coeff pMin) h1
      change (Finsupp.single pMin (p.coeff pMin)) pMin = (Finsupp.single k' ε') pMin at this
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at this
      exact hne0 this
    subst hk
    have hεeq := congrArg (fun f : AddMonoidAlgebra ℤ ℤ => f.coeff pMin) h1
    change (Finsupp.single pMin (p.coeff pMin)) pMin = (Finsupp.single pMin ε') pMin at hεeq
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at hεeq
    exact ⟨hεeq.symm, rfl⟩

lemma ringEquiv_laurent (φ : LaurentPolynomial ℤ ≃+* LaurentPolynomial ℤ) :
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (φ (LaurentPolynomial.T 1) = LaurentPolynomial.C ε * LaurentPolynomial.T 1 ∨
       φ (LaurentPolynomial.T 1) = LaurentPolynomial.C ε * LaurentPolynomial.T (-1))) ∧
    (φ (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 → φ = RingEquiv.refl (LaurentPolynomial ℤ)) := by
  have hTmul0 : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) = (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hTmul0' : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) = (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  let uT : (LaurentPolynomial ℤ)ˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), hTmul0, hTmul0'⟩
  let uIm : (LaurentPolynomial ℤ)ˣ := Units.map φ.toMonoidHom uT
  obtain ⟨ε, k, hε, hval, _⟩ := units_laurent uIm
  have hφT : φ (LaurentPolynomial.T 1) = LaurentPolynomial.C ε * LaurentPolynomial.T k := hval
  have hφTinv : φ (LaurentPolynomial.T (-1)) = LaurentPolynomial.C ε * LaurentPolynomial.T (-k) := by
    have hmul : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, hTmul0, map_one]
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hinv : (LaurentPolynomial.C ε * LaurentPolynomial.T k) *
        (LaurentPolynomial.C ε * LaurentPolynomial.T (-k)) = 1 := by
      rw [laurent_C_mul_T_eq, laurent_C_mul_T_eq, laurent_single_mul_single, hε2, add_neg_cancel]
      rfl
    calc φ (LaurentPolynomial.T (-1))
        = (LaurentPolynomial.C ε * LaurentPolynomial.T (-k)) *
            ((LaurentPolynomial.C ε * LaurentPolynomial.T k) * φ (LaurentPolynomial.T (-1))) := by
              rw [← mul_assoc, mul_comm (LaurentPolynomial.C ε * LaurentPolynomial.T (-k)), hinv, one_mul]
      _ = (LaurentPolynomial.C ε * LaurentPolynomial.T (-k)) * 1 := by rw [← hφT, hmul]
      _ = LaurentPolynomial.C ε * LaurentPolynomial.T (-k) := mul_one _
  have hpow : ∀ n : ℤ, φ (LaurentPolynomial.T n) = LaurentPolynomial.C (ε ^ n.natAbs) * LaurentPolynomial.T (k * n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show (m : ℤ) + 1 = m + 1 from rfl, LaurentPolynomial.T_add, map_mul, ih, hφT]
      rw [laurent_C_mul_T_eq, laurent_C_mul_T_eq, laurent_C_mul_T_eq, laurent_single_mul_single]
      have hna : ((m : ℤ) + 1).natAbs = m + 1 := by omega
      simp only [hna, Int.natAbs_natCast, pow_succ, mul_add, mul_one]
    | pred m ih =>
      rw [show -(m : ℤ) - 1 = (-m) + (-1) from by omega, LaurentPolynomial.T_add, map_mul, ih, hφTinv]
      rw [laurent_C_mul_T_eq, laurent_C_mul_T_eq, laurent_C_mul_T_eq, laurent_single_mul_single]
      have hna : (-(m : ℤ) + -1).natAbs = m + 1 := by omega
      have hnm : (-(m : ℤ)).natAbs = m := by omega
      rw [hna, hnm, pow_succ]
      congr 1; ring
  have hk_unit : k = 1 ∨ k = -1 := by
    let uIm' : (LaurentPolynomial ℤ)ˣ := Units.map φ.symm.toMonoidHom uT
    obtain ⟨δ, l, _, hval', _⟩ := units_laurent uIm'
    have hval'' : φ.symm (LaurentPolynomial.T 1) = LaurentPolynomial.C δ * LaurentPolynomial.T l := hval'
    have hback : φ (φ.symm (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1 := φ.apply_symm_apply _
    rw [hval'', map_mul, show LaurentPolynomial.C δ = (δ : LaurentPolynomial ℤ) from by simp,
      map_intCast, show (δ : LaurentPolynomial ℤ) = LaurentPolynomial.C δ from by simp, hpow l] at hback
    have hmul_eq : LaurentPolynomial.C (δ * ε ^ l.natAbs) * LaurentPolynomial.T (k * l) =
        LaurentPolynomial.C 1 * LaurentPolynomial.T 1 := by
      simpa [← mul_assoc, ← map_mul] using hback
    have hdeg := congrArg (fun f : AddMonoidAlgebra ℤ ℤ => f.coeff 1) hmul_eq
    rw [laurent_C_mul_T_eq, laurent_C_mul_T_eq] at hdeg
    change (Finsupp.single (k * l) (δ * ε ^ l.natAbs)) 1 = (Finsupp.single (1 : ℤ) (1 : ℤ)) 1 at hdeg
    rw [Finsupp.single_eq_same] at hdeg
    have hkl : k * l = 1 := by
      by_contra hne
      rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hdeg
      exact zero_ne_one hdeg
    exact int_unit_eq k l hkl
  refine ⟨⟨ε, hε, ?_⟩, ?_⟩
  · rcases hk_unit with rfl | rfl
    · exact Or.inl hφT
    · exact Or.inr hφT
  · intro hT1
    apply RingEquiv.ext; intro x
    have hpow1 : ∀ n : ℤ, φ (LaurentPolynomial.T n) = LaurentPolynomial.T n := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih => rw [LaurentPolynomial.T_add, map_mul, ih, hT1, ← LaurentPolynomial.T_add]
      | pred m ih =>
        have hTneg1 : φ (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-1) := by
          have hm : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
            rw [← map_mul, hTmul0, map_one]
          rw [hT1] at hm
          calc φ (LaurentPolynomial.T (-1))
              = LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 * φ (LaurentPolynomial.T (-1))) := by
                  rw [← mul_assoc, hTmul0', one_mul]
            _ = LaurentPolynomial.T (-1) := by rw [hm, mul_one]
        rw [show -(m : ℤ) - 1 = (-m) + (-1) from by omega, LaurentPolynomial.T_add, map_mul, ih, hTneg1,
          ← LaurentPolynomial.T_add]
    have hx : φ.toRingHom = RingHom.id (LaurentPolynomial ℤ) := by
      apply AddMonoidAlgebra.ringHom_ext'
      · ext n; simp
      · apply MonoidHom.ext; intro n
        exact hpow1 (Multiplicative.toAdd n)
    exact DFunLike.congr_fun hx x

lemma yoneda_ring_iso (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasTerminal C]
    (R₁ R₂ : C) (S₁ : CommRingObj C R₁) (S₂ : CommRingObj C R₂)
    (α : yoneda.obj R₁ ≅ yoneda.obj R₂)
    (hadd : ∀ (X : C) (a b : X ⟶ R₁),
      α.hom.app (op X) (prod.lift a b ≫ S₁.add) =
        prod.lift (α.hom.app (op X) a) (α.hom.app (op X) b) ≫ S₂.add)
    (hmul : ∀ (X : C) (a b : X ⟶ R₁),
      α.hom.app (op X) (prod.lift a b ≫ S₁.mul) =
        prod.lift (α.hom.app (op X) a) (α.hom.app (op X) b) ≫ S₂.mul)
    (hneg : ∀ (X : C) (a : X ⟶ R₁),
      α.hom.app (op X) (a ≫ S₁.neg) = (α.hom.app (op X) a) ≫ S₂.neg)
    (hzero : ∀ (X : C), α.hom.app (op X) (terminal.from X ≫ S₁.zero) = terminal.from X ≫ S₂.zero)
    (hone : ∀ (X : C), α.hom.app (op X) (terminal.from X ≫ S₁.one) = terminal.from X ≫ S₂.one) :
    ∃! (e : R₁ ≅ R₂), IsCommRingObjHom S₁ S₂ e.hom ∧ IsCommRingObjHom S₂ S₁ e.inv ∧
      (∀ (X : C) (a : X ⟶ R₁), α.hom.app (op X) a = a ≫ e.hom) := by
  let f : R₁ ⟶ R₂ := α.hom.app (op R₁) (𝟙 R₁)
  let g : R₂ ⟶ R₁ := α.inv.app (op R₂) (𝟙 R₂)
  have hf_nat : ∀ (X : C) (a : X ⟶ R₁), α.hom.app (op X) a = a ≫ f := fun X a => by
    have hnat := ConcreteCategory.congr_hom (α.hom.naturality a.op) (𝟙 R₁)
    simpa [f] using hnat
  have hg_nat : ∀ (X : C) (b : X ⟶ R₂), α.inv.app (op X) b = b ≫ g := fun X b => by
    have hnat := ConcreteCategory.congr_hom (α.inv.naturality b.op) (𝟙 R₂)
    simpa [g] using hnat
  have hfg : f ≫ g = 𝟙 R₁ := by
    have := congrArg (fun η : yoneda.obj R₁ ⟶ yoneda.obj R₁ => η.app (op R₁) (𝟙 R₁)) α.hom_inv_id
    dsimp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at this
    rwa [hg_nat] at this
  have hgf : g ≫ f = 𝟙 R₂ := by
    have := congrArg (fun η : yoneda.obj R₂ ⟶ yoneda.obj R₂ => η.app (op R₂) (𝟙 R₂)) α.inv_hom_id
    dsimp only [NatTrans.comp_app, NatTrans.id_app, types_comp_apply, types_id_apply] at this
    rwa [hf_nat] at this
  let e : R₁ ≅ R₂ := ⟨f, g, hfg, hgf⟩
  have hhom_add : S₁.add ≫ f = prod.map f f ≫ S₂.add := by
    have h := hadd (R₁ ⨯ R₁) prod.fst prod.snd
    rw [prod.lift_fst_snd, Category.id_comp, hf_nat, hf_nat, hf_nat] at h
    have hlift : prod.lift (prod.fst ≫ f) (prod.snd ≫ f) = prod.map f f := by
      apply prod.hom_ext <;> simp
    rwa [hlift] at h
  have hhom_mul : S₁.mul ≫ f = prod.map f f ≫ S₂.mul := by
    have h := hmul (R₁ ⨯ R₁) prod.fst prod.snd
    rw [prod.lift_fst_snd, Category.id_comp, hf_nat, hf_nat, hf_nat] at h
    have hlift : prod.lift (prod.fst ≫ f) (prod.snd ≫ f) = prod.map f f := by
      apply prod.hom_ext <;> simp
    rwa [hlift] at h
  have hhom_neg : S₁.neg ≫ f = f ≫ S₂.neg := by
    have h := hneg R₁ (𝟙 R₁)
    rw [Category.id_comp, hf_nat] at h
    exact h
  have hhom_zero : S₁.zero ≫ f = S₂.zero := by
    have h := hzero (⊤_ C)
    rw [terminal.hom_ext (terminal.from (⊤_ C)) (𝟙 (⊤_ C)), Category.id_comp, Category.id_comp, hf_nat] at h
    exact h
  have hhom_one : S₁.one ≫ f = S₂.one := by
    have h := hone (⊤_ C)
    rw [terminal.hom_ext (terminal.from (⊤_ C)) (𝟙 (⊤_ C)), Category.id_comp, Category.id_comp, hf_nat] at h
    exact h
  have hmap_gf : prod.map g g ≫ prod.map f f = 𝟙 (R₂ ⨯ R₂) := by
    apply prod.hom_ext <;> simp [hgf]
  have hinv_add : S₂.add ≫ g = prod.map g g ≫ S₁.add := by
    have h := congrArg (fun k => k ≫ g) hhom_add
    have h2 : prod.map g g ≫ (S₁.add ≫ f) ≫ g = prod.map g g ≫ (prod.map f f ≫ S₂.add) ≫ g := by
      simpa [Category.assoc] using congrArg (fun k => prod.map g g ≫ k) h
    have hL : prod.map g g ≫ (S₁.add ≫ f) ≫ g = prod.map g g ≫ S₁.add := by
      rw [Category.assoc, hfg, Category.comp_id]
    have hR : prod.map g g ≫ (prod.map f f ≫ S₂.add) ≫ g = S₂.add ≫ g := by
      rw [← Category.assoc (prod.map g g), ← Category.assoc (prod.map g g), hmap_gf, Category.id_comp]
    exact (hL.symm.trans (h2.trans hR)).symm
  have hinv_mul : S₂.mul ≫ g = prod.map g g ≫ S₁.mul := by
    have h := congrArg (fun k => k ≫ g) hhom_mul
    have h2 : prod.map g g ≫ (S₁.mul ≫ f) ≫ g = prod.map g g ≫ (prod.map f f ≫ S₂.mul) ≫ g := by
      simpa [Category.assoc] using congrArg (fun k => prod.map g g ≫ k) h
    have hL : prod.map g g ≫ (S₁.mul ≫ f) ≫ g = prod.map g g ≫ S₁.mul := by
      rw [Category.assoc, hfg, Category.comp_id]
    have hR : prod.map g g ≫ (prod.map f f ≫ S₂.mul) ≫ g = S₂.mul ≫ g := by
      rw [← Category.assoc (prod.map g g), ← Category.assoc (prod.map g g), hmap_gf, Category.id_comp]
    exact (hL.symm.trans (h2.trans hR)).symm
  have hinv_neg : S₂.neg ≫ g = g ≫ S₁.neg := by
    have h := congrArg (fun k => g ≫ k ≫ g) hhom_neg
    simp only [Category.assoc, hfg, Category.comp_id] at h
    rw [← Category.assoc g f, hgf, Category.id_comp] at h
    exact h.symm
  have hinv_zero : S₂.zero ≫ g = S₁.zero := by
    have h := congrArg (fun k => k ≫ g) hhom_zero
    simp only [Category.assoc, hfg, Category.comp_id] at h
    exact h.symm
  have hinv_one : S₂.one ≫ g = S₁.one := by
    have h := congrArg (fun k => k ≫ g) hhom_one
    simp only [Category.assoc, hfg, Category.comp_id] at h
    exact h.symm
  refine ⟨e, ⟨⟨hhom_add, hhom_mul, hhom_neg, hhom_zero, hhom_one⟩,
    ⟨hinv_add, hinv_mul, hinv_neg, hinv_zero, hinv_one⟩, hf_nat⟩, fun e' ⟨_, _, he'⟩ => ?_⟩
  apply Iso.ext
  have := he' R₁ (𝟙 R₁)
  rw [Category.id_comp] at this
  exact this.symm

lemma ring_obj_eq (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasTerminal C]
    (R : C) (S₁ S₂ : CommRingObj C R)
    (hadd : ∀ {X : C} (a b : X ⟶ R), prod.lift a b ≫ S₁.add = prod.lift a b ≫ S₂.add)
    (hmul : ∀ {X : C} (a b : X ⟶ R), prod.lift a b ≫ S₁.mul = prod.lift a b ≫ S₂.mul)
    (hneg : ∀ {X : C} (a : X ⟶ R), a ≫ S₁.neg = a ≫ S₂.neg)
    (hzero : S₁.zero = S₂.zero) (hone : S₁.one = S₂.one) : S₁ = S₂ := by
  have ha : S₁.add = S₂.add := by
    have := hadd (prod.fst : R ⨯ R ⟶ R) prod.snd
    rwa [prod.lift_fst_snd, Category.id_comp, Category.id_comp] at this
  have hm : S₁.mul = S₂.mul := by
    have := hmul (prod.fst : R ⨯ R ⟶ R) prod.snd
    rwa [prod.lift_fst_snd, Category.id_comp, Category.id_comp] at this
  have hn : S₁.neg = S₂.neg := by
    have := hneg (𝟙 R)
    rwa [Category.id_comp, Category.id_comp] at this
  cases S₁; cases S₂
  dsimp only at ha hm hn hzero hone
  subst ha; subst hm; subst hn; subst hzero; subst hone; rfl

end OMA405054

theorem OMA.solution : type_of% @OMA.S_mo_405054.main :=
  ⟨OMA405054.units_laurent, OMA405054.ringEquiv_laurent, OMA405054.yoneda_ring_iso, OMA405054.ring_obj_eq⟩
