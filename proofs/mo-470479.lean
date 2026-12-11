import OMAStatements.S_mo_470479
import Mathlib.FieldTheory.Separable

namespace OMA.S_mo_470479_Proof

private lemma part1 (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ t : K, OMA.S_mo_470479.nodalCubic K (OMA.S_mo_470479.nodalNorm t)) ∧
    (∀ p : K × K, OMA.S_mo_470479.nodalCubic K p → p ≠ (0, 0) →
      ∃! t : K, OMA.S_mo_470479.nodalNorm t = p) ∧
    (∀ t : K, OMA.S_mo_470479.nodalNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
    (1 : K) ≠ -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    unfold OMA.S_mo_470479.nodalCubic OMA.S_mo_470479.nodalNorm
    try dsimp
    ring
  · rintro ⟨x, y⟩ hp hp0
    unfold OMA.S_mo_470479.nodalCubic at hp
    try dsimp at hp
    have hx : x ≠ 0 := by
      intro h
      subst h
      simp at hp
      exact hp0 (Prod.ext rfl hp)
    refine ⟨y / x, ?_, ?_⟩
    · unfold OMA.S_mo_470479.nodalNorm
      have h1 : (y / x) ^ 2 - 1 = x := by
        field_simp [hx]
        rw [hp]
        ring
      ext <;> try dsimp
      · exact h1
      · rw [h1, div_mul_cancel₀ _ hx]
    · intro t ht
      unfold OMA.S_mo_470479.nodalNorm at ht
      obtain ⟨ht1, ht2⟩ := Prod.mk.inj ht
      try dsimp at ht1 ht2
      rw [ht1] at ht2
      exact eq_div_of_mul_eq hx ht2
  · intro t
    unfold OMA.S_mo_470479.nodalNorm
    rw [Prod.mk.injEq]
    try dsimp
    constructor
    · rintro ⟨h1, _⟩
      have hfac : (t - 1) * (t + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact add_eq_zero_iff_eq_neg.mp h
    · rintro (rfl | rfl) <;> constructor <;> ring
  · intro h
    apply h2
    linear_combination h

private lemma exists_separating_elem {k B Ω : Type*} [Field k] [Infinite k]
    [CommRing B] [Field Ω] (sB : k →+* B) (sΩ : k →+* Ω)
    (L : Finset ((B →+* Ω) × (B →+* Ω)))
    (hL : ∀ p ∈ L, p.1 ≠ p.2 ∧ p.1.comp sB = sΩ ∧ p.2.comp sB = sΩ) :
    ∃ b : B, ∀ p ∈ L, p.1 b ≠ p.2 b := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p L hp ih =>
    have hp_spec := hL p (Finset.mem_insert_self p L)
    obtain ⟨b₀, hb₀⟩ := ih fun q hq => hL q (Finset.mem_insert_of_mem hq)
    by_cases hpb : p.1 b₀ ≠ p.2 b₀
    · refine ⟨b₀, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqL
      · exact hpb
      · exact hb₀ q hqL
    · have hne : ∃ b₁ : B, p.1 b₁ ≠ p.2 b₁ := by
        by_contra h
        exact hp_spec.1 (DFunLike.ext p.1 p.2 (fun x => by
          by_contra hx
          exact h ⟨x, hx⟩))
      obtain ⟨b₁, hb₁⟩ := hne
      let bad : Finset k :=
        (insert p L).biUnion fun q =>
          if h : ∃ c : k, q.1 (b₀ + sB c * b₁) = q.2 (b₀ + sB c * b₁)
          then {h.choose} else ∅
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      refine ⟨b₀ + sB c * b₁, ?_⟩
      intro q hq heq
      have hq_spec := hL q hq
      have hq_diff : q.1 b₀ ≠ q.2 b₀ ∨ q.1 b₁ ≠ q.2 b₁ := by
        rcases Finset.mem_insert.mp hq with rfl | hqL
        · exact Or.inr hb₁
        · exact Or.inl (hb₀ q hqL)
      have hq_ex : ∃ c' : k, q.1 (b₀ + sB c' * b₁) = q.2 (b₀ + sB c' * b₁) := ⟨c, heq⟩
      have hc' : q.1 (b₀ + sB hq_ex.choose * b₁) = q.2 (b₀ + sB hq_ex.choose * b₁) :=
        hq_ex.choose_spec
      have huniq : c = hq_ex.choose := by
        have expand : ∀ x : k,
            q.1 (b₀ + sB x * b₁) - q.2 (b₀ + sB x * b₁) =
              (q.1 b₀ - q.2 b₀) + sΩ x * (q.1 b₁ - q.2 b₁) := by
          intro x
          have h1 : q.1 (sB x) = sΩ x := RingHom.congr_fun hq_spec.2.1 x
          have h2 : q.2 (sB x) = sΩ x := RingHom.congr_fun hq_spec.2.2 x
          simp only [map_add, map_mul, h1, h2]
          ring
        have e1 : (q.1 b₀ - q.2 b₀) + sΩ c * (q.1 b₁ - q.2 b₁) = 0 := by
          rw [← expand c, heq, sub_self]
        have e2 : (q.1 b₀ - q.2 b₀) + sΩ hq_ex.choose * (q.1 b₁ - q.2 b₁) = 0 := by
          rw [← expand hq_ex.choose, hc', sub_self]
        have esub : (sΩ c - sΩ hq_ex.choose) * (q.1 b₁ - q.2 b₁) = 0 := by
          linear_combination e1 - e2
        rcases mul_eq_zero.mp esub with h_s | h_b1
        · have hs_eq : sΩ c = sΩ hq_ex.choose := sub_eq_zero.mp h_s
          exact sΩ.injective hs_eq
        · have hb1_eq : q.1 b₁ = q.2 b₁ := sub_eq_zero.mp h_b1
          rcases hq_diff with hb0_ne | hb1_ne
          · rw [hb1_eq, sub_self, mul_zero, add_zero] at e1
            exact False.elim (hb0_ne (sub_eq_zero.mp e1))
          · exact False.elim (hb1_ne hb1_eq)
      apply hc
      rw [Finset.mem_biUnion]
      refine ⟨q, hq, ?_⟩
      simp only [dif_pos hq_ex, Finset.mem_singleton]
      exact huniq

private lemma part3a (K : Type*) [Field K] [DecidableEq K] (d : ℕ)
    (f : Polynomial K) (hf0 : f ≠ 0) (hfdeg : f.natDegree ≤ d)
    (R : Finset K) (hR : ∀ x ∈ R, f.eval x = 0) : R.card ≤ d := by
  have hsub : R.val ⊆ f.roots := by
    intro x hx
    rw [Polynomial.mem_roots hf0]
    exact hR x (Finset.mem_def.mp hx)
  exact (Polynomial.card_le_degree_of_subset_roots hsub).trans hfdeg

private lemma part2 (k A B Ω : Type*) [Field k] [Infinite k] [CommRing A] [CommRing B] [Field Ω]
    (ι : A →+* B) (sB : k →+* B) (sΩ : k →+* Ω) (d : ℕ)
    (hbound : OMA.S_mo_470479.SatisfiesMonicBound ι d)
    (S : Finset (B →+* Ω))
    (hk : ∀ φ ∈ S, φ.comp sB = sΩ)
    (hA : ∀ φ ∈ S, ∀ ψ ∈ S, φ.comp ι = ψ.comp ι) : S.card ≤ d := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨φ₀, hφ₀⟩
  · simp
  · let L : Finset ((B →+* Ω) × (B →+* Ω)) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hL : ∀ p ∈ L, p.1 ≠ p.2 ∧ p.1.comp sB = sΩ ∧ p.2.comp sB = sΩ := by
      intro p hp
      simp only [L, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨hp.2, hk p.1 hp.1.1, hk p.2 hp.1.2⟩
    obtain ⟨b, hb⟩ := exists_separating_elem sB sΩ L hL
    obtain ⟨P, hP_monic, hP_deg, hP_eval⟩ := hbound b
    let Q : Polynomial Ω := P.map (φ₀.comp ι)
    have hQ_monic : Q.Monic := hP_monic.map (φ₀.comp ι)
    have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
    have hQ_deg : Q.natDegree ≤ d := Polynomial.natDegree_map_le.trans hP_deg
    let R : Finset Ω := S.image fun φ => φ b
    have hinj : Set.InjOn (fun φ : B →+* Ω => φ b) S := by
      intro φ hφ ψ hψ heq
      by_contra hne
      apply hb (φ, ψ)
      · simp only [L, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hφ, hψ⟩, hne⟩
      · exact heq
    have hcard : R.card = S.card := Finset.card_image_of_injOn hinj
    rw [← hcard]
    refine part3a Ω d Q hQ_ne hQ_deg R ?_
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨φ, hφ, rfl⟩ := hx
    have hcomp : φ.comp ι = φ₀.comp ι := hA φ hφ φ₀ hφ₀
    dsimp [Q]
    rw [← hcomp, Polynomial.eval_map, ← Polynomial.hom_eval₂, hP_eval, map_zero]

private lemma part3b (K : Type*) [Field K] [DecidableEq K] (d : ℕ)
    (c : K) (hc : c ≠ 0) (r : Fin d → K) :
    (Finset.univ.image r).card = d ↔
      OMA.S_mo_470479.AreCoprimePoly
        (OMA.S_mo_470479.splitPoly c r)
        (Polynomial.derivative (OMA.S_mo_470479.splitPoly c r)) := by
  have hcard : (Finset.univ.image r).card = d ↔ Function.Injective r := by
    constructor
    · intro h
      have heq : (Finset.univ.image r).card = (Finset.univ : Finset (Fin d)).card := by
        simpa using h
      intro i j hij
      exact (Finset.card_image_iff.mp heq) (Finset.mem_univ i) (Finset.mem_univ j) hij
    · intro hinj
      rw [Finset.card_image_of_injective Finset.univ hinj]
      simp
  rw [hcard]
  have hsep : (OMA.S_mo_470479.splitPoly c r).Separable ↔ Function.Injective r := by
    unfold OMA.S_mo_470479.splitPoly
    have hc_unit : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.2 hc.isUnit
    constructor
    · intro h
      exact Polynomial.separable_prod_X_sub_C_iff.mp h.of_mul_right
    · intro h
      exact Polynomial.Separable.unit_mul hc_unit (Polynomial.separable_prod_X_sub_C_iff.mpr h)
  rw [← hsep, Polynomial.separable_def]
  rfl

private lemma part4 (K : Type*) [Field K] [DecidableEq K] (d : ℕ)
    (hd1 : 1 ≤ d) (hdK : (d : K) ≠ 0) :
    (∀ c : K, c ^ d ≠ 1 →
      OMA.S_mo_470479.AreCoprimePoly
        (OMA.S_mo_470479.fermatSlice d c)
        (Polynomial.derivative (OMA.S_mo_470479.fermatSlice d c)) ∧
      ∀ u ζ : K, u ^ d = 1 - c ^ d → ζ ^ d = 1 →
        (∀ m : ℕ, 0 < m → m < d → ζ ^ m ≠ 1) →
        (∀ x : K, (OMA.S_mo_470479.fermatSlice d c).eval x = 0 ↔
          ∃ i : Fin d, x = u * ζ ^ (i : ℕ)) ∧
        (Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))).card = d) ∧
    (2 ≤ d → ∀ c : K, c ^ d = 1 →
      OMA.S_mo_470479.fermatSlice d c ≠ 0 ∧
      ∀ x : K, (OMA.S_mo_470479.fermatSlice d c).eval x = 0 ↔ x = 0) := by
  constructor
  · intro c hcd
    have ha : 1 - c ^ d ≠ 0 := sub_ne_zero.2 (Ne.symm hcd)
    constructor
    · refine ⟨Polynomial.C (- (1 - c ^ d)⁻¹),
        Polynomial.C (((d : K) * (1 - c ^ d))⁻¹) * Polynomial.X, ?_⟩
      unfold OMA.S_mo_470479.fermatSlice
      have hderiv : Polynomial.derivative (Polynomial.X ^ d - Polynomial.C (1 - c ^ d)) =
          Polynomial.C (d : K) * Polynomial.X ^ (d - 1) := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          sub_zero]
      rw [hderiv]
      have hXd : Polynomial.X * Polynomial.X ^ (d - 1) = (Polynomial.X ^ d : Polynomial K) := by
        have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd1
        calc (Polynomial.X : Polynomial K) * Polynomial.X ^ (d - 1)
            = Polynomial.X ^ (d - 1) * Polynomial.X := mul_comm _ _
          _ = Polynomial.X ^ ((d - 1) + 1) := (pow_succ _ _).symm
          _ = Polynomial.X ^ d := by rw [hd_eq]
      calc Polynomial.C (-(1 - c ^ d)⁻¹) * (Polynomial.X ^ d - Polynomial.C (1 - c ^ d)) +
            Polynomial.C ((d : K) * (1 - c ^ d))⁻¹ * Polynomial.X *
              (Polynomial.C (d : K) * Polynomial.X ^ (d - 1))
          = -Polynomial.C (1 - c ^ d)⁻¹ * Polynomial.X ^ d +
              Polynomial.C ((1 - c ^ d)⁻¹ * (1 - c ^ d)) +
              Polynomial.C (((d : K) * (1 - c ^ d))⁻¹ * (d : K)) *
                (Polynomial.X * Polynomial.X ^ (d - 1)) := by
            simp only [map_neg, map_mul]
            ring
        _ = -Polynomial.C (1 - c ^ d)⁻¹ * Polynomial.X ^ d + 1 +
              Polynomial.C (1 - c ^ d)⁻¹ * Polynomial.X ^ d := by
            rw [inv_mul_cancel₀ ha, map_one, hXd]
            congr 2
            field_simp [hdK, ha]
        _ = 1 := by ring
    · intro u ζ hu hζ hprim
      have hu0 : u ≠ 0 := by
        intro h
        subst h
        rw [zero_pow (Nat.ne_zero_of_lt hd1)] at hu
        exact ha hu.symm
      have hζ0 : ζ ≠ 0 := by
        intro h
        subst h
        rw [zero_pow (Nat.ne_zero_of_lt hd1)] at hζ
        exact zero_ne_one hζ
      have hinj : Function.Injective (fun i : Fin d => u * ζ ^ (i : ℕ)) := by
        intro i j hij
        have hpow : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_left_cancel₀ hu0 hij
        rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
        · exfalso
          have hsub : ζ ^ ((j : ℕ) - (i : ℕ)) = 1 := by
            have hj : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_of_le hlt.le).symm
            have hpow' : ζ ^ (i : ℕ) * 1 = ζ ^ (i : ℕ) * ζ ^ ((j : ℕ) - (i : ℕ)) := by
              rw [mul_one, ← pow_add, ← hj]
              exact hpow
            exact (mul_left_cancel₀ (pow_ne_zero _ hζ0) hpow').symm
          exact hprim ((j : ℕ) - (i : ℕ)) (Nat.sub_pos_of_lt hlt)
            (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt) hsub
        · exact Fin.ext heq
        · exfalso
          have hsub : ζ ^ ((i : ℕ) - (j : ℕ)) = 1 := by
            have hi : (i : ℕ) = (j : ℕ) + ((i : ℕ) - (j : ℕ)) := (Nat.add_sub_of_le hgt.le).symm
            have hpow' : ζ ^ (j : ℕ) * 1 = ζ ^ (j : ℕ) * ζ ^ ((i : ℕ) - (j : ℕ)) := by
              rw [mul_one, ← pow_add, ← hi]
              exact hpow.symm
            exact (mul_left_cancel₀ (pow_ne_zero _ hζ0) hpow').symm
          exact hprim ((i : ℕ) - (j : ℕ)) (Nat.sub_pos_of_lt hgt)
            (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt) hsub
      have hcard : (Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))).card = d := by
        rw [Finset.card_image_of_injective Finset.univ hinj]
        simp
      refine ⟨?_, hcard⟩
      intro x
      constructor
      · intro hx
        let R : Finset K := Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))
        have hR : ∀ y ∈ R, (OMA.S_mo_470479.fermatSlice d c).eval y = 0 := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨i, _, rfl⟩ := hy
          unfold OMA.S_mo_470479.fermatSlice
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          rw [mul_pow, hu, ← pow_mul, mul_comm (i : ℕ) d, pow_mul, hζ, one_pow, mul_one, sub_self]
        have hfne : OMA.S_mo_470479.fermatSlice d c ≠ 0 := by
          intro h0
          have h0eval := congrArg (Polynomial.eval 0) h0
          unfold OMA.S_mo_470479.fermatSlice at h0eval
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            zero_pow (Nat.ne_zero_of_lt hd1), zero_sub, Polynomial.eval_zero, neg_eq_zero] at h0eval
          exact ha h0eval
        have hfdeg : (OMA.S_mo_470479.fermatSlice d c).natDegree ≤ d := by
          unfold OMA.S_mo_470479.fermatSlice
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le (Polynomial.natDegree_X_pow_le d) (by rw [Polynomial.natDegree_C]; omega))
        have hx_in : x ∈ R := by
          by_contra hx_not
          have hle := part3a K d (OMA.S_mo_470479.fermatSlice d c) hfne hfdeg (insert x R) (by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyR
            · exact hx
            · exact hR y hyR)
          rw [Finset.card_insert_of_notMem hx_not, hcard] at hle
          omega
        rw [Finset.mem_image] at hx_in
        obtain ⟨i, _, rfl⟩ := hx_in
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        unfold OMA.S_mo_470479.fermatSlice
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_pow, hu, ← pow_mul, mul_comm (i : ℕ) d, pow_mul, hζ, one_pow, mul_one, sub_self]
  · intro hd2 c hcd
    have hd0 : d ≠ 0 := by omega
    have hf : OMA.S_mo_470479.fermatSlice d c = Polynomial.X ^ d := by
      unfold OMA.S_mo_470479.fermatSlice
      rw [hcd, sub_self, map_zero, sub_zero]
    rw [hf]
    refine ⟨pow_ne_zero d Polynomial.X_ne_zero, ?_⟩
    intro x
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_eq_zero_iff hd0

end OMA.S_mo_470479_Proof

theorem OMA.solution : type_of% @OMA.S_mo_470479.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_470479_Proof.part1
  · exact OMA.S_mo_470479_Proof.part2
  · intro K _ _ d
    exact ⟨OMA.S_mo_470479_Proof.part3a K d, OMA.S_mo_470479_Proof.part3b K d⟩
  · exact OMA.S_mo_470479_Proof.part4
