import OMAStatements.S_mo_132894
import Mathlib
open MvPolynomial OMA.S_mo_132894
namespace OMA_Helpers

lemma wt (m : Var →₀ ℕ) : Finsupp.weight bideg m =
    ((m (Sum.inr 0) : ℤ) + m (Sum.inr 1),
     (m (Sum.inl 0) : ℤ) + m (Sum.inl 1) + m (Sum.inl 2) + m (Sum.inl 3) + m (Sum.inl 4) + m (Sum.inl 5)
      - 2 * m (Sum.inr 0) - 3 * m (Sum.inr 1)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  ext
  · simp [Fintype.sum_sum_type, Fin.sum_univ_six, bideg, -nsmul_eq_mul]
  · simp [Fintype.sum_sum_type, Fin.sum_univ_six, bideg, -nsmul_eq_mul]
    ring

lemma cnt : Nat.card {m : Var →₀ ℕ | Finsupp.weight bideg m = (1, -1)} = 27 := by
  let T := {f : (Fin 6 → Fin 3) × Fin 2 // (f.1 0 : ℕ) + f.1 1 + f.1 2 + f.1 3 + f.1 4 + f.1 5 = 1 + f.2}
  have hT : Nat.card T = 27 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  rw [← hT]
  symm
  refine Nat.card_eq_of_bijective (fun f : T => ⟨Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun i => (f.1.1 i : ℕ)) ![1 - f.1.2, f.1.2]), ?_⟩) ⟨?_, ?_⟩
  · have := f.2
    have h2 := f.1.2.2
    simp only [Set.mem_setOf_eq, wt, Prod.mk.injEq]
    simp
    omega
  · rintro ⟨⟨f, a⟩, hf⟩ ⟨⟨g, b⟩, hg⟩ h
    have h := congrArg (fun z => (z.1 : Var → ℕ)) h
    simp only [Finsupp.coe_equivFunOnFinite_symm] at h
    have h1 : f = g := by
      funext i
      have := congrFun h (Sum.inl i)
      exact Fin.ext (by simpa using this)
    have h2 : a = b := by
      have := congrFun h (Sum.inr 1)
      exact Fin.ext (by simpa using this)
    subst h1 h2
    rfl
  · rintro ⟨m, hm⟩
    simp only [Set.mem_setOf_eq, wt, Prod.mk.injEq] at hm
    obtain ⟨h1, h2⟩ := hm
    have hb : ∀ i, m (Sum.inl i) < 3 := by
      intro i; fin_cases i <;> simp <;> omega
    refine ⟨⟨(fun i => ⟨m (Sum.inl i), hb i⟩, ⟨m (Sum.inr 1), by omega⟩), by simp; omega⟩, ?_⟩
    apply Subtype.ext
    ext v
    rcases v with i | i
    · simp
    · fin_cases i
      · simp; omega
      · simp

lemma split (m : Var →₀ ℕ) (k : ℕ) (hk : k ≤ ∑ i, m (Sum.inl i)) :
    ∃ n ≤ m, (∀ j, n (Sum.inr j) = 0) ∧ ∑ i, n (Sum.inl i) = k := by
  induction k with
  | zero => exact ⟨0, zero_le, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, h0, hs⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun i => n (Sum.inl i)) (g := fun i => m (Sum.inl i)) (by omega)
    refine ⟨n + Finsupp.single (Sum.inl i) 1, ?_, ?_, ?_⟩
    · intro v
      have := hn v
      by_cases hv : v = Sum.inl i
      · subst hv; simp; omega
      · simpa [Finsupp.single_apply, Ne.symm hv] using this
    · intro j; simp [h0]
    · simp [Finset.sum_add_distrib, hs, Finsupp.single_apply]

lemma split2 (m : Var →₀ ℕ) (hm : Finsupp.weight bideg m = (2, -2)) :
    ∃ a b, a + b = m ∧ Finsupp.weight bideg a = (1, -1) ∧ Finsupp.weight bideg b = (1, -1) := by
  rw [wt, Prod.mk.injEq] at hm
  obtain ⟨h1, h2⟩ := hm
  have key : ∃ a ≤ m, Finsupp.weight bideg a = (1, -1) := by
    by_cases h : m (Sum.inr 0) = 0
    · obtain ⟨n, hn, h0, hs⟩ := split m 2 (by rw [Fin.sum_univ_six]; omega)
      refine ⟨n + Finsupp.single (Sum.inr 1) 1, ?_, ?_⟩
      · intro v
        have := hn v
        by_cases hv : v = Sum.inr 1
        · subst hv; simp [h0]; omega
        · simpa [Finsupp.single_apply, Ne.symm hv] using this
      · rw [Fin.sum_univ_six] at hs
        rw [wt]; simp [h0]; omega
    · obtain ⟨n, hn, h0, hs⟩ := split m 1 (by rw [Fin.sum_univ_six]; omega)
      refine ⟨n + Finsupp.single (Sum.inr 0) 1, ?_, ?_⟩
      · intro v
        have := hn v
        by_cases hv : v = Sum.inr 0
        · subst hv; simp [h0]; omega
        · simpa [Finsupp.single_apply, Ne.symm hv] using this
      · rw [Fin.sum_univ_six] at hs
        rw [wt]; simp [h0]; omega
  obtain ⟨a, ha, hw⟩ := key
  refine ⟨a, m - a, add_tsub_cancel_of_le ha, hw, ?_⟩
  have h3 : Finsupp.weight bideg (a + (m - a)) = (2, -2) := by
    rw [add_tsub_cancel_of_le ha, wt, Prod.mk.injEq]; exact ⟨h1, h2⟩
  rw [map_add, hw] at h3
  have := eq_sub_of_add_eq' h3
  rw [this]; rfl

lemma piece_mul (Q K : MvPolynomial (Fin 6) ℂ) :
    piece Q K (2, -2) = piece Q K (1, -1) * piece Q K (1, -1) := by
  unfold piece
  rw [← Submodule.map_mul]
  congr 1
  apply le_antisymm
  · intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    obtain ⟨a, b, rfl, ha, hb⟩ := split2 m (hp (mem_support_iff.mp hm))
    rw [← mul_one (coeff _ p), ← monomial_mul]
    exact Submodule.mul_mem_mul (isWeightedHomogeneous_monomial _ _ _ ha)
      (isWeightedHomogeneous_monomial _ _ _ hb)
  · rw [Submodule.mul_le]
    intro a ha b hb
    exact IsWeightedHomogeneous.mul ha hb

lemma dual_zero (Q K : MvPolynomial (Fin 6) ℂ) (l : Module.Dual ℂ (piece Q K (2, -2)))
    (h : ∀ a ∈ piece Q K (1, -1), ∀ b ∈ piece Q K (1, -1), ∀ c : piece Q K (2, -2),
        (c : JacRing Q K) = a * b → l c = 0) : l = 0 := by
  have h1 : piece Q K (1, -1) * piece Q K (1, -1) ≤ (LinearMap.ker l).map (Submodule.subtype _) := by
    rw [Submodule.mul_le]
    intro a ha b hb
    have hab : a * b ∈ piece Q K (2, -2) := by
      rw [piece_mul]; exact Submodule.mul_mem_mul ha hb
    exact ⟨⟨a * b, hab⟩, h a ha b hb _ rfl, rfl⟩
  ext c
  obtain ⟨d, hd, hdc⟩ := h1 (by rw [← piece_mul]; exact c.2)
  have : d = c := Subtype.ext hdc
  subst this
  exact hd

lemma finW : Module.finrank ℂ (weightedHomogeneousSubmodule ℂ bideg (1, -1)) = 27 := by
  have hf : Finite {m : Var →₀ ℕ | Finsupp.weight bideg m = (1, -1)} :=
    Nat.finite_of_card_ne_zero (by rw [cnt]; norm_num)
  have := Fintype.ofFinite {m : Var →₀ ℕ | Finsupp.weight bideg m = (1, -1)}
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, cnt]

lemma pd_comm (i j : Fin 6) (p : MvPolynomial (Fin 6) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  by_cases h : i = j
  · rw [h]
  · simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
      Finsupp.single_eq_of_ne (Ne.symm h), add_right_comm m]
    push_cast
    ring

lemma d0 (Q K : MvPolynomial (Fin 6) ℂ) : pderiv (Sum.inr 0) (cayley Q K) = rename Sum.inl Q := by
  have h : ∀ (j : Fin 2) (P : MvPolynomial (Fin 6) ℂ),
      pderiv (Sum.inr j : Var) (rename Sum.inl P) = 0 := by
    intro j P
    apply pderiv_eq_zero_of_notMem_vars
    intro hh
    have := vars_rename _ _ hh
    simp at this
  simp [cayley, pderiv_mul, h, pderiv_X, Pi.single_apply]

lemma d1 (Q K : MvPolynomial (Fin 6) ℂ) : pderiv (Sum.inr 1) (cayley Q K) = rename Sum.inl K := by
  have h : ∀ (j : Fin 2) (P : MvPolynomial (Fin 6) ℂ),
      pderiv (Sum.inr j : Var) (rename Sum.inl P) = 0 := by
    intro j P
    apply pderiv_eq_zero_of_notMem_vars
    intro hh
    have := vars_rename _ _ hh
    simp at this
  simp [cayley, pderiv_mul, h, pderiv_X, Pi.single_apply]

lemma dx (Q K : MvPolynomial (Fin 6) ℂ) (i : Fin 6) : pderiv (Sum.inl i) (cayley Q K) =
    X (Sum.inr 0) * rename Sum.inl (pderiv i Q) + X (Sum.inr 1) * rename Sum.inl (pderiv i K) := by
  simp [cayley, pderiv_mul, pderiv_rename Sum.inl_injective, pderiv_X, Pi.single_apply]

lemma ren {P : MvPolynomial (Fin 6) ℂ} {n : ℕ} (h : P.IsHomogeneous n) :
    IsWeightedHomogeneous bideg (rename (Sum.inl : _ → Var) P) ((0, n) : ℤ × ℤ) := by
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule ℂ bideg _) fun m hm => ?_
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  have h1 := h (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  rw [wt]
  simp [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_notin_range,
    Fin.sum_univ_six] at h1 ⊢
  exact_mod_cast h1

lemma comp {p : MvPolynomial Var ℂ} {n : ℤ × ℤ} (h : IsWeightedHomogeneous bideg p n) (m : ℤ × ℤ) :
    weightedHomogeneousComponent bideg m p = if m = n then p else 0 := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hd : coeff d p = 0
  · split_ifs <;> simp [hd]
  · have := h hd
    rw [this]
    by_cases hh : n = m
    · simp [hh]
    · simp [hh, Ne.symm hh]

/-- The seven relations. -/
noncomputable def rel (Q K : MvPolynomial (Fin 6) ℂ) : Option (Fin 6) → MvPolynomial Var ℂ
  | none => X (Sum.inr 1) * rename Sum.inl Q
  | some i => pderiv (Sum.inl i) (cayley Q K)

lemma dxh {Q K : MvPolynomial (Fin 6) ℂ} (h : SmoothCI Q K) (i : Fin 6) :
    IsWeightedHomogeneous bideg (pderiv (Sum.inl i) (cayley Q K)) (1, -1) := by
  rw [dx]
  have a := (isWeightedHomogeneous_X ℂ bideg (Sum.inr 0)).mul (ren (h.quadric.pderiv (i := i)))
  have b := (isWeightedHomogeneous_X ℂ bideg (Sum.inr 1)).mul (ren (h.cubic.pderiv (i := i)))
  exact IsWeightedHomogeneous.add a b

lemma inter {Q K : MvPolynomial (Fin 6) ℂ} (h : SmoothCI Q K) :
    (jac Q K).restrictScalars ℂ ⊓ weightedHomogeneousSubmodule ℂ bideg (1, -1)
      = Submodule.span ℂ (Set.range (rel Q K)) := by
  apply le_antisymm
  · rintro p ⟨hp, hw⟩
    have hp : p ∈ jac Q K := hp
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hp
    have h1 := comp hw (1, -1)
    rw [if_pos rfl, ← hg, map_sum] at h1
    rw [← hg, ← h1]
    refine Submodule.sum_mem _ fun v _ => ?_
    generalize g v = q
    induction q using MvPolynomial.induction_on' with
    | add a b ha hb => rw [add_mul, map_add]; exact Submodule.add_mem _ ha hb
    | monomial m c =>
      have hm : IsWeightedHomogeneous bideg (monomial m c) (Finsupp.weight bideg m) :=
        isWeightedHomogeneous_monomial _ _ _ rfl
      rcases v with i | j
      · rw [comp (hm.mul (dxh h i))]
        split_ifs with he
        · rw [wt] at he
          simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
          have : m = 0 := by
            ext v
            rcases v with v | v <;> fin_cases v <;> simp <;> omega
          subst this
          rw [show monomial (0 : Var →₀ ℕ) c = C c from rfl, C_mul']
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩)
        · exact Submodule.zero_mem _
      · fin_cases j
        · simp only [Fin.zero_eta, d0]
          rw [comp (hm.mul (ren h.quadric))]
          split_ifs with he
          · rw [wt] at he
            simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
            have : m = Finsupp.single (Sum.inr 1) 1 := by
              ext v
              rcases v with v | v <;> fin_cases v <;> simp <;> omega
            subst this
            have : monomial (Finsupp.single (Sum.inr 1 : Var) 1) c * rename Sum.inl Q =
                c • rel Q K none := by
              rw [rel, ← C_mul', ← mul_assoc, C_mul_X_eq_monomial]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
          · exact Submodule.zero_mem _
        · simp only [Fin.mk_one, d1]
          rw [comp (hm.mul (ren h.cubic)), if_neg]
          · exact Submodule.zero_mem _
          · intro he
            rw [wt] at he
            simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
            omega
  · rw [Submodule.span_le]
    rintro _ ⟨_ | i, rfl⟩
    · refine ⟨?_, ?_⟩
      · change _ ∈ jac Q K
        rw [rel, ← d0 Q K]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
      · exact (isWeightedHomogeneous_X ℂ bideg (Sum.inr 1)).mul (ren h.quadric)
    · exact ⟨Ideal.subset_span ⟨_, rfl⟩, dxh h i⟩

lemma indep {Q K : MvPolynomial (Fin 6) ℂ} (h : SmoothCI Q K) : LinearIndependent ℂ (rel Q K) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  obtain ⟨e, he⟩ : ∃ e, e = g none := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 6 → ℂ, ∀ i, g (some i) = c i := ⟨fun i => g (some i), fun _ => rfl⟩
  simp only [← he, hc] at hg
  have hy : ∀ (a : Fin 6 → ℂ) (s t : ℂ), e * (t * eval a Q) +
      ∑ i, c i * (s * eval a (pderiv i Q) + t * eval a (pderiv i K)) = 0 := by
    intro a s t
    have := congrArg (eval (Sum.elim a ![s, t])) hg
    simpa [rel, dx, eval_rename, smul_eval, Function.comp_def, mul_add] using this
  have hQ : ∑ i, c i • pderiv i Q = 0 := by
    apply MvPolynomial.funext
    intro a
    simpa [smul_eval] using hy a 1 0
  have hK : ∀ a, e * eval a Q + ∑ i, c i * eval a (pderiv i K) = 0 := by
    intro a
    simpa using hy a 0 1
  have euler : ∀ {P : MvPolynomial (Fin 6) ℂ} {n : ℕ}, P.IsHomogeneous n →
      ∑ i, c i * eval c (pderiv i P) = n * eval c P := by
    intro P n hP
    have := congrArg (eval c) hP.sum_X_mul_pderiv
    simpa using this
  have hc0 : c = 0 := by
    by_contra hne
    have hdQ : ∀ j, eval c (pderiv j Q) = 0 := by
      intro j
      have h1 := congrArg (fun p => eval c (pderiv j p)) hQ
      simp only [map_sum, Derivation.map_smul, smul_eval, map_zero] at h1
      have h2 := euler (h.quadric.pderiv (i := j))
      simp only [pd_comm j] at h1
      rw [h1] at h2
      simpa using h2.symm
    have q0 : eval c Q = 0 := by
      have := euler h.quadric
      simpa [hdQ] using this
    have k0 : eval c K = 0 := by
      have := euler h.cubic
      have h2 := hK c
      rw [q0, this] at h2
      simpa using h2
    have := (h.smooth c hne q0 k0).ne_zero 0
    apply this
    funext j
    simpa using hdQ j
  have he0 : e = 0 := by
    by_contra hne
    apply h.quadric_ne
    apply MvPolynomial.funext
    intro a
    have := hK a
    simpa [hc0, hne] using this
  rintro (_ | i)
  · rw [← he, he0]
  · rw [hc, hc0]; rfl

lemma fin20 {Q K : MvPolynomial (Fin 6) ℂ} (h : SmoothCI Q K) :
    Module.finrank ℂ (piece Q K (1, -1)) = 20 := by
  let W := weightedHomogeneousSubmodule ℂ bideg (1, -1)
  let f := (Ideal.Quotient.mkₐ ℂ (jac Q K)).toLinearMap
  have hW : Module.finrank ℂ W = 27 := finW
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.comp W.subtype)
  have h2 : LinearMap.range (f.comp W.subtype) = piece Q K (1, -1) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  have h3 : (LinearMap.ker (f.comp W.subtype)).map W.subtype
      = Submodule.span ℂ (Set.range (rel Q K)) := by
    rw [← inter h, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
    congr 1
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem
  have h4 := finrank_span_eq_card (indep h)
  rw [← h3, Submodule.finrank_map_subtype_eq] at h4
  rw [h2, h4, hW] at h1
  simp at h1
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_132894.main := by
  intro Q K h
  exact ⟨OMA_Helpers.fin20 h, OMA_Helpers.piece_mul Q K, OMA_Helpers.dual_zero Q K⟩
