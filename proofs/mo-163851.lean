import OMAStatements.S_mo_163851

/-!
Characterization of the range of `b_k(z) = ∏_{j ≠ k} (z_j - z_k)` over `ℂ^m`:
nodal-weight reciprocal identity via Lagrange interpolation for `m ≥ 2`, full
characterization for `m = 3` via complex square roots, and non-membership of
`(1, -1, 1, -1)` (and `[1 : -1 : 1 : -1]`) for `m = 4` by factoring `b_0 + b_1`
and `b_0 + b_3`.
-/

private lemma nodal_sum_zero {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℂ) (hz : Function.Injective z) :
    (∀ k, OMA.S_mo_163851.b z k ≠ 0) ∧ ∑ k, (OMA.S_mo_163851.b z k)⁻¹ = 0 := by
  have hne_zero : ∀ k, OMA.S_mo_163851.b z k ≠ 0 := by
    intro k
    rw [OMA.S_mo_163851.b, Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hj))
  refine ⟨hne_zero, ?_⟩
  have hs_inj : Set.InjOn z (Finset.univ : Finset (Fin m)) := hz.injOn
  have hm_pos : 0 < m := lt_of_lt_of_le (by decide) hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    exact ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hsum := Lagrange.sum_basis hs_inj hne
  have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff (m - 1)) hsum
  have hrhs : (1 : Polynomial ℂ).coeff (m - 1) = 0 := by
    rw [Polynomial.coeff_one]
    have hne0 : m - 1 ≠ 0 := by omega
    simp [hne0]
  rw [hrhs, Polynomial.finsetSum_coeff] at hcoeff
  have hbasis : ∀ k : Fin m, (Lagrange.basis Finset.univ z k).coeff (m - 1) =
      (∏ j ∈ Finset.univ.erase k, (z k - z j))⁻¹ := by
    intro k
    have hdeg : (Lagrange.basis Finset.univ z k).natDegree = m - 1 := by
      simpa using Lagrange.natDegree_basis hs_inj (Finset.mem_univ k)
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact Lagrange.leadingCoeff_basis hs_inj (Finset.mem_univ k)
  simp_rw [hbasis] at hcoeff
  have hb_rel : ∀ k : Fin m,
      OMA.S_mo_163851.b z k = (-1 : ℂ) ^ (m - 1) * ∏ j ∈ Finset.univ.erase k, (z k - z j) := by
    intro k
    rw [OMA.S_mo_163851.b]
    have hneg : ∀ j ∈ Finset.univ.erase k, z j - z k = -(z k - z j) := by
      intro j _
      ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_neg]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  calc
    ∑ k : Fin m, (OMA.S_mo_163851.b z k)⁻¹
      = ∑ k : Fin m, ((-1 : ℂ) ^ (m - 1))⁻¹ * (∏ j ∈ Finset.univ.erase k, (z k - z j))⁻¹ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb_rel k, mul_inv]
    _ = ((-1 : ℂ) ^ (m - 1))⁻¹ * ∑ k : Fin m, (∏ j ∈ Finset.univ.erase k, (z k - z j))⁻¹ := by
        rw [← Finset.mul_sum]
    _ = 0 := by rw [hcoeff, mul_zero]

private lemma range_subset_allowed {m : ℕ} (hm : 2 ≤ m) :
    Set.range (OMA.S_mo_163851.b (m := m)) ⊆ OMA.S_mo_163851.Allowed m := by
  rintro β ⟨z, rfl⟩
  by_cases hz : Function.Injective z
  · exact Or.inl (nodal_sum_zero hm z hz)
  · rw [Function.Injective] at hz
    push Not at hz
    rcases hz with ⟨p, q, hzp, hpq⟩
    refine Or.inr ⟨p, q, hpq, ?_, ?_⟩
    · rw [OMA.S_mo_163851.b]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)
        (by rw [hzp, sub_self])
    · rw [OMA.S_mo_163851.b]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)
        (by rw [hzp, sub_self])

private lemma b3_zero (z : Fin 3 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * (z 2 - z 0) := by
  rw [OMA.S_mo_163851.b]
  have h : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [h, Finset.prod_pair (by decide)]

private lemma b3_one (z : Fin 3 → ℂ) :
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * (z 2 - z 1) := by
  rw [OMA.S_mo_163851.b]
  have h : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  rw [h, Finset.prod_pair (by decide)]

private lemma b3_two (z : Fin 3 → ℂ) :
    OMA.S_mo_163851.b z 2 = (z 0 - z 2) * (z 1 - z 2) := by
  rw [OMA.S_mo_163851.b]
  have h : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [h, Finset.prod_pair (by decide)]

private lemma b4_zero (z : Fin 4 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * (z 2 - z 0) * (z 3 - z 0) := by
  rw [OMA.S_mo_163851.b]
  have h : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  ring

private lemma b4_one (z : Fin 4 → ℂ) :
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * (z 2 - z 1) * (z 3 - z 1) := by
  rw [OMA.S_mo_163851.b]
  have h : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  ring

private lemma b4_three (z : Fin 4 → ℂ) :
    OMA.S_mo_163851.b z 3 = (z 0 - z 3) * (z 1 - z 3) * (z 2 - z 3) := by
  rw [OMA.S_mo_163851.b]
  have h : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  ring

private lemma range_b3_eq : Set.range (OMA.S_mo_163851.b (m := 3)) = OMA.S_mo_163851.Allowed 3 := by
  refine Set.Subset.antisymm (range_subset_allowed (by decide)) ?_
  intro β hβ
  rcases hβ with ⟨hne, hsum⟩ | ⟨p, q, hpq, hp, hq⟩
  · have hsum' : (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have h01 : β 0 + β 1 ≠ 0 := by
      intro hzero
      have h1 : β 1 = -β 0 := eq_neg_of_add_eq_zero_right hzero
      rw [h1, inv_neg, add_neg_cancel, zero_add] at hsum'
      exact hne 2 (inv_eq_zero.mp hsum')
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (β 0 + β 1) (by decide : 0 < 2)
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hu
      exact h01 hu.symm
    let v : ℂ := β 0 / u
    refine ⟨![0, u, v], ?_⟩
    have hprod_sum : β 1 * β 2 + β 0 * β 2 + β 0 * β 1 = 0 := by
      have hm := congrArg (· * (β 0 * β 1 * β 2)) hsum'
      simp only [zero_mul] at hm
      have h0 : β 0 ≠ 0 := hne 0
      have h1 : β 1 ≠ 0 := hne 1
      have h2 : β 2 ≠ 0 := hne 2
      field_simp at hm
      linear_combination hm
    funext k
    fin_cases k <;> dsimp
    · rw [b3_zero]
      simp [v]
      field_simp
    · rw [b3_one]
      simp [v]
      field_simp
      linear_combination hu
    · rw [b3_two]
      simp [v]
      have hmul : (-v) * (u - v) = β 2 := by
        dsimp [v]
        field_simp
        rw [hu]
        linear_combination -hprod_sum
      simpa using hmul
  · fin_cases p <;> fin_cases q <;> dsimp at hp hq hpq <;> try exact absurd rfl hpq
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β 2) (by decide : 0 < 2)
      refine ⟨![w, w, 0], ?_⟩
      funext k; fin_cases k <;> dsimp <;> simp [b3_zero, b3_one, b3_two, hp, hq, ← hw, sq]
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β 1) (by decide : 0 < 2)
      refine ⟨![w, 0, w], ?_⟩
      funext k; fin_cases k <;> dsimp <;> simp [b3_zero, b3_one, b3_two, hp, hq, ← hw, sq]
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β 2) (by decide : 0 < 2)
      refine ⟨![w, w, 0], ?_⟩
      funext k; fin_cases k <;> dsimp <;> simp [b3_zero, b3_one, b3_two, hp, hq, ← hw, sq]
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β 0) (by decide : 0 < 2)
      refine ⟨![0, w, w], ?_⟩
      funext k; fin_cases k <;> dsimp <;> simp [b3_zero, b3_one, b3_two, hp, hq, ← hw, sq]
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β 1) (by decide : 0 < 2)
      refine ⟨![w, 0, w], ?_⟩
      funext k; fin_cases k <;> dsimp <;> simp [b3_zero, b3_one, b3_two, hp, hq, ← hw, sq]
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (β 0) (by decide : 0 < 2)
      refine ⟨![0, w, w], ?_⟩
      funext k; fin_cases k <;> dsimp <;> simp [b3_zero, b3_one, b3_two, hp, hq, ← hw, sq]

private lemma not_proj_alt4 :
    ¬ ∃ (z : Fin 4 → ℂ) (c : ℂ), Function.Injective z ∧
      ∀ k, (![1, -1, 1, -1] : Fin 4 → ℂ) k = c * (OMA.S_mo_163851.b z k)⁻¹ := by
  rintro ⟨z, c, hz, h⟩
  have hne : ∀ k, OMA.S_mo_163851.b z k ≠ 0 := (nodal_sum_zero (by decide) z hz).1
  have h0 : OMA.S_mo_163851.b z 0 = c := by
    have hk := h 0
    simp at hk
    have hnz := hne 0
    field_simp at hk
    exact hk
  have h1 : OMA.S_mo_163851.b z 1 = -c := by
    have hk := h 1
    simp at hk
    have hnz := hne 1
    field_simp at hk
    linear_combination -hk
  have h3 : OMA.S_mo_163851.b z 3 = -c := by
    have hk := h 3
    simp at hk
    have hnz := hne 3
    field_simp at hk
    linear_combination -hk
  have h01_zero : OMA.S_mo_163851.b z 0 + OMA.S_mo_163851.b z 1 = 0 := by
    rw [h0, h1, add_neg_cancel]
  have h03_zero : OMA.S_mo_163851.b z 0 + OMA.S_mo_163851.b z 3 = 0 := by
    rw [h0, h3, add_neg_cancel]
  have hfac01 : OMA.S_mo_163851.b z 0 + OMA.S_mo_163851.b z 1 =
      -(z 0 - z 1) ^ 2 * (z 0 + z 1 - z 2 - z 3) := by
    rw [b4_zero, b4_one]
    ring
  have hfac03 : OMA.S_mo_163851.b z 0 + OMA.S_mo_163851.b z 3 =
      -(z 0 - z 3) ^ 2 * (z 0 + z 3 - z 1 - z 2) := by
    rw [b4_zero, b4_three]
    ring
  rw [hfac01] at h01_zero
  rw [hfac03] at h03_zero
  have hz01 : -(z 0 - z 1) ^ 2 ≠ 0 := by
    simp [sub_ne_zero.mpr (hz.ne (by decide : (0 : Fin 4) ≠ 1))]
  have hz03 : -(z 0 - z 3) ^ 2 ≠ 0 := by
    simp [sub_ne_zero.mpr (hz.ne (by decide : (0 : Fin 4) ≠ 3))]
  have hlin1 : z 0 + z 1 - z 2 - z 3 = 0 := (mul_eq_zero.mp h01_zero).resolve_left hz01
  have hlin2 : z 0 + z 3 - z 1 - z 2 = 0 := (mul_eq_zero.mp h03_zero).resolve_left hz03
  have hz02 : z 0 = z 2 := by
    have htwo : (2 : ℂ) * (z 0 - z 2) = 0 := by linear_combination hlin1 + hlin2
    have hsub : z 0 - z 2 = 0 := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    exact sub_eq_zero.mp hsub
  exact hz.ne (by decide : (0 : Fin 4) ≠ 2) hz02

theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  refine ⟨fun _ => nodal_sum_zero, fun _ => range_subset_allowed, range_b3_eq, not_proj_alt4, ?_⟩
  rintro ⟨z, hbz⟩
  have hz : Function.Injective z := by
    intro p q hpq
    by_contra hne
    have hzero : OMA.S_mo_163851.b z p = 0 := by
      rw [OMA.S_mo_163851.b]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ q⟩)
        (by rw [hpq, sub_self])
    rw [hbz] at hzero
    fin_cases p <;> norm_num at hzero
  refine not_proj_alt4 ⟨z, 1, hz, fun k => ?_⟩
  have hbk : OMA.S_mo_163851.b z k = (![1, -1, 1, -1] : Fin 4 → ℂ) k := congrFun hbz k
  rw [hbk]
  fin_cases k <;> norm_num
