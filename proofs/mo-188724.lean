import OMAStatements.S_mo_188724

open OMA.S_mo_188724

namespace OMA.Mo188724

variable {n : ℕ} {r : Fin n → ℕ}

abbrev AxisIndex (r : Fin n → ℕ) := Option (Σ i : Fin n, Fin (r i))

def axis (r : Fin n → ℕ) : AxisIndex r → Joint n r
  | none => fun _ => 0
  | some ⟨i, a⟩ => Function.update (fun _ => 0) i a.succ

lemma axis_value (i : Fin n) (a : Fin (r i)) :
    axis r (some ⟨i, a⟩) i = a.succ := by
  simp [axis]

lemma axis_eq_of_value (i : Fin n) (a : Fin (r i)) (k : AxisIndex r)
    (h : axis r k i = a.succ) : k = some ⟨i, a⟩ := by
  cases k with
  | none =>
    exact (a.succ_ne_zero h.symm).elim
  | some k =>
    obtain ⟨j, b⟩ := k
    by_cases hij : i = j
    · subst j
      have hab : b.succ = a.succ := (axis_value i b).symm.trans h
      simpa using hab
    · have hz : (0 : Fin (r i + 1)) = a.succ := by
        simpa [axis, Function.update_of_ne hij] using h
      exact (a.succ_ne_zero hz.symm).elim

lemma axis_injective (r : Fin n → ℕ) : Function.Injective (axis r) := by
  intro k l h
  cases l with
  | none =>
    cases k with
    | none => rfl
    | some k =>
      obtain ⟨i, a⟩ := k
      have hx := congrFun h i
      exact (a.succ_ne_zero ((axis_value i a).symm.trans hx)).elim
  | some l =>
    obtain ⟨i, a⟩ := l
    exact axis_eq_of_value i a k ((congrFun h i).trans (axis_value i a))

def axisCells (r : Fin n → ℕ) : Finset (Joint n r) :=
  Finset.univ.map ⟨axis r, axis_injective r⟩

lemma axisCells_card (r : Fin n → ℕ) :
    (axisCells r).card = 1 + ∑ i, r i := by
  simp [axisCells, Fintype.card_option, Fintype.card_sigma, Nat.add_comm]

lemma sum_marginal (p : Joint n r → ℝ) (i : Fin n) :
    ∑ a, marginal p i a = ∑ x, p x := by
  unfold marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

lemma marginal_sub (p q : Joint n r → ℝ) (i : Fin n) (a : Fin (r i + 1)) :
    marginal (fun x => p x - q x) i a = marginal p i a - marginal q i a := by
  classical
  unfold marginal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

lemma factor_sum (f : (i : Fin n) → Fin (r i + 1) → ℝ)
    (hf : ∀ i, ∑ a, f i a = 1) :
    ∑ x : Joint n r, ∏ i, f i (x i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hf]

lemma factor_marginal (f : (i : Fin n) → Fin (r i + 1) → ℝ)
    (hf : ∀ i, ∑ a, f i a = 1) (i : Fin n) (a : Fin (r i + 1)) :
    marginal (fun x : Joint n r => ∏ j, f j (x j)) i a = f i a := by
  classical
  let g (j : Fin n) (b : Fin (r j + 1)) :=
    if j = i ∧ b.val ≠ a.val then 0 else f j b
  have hpoint (x : Joint n r) :
      (if x i = a then ∏ j, f j (x j) else 0) = ∏ j, g j (x j) := by
    by_cases hx : x i = a
    · rw [if_pos hx]
      apply Fintype.prod_congr
      intro j
      by_cases hj : j = i
      · subst j
        simp [g, hx]
      · simp [g, hj]
    · rw [if_neg hx]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hv : (x i).val ≠ a.val := fun e => hx (Fin.ext e)
      simp [g, hv]
  unfold marginal
  simp_rw [hpoint]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : ∑ b, g i b = f i a := by
    rw [Finset.sum_eq_single a]
    · simp [g]
    · intro b _ hb
      have hv : b.val ≠ a.val := fun e => hb (Fin.ext e)
      simp [g, hv]
    · simp
  rw [hi]
  have hrest : (∏ j ∈ Finset.univ.erase i, ∑ b, g j b) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simpa [g, (Finset.mem_erase.mp hj).1] using hf j
  rw [hrest, mul_one]

lemma axis_supported_zero (d : Joint n r → ℝ)
    (hs : ∑ x, d x = 0)
    (hm : ∀ (i : Fin n) (a : Fin (r i)), marginal d i a.succ = 0)
    (hd : ∀ x, x ∉ axisCells r → d x = 0) : ∀ x, d x = 0 := by
  classical
  have haxis (i : Fin n) (a : Fin (r i)) :
      d (axis r (some ⟨i, a⟩)) = 0 := by
    have hh := hm i a
    unfold marginal at hh
    rw [Finset.sum_eq_single (axis r (some ⟨i, a⟩))] at hh
    · simpa [axis_value] using hh
    · intro y _ hy
      by_cases h : y i = a.succ
      · rw [if_pos h]
        apply hd y
        intro hmem
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hmem
        exact hy (congrArg (axis r) (axis_eq_of_value i a k h))
      · simp [h]
    · simp
  have hoff (y : Joint n r) (hy : y ≠ axis r none) : d y = 0 := by
    by_cases he : y ∈ axisCells r
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
      cases k with
      | none => exact (hy rfl).elim
      | some k => exact haxis k.1 k.2
    · exact hd y he
  intro y
  by_cases hy : y = axis r none
  · rw [hy]
    rwa [Finset.sum_eq_single (axis r none) (fun z _ hz => hoff z hz) (by simp)] at hs
  · exact hoff y hy

lemma complement_sufficient (r : Fin n → ℕ) :
    Sufficient (Finset.univ \ axisCells r) := by
  classical
  intro p _ hp h x
  let q (y : Joint n r) := ∏ i, marginal p i (y i)
  have hn (i : Fin n) : ∑ a, marginal p i a = 1 := (sum_marginal p i).trans hp
  have hq : ∑ y, q y = 1 := factor_sum _ hn
  have hqm (i : Fin n) (a : Fin (r i + 1)) :
      marginal q i a = marginal p i a := factor_marginal _ hn i a
  apply sub_eq_zero.mp
  apply axis_supported_zero (fun y => p y - q y)
  · rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  · intro i a
    rw [marginal_sub, hqm, sub_self]
  · intro y hy
    exact sub_eq_zero.mpr (h y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩))

lemma sufficient_direction (T : Finset (Joint n r)) (hT : Sufficient T)
    (d : Joint n r → ℝ) (hd : ∑ x, d x = 0)
    (hm : ∀ (i : Fin n) (a : Fin (r i + 1)), marginal d i a = 0)
    (ht : ∀ x ∈ T, d x = 0) : d = 0 := by
  classical
  let f (i : Fin n) (_ : Fin (r i + 1)) : ℝ := (↑(r i + 1) : ℝ)⁻¹
  have hf (i : Fin n) : ∑ a, f i a = 1 := by
    have hc : (↑(r i + 1) : ℝ) ≠ 0 := by positivity
    simpa only [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      mul_inv_cancel₀ hc
  let c : ℝ := ∏ i, (↑(r i + 1) : ℝ)⁻¹
  have hc : 0 < c := by
    apply Finset.prod_pos
    intro i _
    positivity
  let q : Joint n r → ℝ := fun x => ∏ i, f i (x i)
  have hqc (x : Joint n r) : q x = c := rfl
  have hq : ∑ x, q x = 1 := factor_sum f hf
  have hqm (i : Fin n) (a : Fin (r i + 1)) : marginal q i a = f i a :=
    factor_marginal f hf i a
  let B : ℝ := ∑ x, |d x|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun x _ => abs_nonneg (d x))
  have hBpos : 0 < 1 + B := by linarith
  let ε : ℝ := c / (1 + B)
  have hε : 0 < ε := div_pos hc hBpos
  have hεeq : ε * (1 + B) = c := div_mul_cancel₀ _ (ne_of_gt hBpos)
  let p (x : Joint n r) := q x + ε * d x
  have hp (x : Joint n r) : 0 ≤ p x := by
    have habs : |d x| ≤ B :=
      Finset.single_le_sum (fun y _ => abs_nonneg (d y)) (Finset.mem_univ x)
    have hneg : -B ≤ d x := (neg_le_neg habs).trans (neg_abs_le (d x))
    have hmul := mul_le_mul_of_nonneg_left hneg hε.le
    change 0 ≤ q x + ε * d x
    rw [hqc x]
    nlinarith only [hmul, hεeq, hε.le]
  have hps : ∑ x, p x = 1 := by
    simp [p, Finset.sum_add_distrib, ← Finset.mul_sum, hd, hq]
  have hpm (i : Fin n) (a : Fin (r i + 1)) : marginal p i a = f i a := by
    have hdist (x : Joint n r) :
        (if x i = a then p x else 0) =
        (if x i = a then q x else 0) + ε * (if x i = a then d x else 0) := by
      by_cases hx : x i = a <;> simp [hx, p]
    unfold marginal
    simp_rw [hdist]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change marginal q i a + ε * marginal d i a = f i a
    rw [hqm, hm, mul_zero, add_zero]
  have ht' (x : Joint n r) (hx : x ∈ T) :
      p x = ∏ i, marginal p i (x i) := by
    simp [hpm, p, ht x hx, q]
  funext x
  have he := hT p hp hps ht' x
  simp only [hpm] at he
  change q x + ε * d x = q x at he
  have hz : ε * d x = 0 := by linarith only [he]
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hε)

noncomputable def maskedSum (P : Joint n r → Prop) [DecidablePred P] :
    (Joint n r → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ x, if P x then p x else 0
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]

noncomputable def observations (T : Finset (Joint n r)) :
    (Joint n r → ℝ) →ₗ[ℝ] ((AxisIndex r ⊕ {x // x ∈ T}) → ℝ) :=
  LinearMap.pi (fun k =>
    match k with
    | Sum.inl none => maskedSum (fun _ => True)
    | Sum.inl (some ⟨i, a⟩) => maskedSum (fun x => x i = a.succ)
    | Sum.inr x => LinearMap.proj x.val)

lemma observations_injective (T : Finset (Joint n r)) (hT : Sufficient T) :
    Function.Injective (observations T) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hd
  have hs : ∑ x, d x = 0 := by
    simpa [observations, maskedSum] using congrFun hd (Sum.inl none)
  have hm (i : Fin n) (a : Fin (r i)) : marginal d i a.succ = 0 := by
    simpa [observations, maskedSum, marginal] using
      congrFun hd (Sum.inl (some ⟨i, a⟩))
  have hz (i : Fin n) : marginal d i 0 = 0 := by
    have h := sum_marginal d i
    rw [Fin.sum_univ_succ, hs] at h
    simpa [hm] using h
  apply sufficient_direction T hT d hs
  · intro i a
    exact Fin.cases (hz i) (hm i) a
  · intro x hx
    simpa [observations] using congrFun hd (Sum.inr ⟨x, hx⟩)

lemma joint_card (r : Fin n → ℕ) :
    Fintype.card (Joint n r) = ∏ i, (r i + 1) := by
  simp [Joint, Fintype.card_pi]

lemma sufficient_card (T : Finset (Joint n r)) (hT : Sufficient T) :
    Fintype.card (Joint n r) ≤ (axisCells r).card + T.card := by
  have h := LinearMap.finrank_le_finrank_of_injective (observations_injective T hT)
  simpa [Module.finrank_pi, Fintype.card_sum, axisCells, Fintype.card_coe] using h

end OMA.Mo188724

open OMA.Mo188724

theorem OMA.solution : type_of% @OMA.S_mo_188724.main := by
  classical
  intro n _ r
  let S : Finset (Joint n r) := Finset.univ \ axisCells r
  have hcard : S.card + (axisCells r).card = Fintype.card (Joint n r) := by
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (axisCells r))).trans
      Finset.card_univ
  refine ⟨S, complement_sufficient r, ?_, ?_⟩
  · rw [← joint_card, ← axisCells_card, ← hcard, Nat.add_sub_cancel]
  · intro T hT
    have h := sufficient_card T hT
    omega
