import OMAStatements.S_arxiv_1910_10347

open OMA.S_arxiv_1910_10347 Polynomial

namespace OMA.P_arxiv_1910_10347

open scoped Classical

variable {K : Type*} [Field K]

abbrev shift (R : Multiset ℤ) (c : ℤ) := R.map (· + c)
abbrev gap (m p : ℕ) : ℤ := Int.natAbs ((m : ℤ) - p)

lemma shift_add (R : Multiset ℤ) (c d : ℤ) :
    shift (shift R c) d = shift R (c + d) := by
  simp only [shift, Multiset.map_map, Function.comp_def, add_assoc]

lemma gap_symm (m p : ℕ) : gap m p = gap p m := by
  unfold gap
  rw [show (m : ℤ) - p = -((p : ℤ) - m) by ring, Int.natAbs_neg]

lemma gap_down (m p : ℕ) (h : p ≤ m) : gap m p = (m : ℤ) - p :=
  Int.natAbs_of_nonneg (by omega)

lemma gap_up (m p : ℕ) (h : m ≤ p) : gap m p = (p : ℤ) - m := by
  rw [gap_symm, gap_down p m h]

lemma product_form (u : K) (R : Multiset ℤ) (m p : ℕ) :
    uniformDenom u R m p =
      ∏ t ∈ Finset.range (min m p), baseDenom u (shift R (gap m p + 2 * t)) := by
  simp only [uniformDenom, shift, gap, add_assoc]

lemma base_monic (u : K) (R : Multiset ℤ) : (baseDenom u R).Monic :=
  monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma base_product (u : K) (R : Multiset ℤ) :
    baseDenom u R = ((R.map (fun r => u ^ r)).map (fun a => X - C a)).prod := by
  simp [baseDenom, Multiset.map_map, Function.comp_def]

lemma uniform_monic (u : K) (R : Multiset ℤ) (m p : ℕ) :
    (uniformDenom u R m p).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => base_monic _ _)

lemma uniform_symm (u : K) (R : Multiset ℤ) (m p : ℕ) :
    uniformDenom u R m p = uniformDenom u R p m := by
  rw [product_form, product_form, min_comm m p, gap_symm m p]

lemma rescale (u : K) (hu : u ≠ 0) (R : Multiset ℤ) (c : ℤ) :
    C (u ^ (c * (R.card : ℤ))) * (baseDenom u R).comp (C (u ^ (-c)) * X) =
      baseDenom u (shift R c) := by
  induction R using Multiset.induction_on with
  | empty => simp [baseDenom, shift]
  | cons r R ih =>
    have hlinear : C (u ^ c) * (C (u ^ (-c)) * X - C (u ^ r)) =
        X - C (u ^ (r + c)) := by
      rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, ← zpow_add₀ hu, ← zpow_add₀ hu]
      simp [add_comm]
    simp only [baseDenom, shift, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      Multiset.map_cons, Multiset.prod_cons, mul_add, mul_one, mul_comp, sub_comp, X_comp, C_comp]
    rw [zpow_add₀ hu (c * (R.card : ℤ)) c, C_mul,
      mul_comm (C (u ^ (c * (R.card : ℤ)))) (C (u ^ c)), mul_mul_mul_comm]
    change _ * (C (u ^ (c * (R.card : ℤ))) * (baseDenom u R).comp _) =
      (X - C (u ^ (r + c))) * baseDenom u (shift R c)
    rw [ih, hlinear]

lemma dorey (u : K) (R : Multiset ℤ) (m p : ℕ) (hm : 1 ≤ m) (hmp : m ≤ p) :
    uniformDenom u R m p =
        uniformDenom u (shift R 1) (m - 1) p * uniformDenom u (shift R (1 - (m : ℤ))) 1 p ∧
    uniformDenom u R m p =
        uniformDenom u (shift R (-1)) (m - 1) p * uniformDenom u (shift R ((m : ℤ) - 1)) 1 p := by
  have hm' : m - 1 + 1 = m := by omega
  have hp : 1 ≤ p := hm.trans hmp
  have hsub : m - 1 ≤ p := by omega
  simp only [product_form, min_eq_left hmp, min_eq_left hsub, min_eq_left hp,
    gap_up m p hmp, gap_up (m - 1) p hsub, gap_up 1 p hp, shift_add,
    Nat.cast_one, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    Nat.cast_zero, mul_zero, add_zero]
  constructor
  · conv_lhs => rw [← hm', Finset.prod_range_succ']
    congr 1
    · apply Finset.prod_congr rfl
      intro t ht
      congr 2
      omega
    · congr 2
      omega
  · conv_lhs => rw [← hm', Finset.prod_range_succ]
    congr 1
    · apply Finset.prod_congr rfl
      intro t ht
      congr 2
      omega
    · congr 2
      omega

lemma dorey_gt (u : K) (R : Multiset ℤ) (m p : ℕ) (h : p < m) :
    uniformDenom u R m p = uniformDenom u (shift R 1) (m - 1) p := by
  have hsub : p ≤ m - 1 := by omega
  simp only [product_form, min_eq_right h.le, min_eq_right hsub,
    gap_down m p h.le, gap_down (m - 1) p hsub, shift_add]
  apply Finset.prod_congr rfl
  intro t ht
  congr 2
  omega

lemma layer_count (u : K) (hinj : Function.Injective (fun e : ℤ => u ^ e))
    (a t : ℕ) (d e : ℤ) :
    ((Finset.Icc 1 a).val.map (fun s : ℕ => u ^ (d + 2 * ((s : ℤ) + t)))).countP
      (u ^ e = ·) =
      if ∃ s : ℕ, (1 ≤ s ∧ s ≤ a) ∧ d + 2 * ((s : ℤ) + t) = e then 1 else 0 := by
  classical
  rw [Multiset.countP_eq_card_filter, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  split
  · rename_i h
    obtain ⟨s, hs, he⟩ := h
    have hf : (Finset.Icc 1 a).filter
        (fun x : ℕ => u ^ e = u ^ (d + 2 * ((x : ℤ) + t))) = {s} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, hinj.eq_iff]
      constructor
      · intro hx
        omega
      · rintro rfl
        exact ⟨hs, he.symm⟩
    simp [Function.comp_def, hf]
  · rename_i h
    have hf : (Finset.Icc 1 a).filter
        (fun x : ℕ => u ^ e = u ^ (d + 2 * ((x : ℤ) + t))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, hinj.eq_iff]
      exact fun hx => h ⟨x, hx.1, hx.2.symm⟩
    simp [Function.comp_def, hf]

lemma count_layers (a b : ℕ) (d e : ℤ) :
    (∑ t ∈ Finset.range b,
      if ∃ s : ℕ, (1 ≤ s ∧ s ≤ a) ∧ d + 2 * ((s : ℤ) + t) = e then 1 else 0) =
    if d + 2 ≤ e ∧ (e - d) % 2 = 0 then
      let j := ((e - d) / 2).toNat
      if j ≤ a + b - 1 then min j (min a (min b (a + b - j))) else 0
    else 0 := by
  rw [← Finset.card_filter]
  split
  · rename_i h
    let j := ((e - d) / 2).toNat
    have hj : (j : ℤ) * 2 = e - d := by dsimp [j]; omega
    have hf : (Finset.range b).filter
        (fun t : ℕ => ∃ s : ℕ, (1 ≤ s ∧ s ≤ a) ∧ d + 2 * ((s : ℤ) + t) = e) =
        Finset.Ico (j - a) (min b j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
      constructor
      · rintro ⟨ht, s, hs, he⟩
        omega
      · intro ht
        exact ⟨by omega, j - t, by omega⟩
    rw [hf, Nat.card_Ico]
    change min b j - (j - a) =
      if j ≤ a + b - 1 then min j (min a (min b (a + b - j))) else 0
    split <;> omega
  · rename_i h
    have hf : (Finset.range b).filter
        (fun t : ℕ => ∃ s : ℕ, (1 ≤ s ∧ s ≤ a) ∧ d + 2 * ((s : ℤ) + t) = e) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨ht, s, hs, he⟩
      exact h (by omega)
    simp [hf]

lemma pole (u : K) (hinj : Function.Injective (fun e : ℤ => u ^ e))
    (n k l m p : ℕ) (e : ℤ) :
    (typeADenom u n k l m p).rootMultiplicity (u ^ e) = typeAPoleOrder n k l m p e := by
  classical
  rw [← count_roots, typeADenom, product_form, roots_prod _ _
    (by rw [← product_form]; exact (uniform_monic _ _ _ _).ne_zero), Multiset.count_bind]
  change (∑ t ∈ Finset.range (min m p), _) = _
  trans ∑ t ∈ Finset.range (min m p), if ∃ s : ℕ,
    (1 ≤ s ∧ s ≤ typeAMu1 n k l) ∧ gap k l + gap m p + 2 * ((s : ℤ) + t) = e then 1 else 0
  · apply Finset.sum_congr rfl
    intro t ht
    rw [base_product, roots_multiset_prod_X_sub_C]
    simp only [shift, typeABaseRoots, Multiset.map_map, Function.comp_def]
    unfold Multiset.count
    simp only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton,
      Multiset.map_map, Function.comp_def]
    have hexp (s : ℕ) : 2 * (s : ℤ) + gap k l + (gap m p + 2 * (t : ℤ)) =
        gap k l + gap m p + 2 * ((s : ℤ) + t) := by ring
    simpa only [hexp] using layer_count u hinj (typeAMu1 n k l) t (gap k l + gap m p) e
  · exact count_layers _ _ _ _

lemma diagram (n k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) :
    typeABaseRoots n (n - k) (n - l) = typeABaseRoots n k l := by
  have hg : gap (n - k) (n - l) = gap k l := by
    rw [gap_symm k l]
    have hd : ((n - k : ℕ) : ℤ) - ((n - l : ℕ) : ℤ) = (l : ℤ) - k := by omega
    simp only [gap, hd]
  have hmu : typeAMu1 n (n - k) (n - l) = typeAMu1 n k l := by
    unfold typeAMu1
    rw [show n - (n - k) = k by omega, show n - (n - l) = l by omega, min_comm]
  simp only [typeABaseRoots, hmu]
  change (Finset.Icc 1 (typeAMu1 n k l)).val.map (fun s => 2 * (s : ℤ) + gap (n-k) (n-l)) = _
  rw [hg]

lemma base_symm (n k l : ℕ) : typeABaseRoots n l k = typeABaseRoots n k l := by
  have h : typeAMu1 n l k = typeAMu1 n k l := by simp only [typeAMu1, min_comm l k, min_comm (n-l) (n-k)]
  simp only [typeABaseRoots, h]
  change (Finset.Icc 1 (typeAMu1 n k l)).val.map (fun s => 2 * (s : ℤ) + gap l k) = _
  rw [gap_symm l k]

end OMA.P_arxiv_1910_10347

open OMA.P_arxiv_1910_10347

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_10347.main := by
  classical
  intro K inst u hu hinj
  refine ⟨?_, rescale u hu, dorey u, dorey_gt u, fun n k l m p e _ _ _ _ _ _ _ =>
    pole u hinj n k l m p e, ?_, ?_⟩
  · intro R m p
    refine ⟨uniform_symm u R m p, uniform_monic u R m p, ?_⟩
    rw [uniformDenom, natDegree_prod_of_monic (h := fun _ _ => base_monic _ _)]
    simp only [base_product, natDegree_multiset_prod_X_sub_C_eq_card,
      Multiset.card_map, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro n k l m p hn hk hk' hl hl'
    unfold typeADenom
    rw [diagram n k l (by omega) (by omega), base_symm, uniform_symm u _ p m]
    exact ⟨rfl, rfl⟩
  · intro n k m hn hk hk' hm he
    have hh := pole u hinj n k k m m 0
    have hzero : typeAPoleOrder n k k m m 0 = 0 := by simp [typeAPoleOrder]
    rw [zpow_zero, hzero, ← count_roots] at hh
    have hnz : typeADenom u n k k m m ≠ 0 := (uniform_monic _ _ _ _).ne_zero
    have hmem := (mem_roots hnz).mpr (show IsRoot (typeADenom u n k k m m) 1 from he)
    have hpos := Multiset.count_pos.mpr hmem
    omega
