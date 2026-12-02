import OMAStatements.S_mo_375379

open Finset Set MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_375379

private abbrev Atoms (n : ℕ) := Index n → ℝ

private def momentLinear (n : ℕ) : Atoms n →ₗ[ℝ] Atoms n where
  toFun := moment
  map_add' x y := by
    funext s
    simp [moment, Finset.sum_add_distrib]
  map_smul' r x := by
    funext s
    simp [moment, smul_eq_mul, Finset.mul_sum]

-- The inclusion matrix is triangular with diagonal entries equal to one.
private lemma momentLinear_injective (n : ℕ) : Function.Injective (momentLinear n) := by
  intro x y hxy
  funext s
  induction s using (measure (fun t : Index n => n - t.card)).wf.induction with
  | h s ih =>
    have h := congrFun hxy s
    change moment x s = moment y s at h
    unfold moment at h
    have hs : s ∈ Finset.Ici s := Finset.mem_Ici.mpr le_rfl
    rw [← Finset.sum_erase_add _ x hs, ← Finset.sum_erase_add _ y hs] at h
    have ht : ∑ t ∈ (Finset.Ici s).erase s, x t =
        ∑ t ∈ (Finset.Ici s).erase s, y t := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨hne, hst⟩ := Finset.mem_erase.mp ht
      have hlt : s.card < t.card :=
        Finset.card_lt_card (lt_of_le_of_ne (Finset.mem_Ici.mp hst) hne.symm)
      have hcard : t.card ≤ n := card_finset_fin_le t
      apply ih t
      change n - t.card < n - s.card
      omega
    rw [ht] at h
    exact add_left_cancel h

private noncomputable def momentEquiv (n : ℕ) : Atoms n ≃L[ℝ] Atoms n :=
  (LinearEquiv.ofInjectiveEndo (momentLinear n) (momentLinear_injective n)).toContinuousLinearEquiv

private lemma momentEquiv_apply {n : ℕ} (x : Atoms n) (s : Index n) :
    momentEquiv n x s = moment x s := rfl

private abbrev Free (n k : ℕ) := {s : Index n // ¬ (s.card ≤ k ∧ s.card ≠ 1)}

private def singletonFree (n k : ℕ) (i : Fin n) : Free n k :=
  ⟨{i}, by simp⟩

private noncomputable def extendMoments {n k : ℕ} (y : Free n k → ℝ) : Atoms n :=
  fun s => if h : ¬ (s.card ≤ k ∧ s.card ≠ 1) then y ⟨s, h⟩
    else ∏ i ∈ s, y (singletonFree n k i)

private noncomputable def parametrize {n k : ℕ} (y : Free n k → ℝ) : Atoms n :=
  (momentEquiv n).symm (extendMoments y)

private noncomputable def project (n k : ℕ) : Atoms n →L[ℝ] (Free n k → ℝ) :=
  ContinuousLinearMap.pi fun s => (ContinuousLinearMap.proj s.val).comp
    (momentEquiv n).toContinuousLinearMap

private lemma project_apply {n k : ℕ} (x : Atoms n) (s : Free n k) :
    project n k x s = momentEquiv n x s.val := rfl

private lemma project_parametrize {n k : ℕ} (y : Free n k → ℝ) :
    project n k (parametrize y) = y := by
  funext s
  rw [project_apply, parametrize, ContinuousLinearEquiv.apply_symm_apply]
  exact dif_pos s.property

private lemma parametrize_contDiff {n k : ℕ} :
    ContDiff ℝ 1 (@parametrize n k) := by
  unfold parametrize
  apply (momentEquiv n).symm.toContinuousLinearMap.contDiff.comp
  apply contDiff_pi.mpr
  intro s
  by_cases h : ¬ (s.card ≤ k ∧ s.card ≠ 1)
  · simpa only [extendMoments, dif_pos h] using
      (contDiff_apply ℝ ℝ (⟨s, h⟩ : Free n k) :
        ContDiff ℝ 1 (fun y : Free n k → ℝ => y ⟨s, h⟩))
  · simp only [extendMoments, dif_neg h]
    exact contDiff_prod fun i _ => contDiff_apply ℝ ℝ (singletonFree n k i)

private lemma parametrize_equation {n k : ℕ} (y : Free n k → ℝ) (s : Index n)
    (hs : s.card ≤ k) :
    moment (parametrize y) s = ∏ i ∈ s, moment (parametrize y) {i} := by
  by_cases h : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp
  · have hm (t : Index n) : moment (parametrize y) t = extendMoments y t := by
      rw [← momentEquiv_apply, parametrize, ContinuousLinearEquiv.apply_symm_apply]
    simp only [hm]
    rw [extendMoments, dif_neg (not_not_intro ⟨hs, h⟩)]
    apply Finset.prod_congr rfl
    intro i _
    have hfree : ¬ (({i} : Index n).card ≤ k ∧ ({i} : Index n).card ≠ 1) :=
      (singletonFree n k i).property
    rw [extendMoments, dif_pos hfree]
    rfl

private lemma parametrize_project {n k : ℕ} {x : Atoms n} (hx : valid (k := k) x) :
    parametrize (project n k x) = x := by
  apply (momentEquiv n).injective
  rw [parametrize, ContinuousLinearEquiv.apply_symm_apply]
  funext s
  by_cases h : s.card ≤ k ∧ s.card ≠ 1
  · rw [extendMoments, dif_neg (not_not_intro h), momentEquiv_apply, hx.2 s h.1]
    apply Finset.prod_congr rfl
    intro i _
    exact project_apply x (singletonFree n k i)
  · rw [extendMoments, dif_pos h]
    exact project_apply x ⟨s, h⟩

private lemma uniform_valid (n k : ℕ) :
    valid (k := k) (fun _ : Index n => (1 / 2 : ℝ) ^ n) := by
  have hm (s : Index n) :
      moment (fun _ : Index n => (1 / 2 : ℝ) ^ n) s = (1 / 2 : ℝ) ^ s.card := by
    have hc : (Finset.Ici s).card = 2 ^ (n - s.card) := by
      have he : Finset.Ici s = Finset.Icc s Finset.univ := by
        ext t
        simp
      rw [he, Finset.card_Icc_finset (Finset.subset_univ s)]
      simp
    rw [moment, Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat]
    simp only [div_pow, one_pow, mul_one_div]
    have h₂ (m : ℕ) : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    apply (div_eq_div_iff (h₂ n) (h₂ s.card)).2
    rw [← pow_add, Nat.sub_add_cancel (card_finset_fin_le s), one_mul]
  refine ⟨fun _ => by positivity, fun s _ => ?_⟩
  simp only [hm, Finset.card_singleton, pow_one, Finset.prod_const]

-- adapted from `card_le_choose_of_uniform` in mo-219466.lean
private lemma card_layer (n j : ℕ) :
    (Finset.univ.filter fun s : Index n => s.card = j).card = Nat.choose n j := by
  rw [show Finset.univ.filter (fun s : Index n => s.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) by
    ext s
    simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_free (n k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Free n k) = 2 ^ n - ((∑ j ∈ Finset.range (k + 1), Nat.choose n j) - n) := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_subtype]
  let J := (Finset.range (k + 1)).erase 1
  have hFilter : (Finset.univ.filter fun s : Index n => s.card ≤ k ∧ s.card ≠ 1) =
      Finset.univ.filter fun s : Index n => s.card ∈ J := by
    ext s
    simp [J, and_comm]
  rw [hFilter, ← Finset.sum_card_fiberwise_eq_card_filter]
  simp only [card_layer]
  have hmem : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have h := Finset.sum_erase_add (Finset.range (k + 1)) (fun j => Nat.choose n j) hmem
  rw [Nat.choose_one_right] at h
  rw [← h, Nat.add_sub_cancel]

-- Positivity defines an open domain, and projection recovers the free moments.
private lemma dim_valid (n k : ℕ) :
    dimH {x : Atoms n | valid (k := k) x} = Fintype.card (Free n k) := by
  let V : Set (Atoms n) := {x | valid (k := k) x}
  let U : Set (Free n k → ℝ) := {y | ∀ s, 0 < parametrize y s}
  have hImage : parametrize '' U = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, parametrize_equation y⟩
    · intro hx
      have h := parametrize_project hx
      refine ⟨project n k x, ?_, h⟩
      change ∀ s, 0 < parametrize (project n k x) s
      rw [h]
      exact hx.1
  have hOpen : IsOpen U := by
    have hU : U = ⋂ s : Index n, {y : Free n k → ℝ | 0 < parametrize y s} := by
      ext y
      simp [U]
    rw [hU]
    exact isOpen_iInter_of_finite fun s =>
      isOpen_lt continuous_const ((continuous_apply s).comp parametrize_contDiff.continuous)
  have hNonempty : U.Nonempty := by
    let x : Atoms n := fun _ => (1 / 2 : ℝ) ^ n
    have hx : x ∈ V := uniform_valid n k
    rw [← hImage] at hx
    obtain ⟨y, hy, _⟩ := hx
    exact ⟨y, hy⟩
  have hDimU : dimH U = Fintype.card (Free n k) := by
    rw [Real.dimH_of_nonempty_interior, Module.finrank_fintype_fun_eq_card]
    rwa [hOpen.interior_eq]
  have hProject : project n k '' V = U := by
    rw [← hImage, Set.image_image]
    ext y
    simp only [Set.mem_image, project_parametrize, exists_eq_right]
  change dimH V = _
  rw [← hDimU]
  apply le_antisymm
  · rw [← hImage]
    exact parametrize_contDiff.contDiffOn.dimH_image_le (s := Set.univ) convex_univ
      (Set.subset_univ U)
  · rw [← hProject]
    exact (project n k).lipschitz.dimH_image_le V

theorem solution_aux (n k : ℕ) (hk : 1 ≤ k) :
    dimH {x : Index n → ℝ | valid (k := k) x} =
      (2 ^ n - ((∑ j ∈ Finset.range (k + 1), Nat.choose n j) - n) : ℕ) := by
  rw [dim_valid, card_free n k hk]

end OMA.S_mo_375379

theorem OMA.solution : type_of% @OMA.S_mo_375379.main := by
  intro n k hk _
  exact OMA.S_mo_375379.solution_aux n k hk
