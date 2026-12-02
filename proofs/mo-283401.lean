import OMAStatements.S_mo_283401

open Finset

-- The exchange argument is adapted from `select_small_average` in proofs/Erdos81.erdos_81.variants.split.lean.
private lemma exists_cheapest_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (cost : α → ℝ) {k : ℕ} (hk : k ≤ S.card) :
    ∃ Q ⊆ S, Q.card = k ∧ ∀ a ∈ Q, ∀ b ∈ S, b ∉ Q → cost a ≤ cost b := by
  obtain ⟨Q, hQ, hmin⟩ := Finset.exists_min_image (S.powersetCard k)
    (fun T => ∑ a ∈ T, cost a) (Finset.powersetCard_nonempty.mpr hk)
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hQ
  refine ⟨Q, hsub, hcard, ?_⟩
  intro a ha b hb hbQ
  have hbErase : b ∉ Q.erase a := fun h => hbQ (Finset.mem_of_mem_erase h)
  have hsub' : insert b (Q.erase a) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hb, (Finset.erase_subset _ _).trans hsub⟩
  have hcard' : (insert b (Q.erase a)).card = k := by
    rw [Finset.card_insert_of_notMem hbErase, Finset.card_erase_of_mem ha]
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have h := hmin _ (Finset.mem_powersetCard.mpr ⟨hsub', hcard'⟩)
  rw [Finset.sum_insert hbErase] at h
  linarith only [h, Finset.sum_erase_add Q cost ha]

private lemma round_vertex_masses {α : Type*} [DecidableEq α] (S : Finset α)
    (mass cost : α → ℝ) (hm₀ : ∀ a ∈ S, 0 ≤ mass a) (hm₁ : ∀ a ∈ S, mass a ≤ 1)
    (hc : ∀ a ∈ S, 0 ≤ cost a) {k : ℕ} (hk : (k : ℝ) ≤ ∑ a ∈ S, mass a) :
    ∃ Q ⊆ S, Q.card = k ∧ (∑ a ∈ Q, cost a) ≤ ∑ a ∈ S, mass a * cost a := by
  have hcard : k ≤ S.card := by
    exact_mod_cast hk.trans (calc
      (∑ a ∈ S, mass a) ≤ ∑ _a ∈ S, (1 : ℝ) := Finset.sum_le_sum hm₁
      _ = (S.card : ℝ) := by simp)
  obtain ⟨Q, hsub, hQ, hcheap⟩ := exists_cheapest_subset S cost hcard
  refine ⟨Q, hsub, hQ, ?_⟩
  by_cases hne : Q.Nonempty
  · obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image Q cost hne
    -- Subtract the largest selected cost before comparing the contributions.
    have hbound (a) (ha : a ∈ S) :
        (if a ∈ Q then cost a - cost q else 0) ≤ mass a * (cost a - cost q) := by
      by_cases haQ : a ∈ Q
      · rw [if_pos haQ]
        simpa only [one_mul] using
          mul_le_mul_of_nonpos_right (hm₁ a ha) (sub_nonpos.mpr (hmax a haQ))
      · rw [if_neg haQ]
        exact mul_nonneg (hm₀ a ha) (sub_nonneg.mpr (hcheap q hq a ha haQ))
    have h := Finset.sum_le_sum hbound
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub] at h
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hQ] at h
    have hmass := mul_le_mul_of_nonneg_right hk (hc q (hsub hq))
    linarith only [h, hmass]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Finset.sum_nonneg fun a ha => mul_nonneg (hm₀ a ha) (hc a ha)

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx _ hdegree
  let edges (a : A) := E.filter (fun e => e.1 = a)
  let mass (a : A) := ∑ e ∈ edges a, x e
  have hmass (a : A) : (1 / 2 : ℝ) ≤ mass a ∧ mass a ≤ 1 := hdegree a
  have hmin (a : A) : ∃ e ∈ edges a, ∀ e' ∈ edges a, w e ≤ w e' := by
    apply Finset.exists_min_image
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hpos := (hmass a).1
    norm_num [mass, hempty] at hpos
  choose edge hedge hcheap using hmin
  have hleft (a : A) : (edge a).1 = a := (Finset.mem_filter.mp (hedge a)).2
  let rep : A ↪ A × B := ⟨edge, fun _ _ h => by
    simpa only [hleft] using congrArg Prod.fst h⟩
  have htotal : (∑ a, mass a) = ∑ e ∈ E, x e :=
    Finset.sum_fiberwise E Prod.fst x
  have hfloor : (Nat.floor (∑ e ∈ E, x e) : ℝ) ≤ ∑ a, mass a := by
    rw [htotal]
    exact Nat.floor_le (Finset.sum_nonneg hx)
  obtain ⟨Q, _, hcard, hcost⟩ := round_vertex_masses Finset.univ mass (w ∘ edge)
    (fun a _ => by linarith only [(hmass a).1])
    (fun a _ => (hmass a).2)
    (fun a _ => hw _ (Finset.mem_filter.mp (hedge a)).1) hfloor
  refine ⟨Q.map rep, ?_, ?_, by simpa using hcard, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    exact (Finset.mem_filter.mp (hedge a)).1
  · intro a
    have hsingle : ((Q.map rep).filter (fun e => e.1 = a)) ⊆ {edge a} := by
      intro e he
      obtain ⟨heQ, hea⟩ := Finset.mem_filter.mp he
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp heQ
      change (edge b).1 = a at hea
      rw [hleft] at hea
      exact Finset.mem_singleton.mpr (congrArg edge hea)
    simpa using Finset.card_le_card hsingle
  · rw [Finset.sum_map]
    calc
      (∑ a ∈ Q, w (rep a)) ≤ ∑ a, mass a * w (edge a) := hcost
      _ ≤ ∑ a, ∑ e ∈ edges a, x e * w e := by
        apply Finset.sum_le_sum
        intro a _
        change (∑ e ∈ edges a, x e) * w (edge a) ≤ ∑ e ∈ edges a, x e * w e
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_left (hcheap a e he) (hx e (Finset.mem_filter.mp he).1)
      _ = ∑ e ∈ E, x e * w e := Finset.sum_fiberwise E Prod.fst (fun e => x e * w e)
