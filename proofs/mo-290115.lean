import OMAStatements.S_mo_290115
import Mathlib

open OMA.S_mo_290115

theorem OMA.solution : type_of% @OMA.S_mo_290115.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ K
    have hverts : ∀ v : V, v ∈ vertices K ↔ ({v} : Finset V) ∈ K.faces := by
      intro v; constructor
      · intro hv
        rcases Finset.mem_biUnion.mp hv with ⟨σ, hσ, hvs⟩
        exact K.down_closed σ hσ {v} (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
      · intro hsv
        exact Finset.mem_biUnion.mpr ⟨{v}, hsv, Finset.mem_singleton_self v⟩
    have hsum_local : ∑ v ∈ vertices K, localEuler (link K v) =
        ∑ σ ∈ K.faces, ∑ v ∈ σ, (-1 : ℚ) ^ (σ.card - 1) / (σ.card : ℚ) := by
      have hterm : ∀ v ∈ vertices K,
          localEuler (link K v) =
            ∑ σ ∈ K.faces.filter (fun σ => v ∈ σ), (-1 : ℚ) ^ (σ.card - 1) / (σ.card : ℚ) := by
        intro v hv
        have hsv : ({v} : Finset V) ∈ K.faces := (hverts v).mp hv
        have hsv_mem : ({v} : Finset V) ∈ K.faces.filter (fun σ => v ∈ σ) :=
          Finset.mem_filter.mpr ⟨hsv, Finset.mem_singleton_self v⟩
        rw [← Finset.add_sum_erase _ _ hsv_mem]
        dsimp only [localEuler]
        have h1 : (-1 : ℚ) ^ (({v} : Finset V).card - 1) / (({v} : Finset V).card : ℚ) = 1 := by simp
        rw [h1]; congr 1
        refine Finset.sum_bij (fun τ _ => insert v τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          rcases Finset.mem_filter.mp hτ with ⟨hτK, hvτ, hins⟩
          have hne : τ.Nonempty := K.nonempty_mem τ hτK
          exact Finset.mem_erase.mpr ⟨by
            intro heq
            rcases hne with ⟨w, hw⟩
            have : w ∈ ({v} : Finset V) := heq ▸ Finset.mem_insert_of_mem hw
            have := Finset.mem_singleton.mp this
            subst this; exact hvτ hw,
            Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self v τ⟩⟩
        · intro τ₁ hτ₁ τ₂ hτ₂ heq
          have hv1 : v ∉ τ₁ := (Finset.mem_filter.mp hτ₁).2.1
          have hv2 : v ∉ τ₂ := (Finset.mem_filter.mp hτ₂).2.1
          have := congrArg (fun s => s.erase v) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        · intro σ hσ
          rcases Finset.mem_erase.mp hσ with ⟨hne_sing, hσf⟩
          rcases Finset.mem_filter.mp hσf with ⟨hσK, hvσ⟩
          refine ⟨σ.erase v, Finset.mem_filter.mpr ⟨?_, Finset.notMem_erase v σ, by
            rw [Finset.insert_erase hvσ]; exact hσK⟩, Finset.insert_erase hvσ⟩
          have hne_er : (σ.erase v).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hne_sing
            ext w; constructor
            · intro hw
              by_cases hwv : w = v
              · simp [hwv]
              · have : w ∈ σ.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
                rw [hempty] at this; exact absurd this (Finset.notMem_empty w)
            · intro hw; rw [Finset.mem_singleton.mp hw]; exact hvσ
          exact K.down_closed σ hσK (σ.erase v) (Finset.erase_subset v σ) hne_er
        · intro τ hτ
          have hvτ : v ∉ τ := (Finset.mem_filter.mp hτ).2.1
          have hc : (insert v τ).card = τ.card + 1 := Finset.card_insert_of_notMem hvτ
          rw [hc, Nat.add_sub_cancel]; push_cast; rfl
      rw [Finset.sum_congr rfl hterm]
      have hswap : ∑ v ∈ vertices K, ∑ σ ∈ K.faces.filter (fun σ => v ∈ σ), (-1 : ℚ) ^ (σ.card - 1) / (σ.card : ℚ) =
          ∑ v ∈ vertices K, ∑ σ ∈ K.faces, if v ∈ σ then (-1 : ℚ) ^ (σ.card - 1) / (σ.card : ℚ) else 0 :=
        Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [← Finset.sum_filter]
      have heq : (vertices K).filter (fun v => v ∈ σ) = σ := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨σ, hσ, h⟩, h⟩⟩
      rw [heq]
    rw [hsum_local]
    dsimp only [eulerChar]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hpos : (σ.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (K.nonempty_mem σ hσ).card_pos.ne'
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos]
  · intro V _ K ⟨hdim, h2face⟩
    have hsplit : K.faces =
        (K.faces.filter (fun σ => σ.card = 1)) ∪
        ((K.faces.filter (fun σ => σ.card = 2)) ∪
         (K.faces.filter (fun σ => σ.card = 3))) := by
      ext σ; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hσ
        have hpos := (K.nonempty_mem σ hσ).card_pos
        have hle := hdim σ hσ
        have h123 : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
        rcases h123 with h | h | h
        · left; exact ⟨hσ, h⟩
        · right; left; exact ⟨hσ, h⟩
        · right; right; exact ⟨hσ, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint (K.faces.filter (fun σ => σ.card = 1))
        ((K.faces.filter (fun σ => σ.card = 2)) ∪ (K.faces.filter (fun σ => σ.card = 3))) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h2 | h3 <;>
        [have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2] <;> omega
    have hd2 : Disjoint (K.faces.filter (fun σ => σ.card = 2))
        (K.faces.filter (fun σ => σ.card = 3)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    set V1 := K.faces.filter (fun σ => σ.card = 1)
    set E2 := K.faces.filter (fun σ => σ.card = 2)
    set F3 := K.faces.filter (fun σ => σ.card = 3)
    have heuler : eulerChar K = (V1.card : ℚ) - (E2.card : ℚ) + (F3.card : ℚ) := by
      dsimp only [eulerChar]
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      have h1 : ∑ σ ∈ V1, (-1 : ℚ) ^ (σ.card - 1) = (V1.card : ℚ) := by
        rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
        simp
      have h2 : ∑ σ ∈ E2, (-1 : ℚ) ^ (σ.card - 1) = -(E2.card : ℚ) := by
        rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
        simp
      have h3 : ∑ σ ∈ F3, (-1 : ℚ) ^ (σ.card - 1) = (F3.card : ℚ) := by
        rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
        simp
      rw [h1, h2, h3]; ring
    have hV : V1.card = (vertices K).card := by
      refine Finset.card_bij (fun σ hσ => (K.nonempty_mem σ (Finset.mem_filter.mp hσ).1).choose) ?_ ?_ ?_
      · intro σ hσ
        exact Finset.mem_biUnion.mpr ⟨σ, (Finset.mem_filter.mp hσ).1,
          (K.nonempty_mem σ (Finset.mem_filter.mp hσ).1).choose_spec⟩
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        have hc1 := (Finset.mem_filter.mp hσ₁).2
        have hc2 := (Finset.mem_filter.mp hσ₂).2
        have hs1 := Finset.eq_singleton_iff_unique_mem.mpr ⟨(K.nonempty_mem σ₁ (Finset.mem_filter.mp hσ₁).1).choose_spec,
          fun x hx => Finset.card_le_one.mp hc1.le x hx _ (K.nonempty_mem σ₁ (Finset.mem_filter.mp hσ₁).1).choose_spec⟩
        have hs2 := Finset.eq_singleton_iff_unique_mem.mpr ⟨(K.nonempty_mem σ₂ (Finset.mem_filter.mp hσ₂).1).choose_spec,
          fun x hx => Finset.card_le_one.mp hc2.le x hx _ (K.nonempty_mem σ₂ (Finset.mem_filter.mp hσ₂).1).choose_spec⟩
        rw [hs1, hs2, heq]
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨σ, hσ, hvs⟩
        have hsing : ({v} : Finset V) ∈ V1 := Finset.mem_filter.mpr
          ⟨K.down_closed σ hσ {v} (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v), Finset.card_singleton v⟩
        refine ⟨{v}, hsing, ?_⟩
        exact Finset.mem_singleton.mp (K.nonempty_mem {v} (Finset.mem_filter.mp hsing).1).choose_spec
    have hFE : 3 * F3.card = 2 * E2.card := by
      have hcnt1 : ∑ f ∈ F3, (E2.filter (fun e => e ⊆ f)).card = 3 * F3.card := by
        have h3 : ∀ f ∈ F3, (E2.filter (fun e => e ⊆ f)).card = 3 := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfK, hfc⟩
          have heq : E2.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
            ext e; simp only [E2, Finset.mem_filter, Finset.mem_powersetCard]; constructor
            · rintro ⟨⟨_, hc⟩, hsub⟩; exact ⟨hsub, hc⟩
            · rintro ⟨hsub, hc⟩
              exact ⟨⟨K.down_closed f hfK e hsub (Finset.card_pos.mp (by omega)), hc⟩, hsub⟩
          rw [heq, Finset.card_powersetCard, hfc]; decide
        rw [Finset.sum_congr rfl h3]; simp [mul_comm]
      have hcnt2 : ∑ e ∈ E2, (F3.filter (fun f => e ⊆ f)).card = 2 * E2.card := by
        have h2 : ∀ e ∈ E2, (F3.filter (fun f => e ⊆ f)).card = 2 := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heK, hec⟩
          have heq : F3.filter (fun f => e ⊆ f) = K.faces.filter (fun f => f.card = 3 ∧ e ⊆ f) := by
            ext f; simp [F3, and_assoc]
          rw [heq]; exact h2face e heK hec
        rw [Finset.sum_congr rfl h2]; simp [mul_comm]
      have hswap : ∑ f ∈ F3, (E2.filter (fun e => e ⊆ f)).card = ∑ e ∈ E2, (F3.filter (fun f => e ⊆ f)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [← hcnt1, hswap, hcnt2]
    have hdegE : ∑ v ∈ vertices K, vertDeg K v = 2 * E2.card := by
      have hdv : ∀ v ∈ vertices K, vertDeg K v = (E2.filter (fun e => v ∈ e)).card := by
        intro v _
        refine Finset.card_bij (fun τ _ => insert v τ) ?_ ?_ ?_
        · intro τ hτ
          rcases Finset.mem_filter.mp hτ with ⟨hτL, hc1⟩
          rcases Finset.mem_filter.mp hτL with ⟨_, hvτ, hins⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hins, by rw [Finset.card_insert_of_notMem hvτ, hc1]⟩,
            Finset.mem_insert_self v τ⟩
        · intro τ₁ hτ₁ τ₂ hτ₂ heq
          have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₁).1).2.1
          have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₂).1).2.1
          have := congrArg (fun s => s.erase v) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
          rcases Finset.mem_filter.mp heE with ⟨heK, hc2⟩
          have hc1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hc2]
          refine ⟨e.erase v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨K.down_closed e heK (e.erase v) (Finset.erase_subset v e) (Finset.card_pos.mp (by omega)),
             Finset.notMem_erase v e, by rw [Finset.insert_erase hve]; exact heK⟩, hc1⟩,
            Finset.insert_erase hve⟩
      rw [Finset.sum_congr rfl hdv]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have h2 : ∀ e ∈ E2, ∑ v ∈ vertices K, (if v ∈ e then 1 else 0) = 2 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heK, hec⟩
        rw [← Finset.card_filter]
        have heq : (vertices K).filter (fun v => v ∈ e) = e := by
          ext v; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨e, heK, h⟩, h⟩⟩
        rw [heq, hec]
      rw [Finset.sum_congr rfl h2]; simp [mul_comm]
    rw [heuler, hV]
    have hsum_rhs : ∑ v ∈ vertices K, (1 - (vertDeg K v : ℚ) / 6) =
        ((vertices K).card : ℚ) - (∑ v ∈ vertices K, (vertDeg K v : ℚ)) / 6 := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]; simp
    rw [hsum_rhs]
    have hFEq : (3 : ℚ) * (F3.card : ℚ) = 2 * (E2.card : ℚ) := by exact_mod_cast hFE
    have hdegEq : ∑ v ∈ vertices K, (vertDeg K v : ℚ) = 2 * (E2.card : ℚ) := by exact_mod_cast hdegE
    rw [hdegEq]; linarith
  · intro V _ K L hdisj
    dsimp only [eulerChar]
    apply Finset.sum_union
    rw [Finset.disjoint_left]; intro σ hK hL
    rcases K.nonempty_mem σ hK with ⟨v, hv⟩
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_biUnion.mpr ⟨σ, hK, hv⟩)
      (Finset.mem_biUnion.mpr ⟨σ, hL, hv⟩)
  · intro n
    have hstd_aux : ∀ m : ℕ, eulerChar (OMA.S_mo_290115.stdSimplex m) = 1 := by
      intro m
      have hbin : ∑ σ ∈ (Finset.univ : Finset (Fin (m + 1))).powerset, (-1 : ℚ) ^ σ.card = 0 := by
        rw [Finset.sum_powerset_apply_card (f := fun k => (-1 : ℚ) ^ k)]
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hadd := add_pow (-1 : ℚ) 1 (m + 1)
        simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero m), one_pow, mul_one] at hadd
        exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans hadd.symm
      have hsplit : ∑ σ ∈ (Finset.univ : Finset (Fin (m + 1))).powerset, (-1 : ℚ) ^ σ.card =
          1 + ∑ σ ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter Finset.Nonempty, (-1 : ℚ) ^ σ.card := by
        rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]
        simp only [Finset.card_empty, pow_zero]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp [Finset.nonempty_iff_ne_empty]
      have hneg : ∑ σ ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter Finset.Nonempty, (-1 : ℚ) ^ (σ.card - 1) =
          -(∑ σ ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter Finset.Nonempty, (-1 : ℚ) ^ σ.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hpos : 1 ≤ σ.card := (Finset.mem_filter.mp hσ).2.card_pos
        have := pow_succ (-1 : ℚ) (σ.card - 1)
        rw [Nat.sub_add_cancel hpos] at this
        linarith
      change ∑ σ ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter Finset.Nonempty, (-1 : ℚ) ^ (σ.card - 1) = 1
      linarith
    have hstd : eulerChar (OMA.S_mo_290115.stdSimplex n) = 1 := hstd_aux n
    have hbdry : eulerChar (bdrySimplex n) = 1 + (-1 : ℚ) ^ n := by
      have huniv : (OMA.S_mo_290115.stdSimplex (n + 1)).faces = insert Finset.univ (bdrySimplex n).faces := by
        ext σ; simp only [OMA.S_mo_290115.stdSimplex, bdrySimplex, Finset.mem_filter, Finset.mem_insert, Finset.mem_powerset, Finset.subset_univ, true_and]
        constructor
        · intro hne
          by_cases hfull : σ = Finset.univ
          · left; exact hfull
          · right; refine ⟨hne, ?_⟩
            have hlt : σ.card < (Finset.univ : Finset (Fin (n + 2))).card :=
              Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, hfull⟩)
            simpa using hlt
        · rintro (rfl | ⟨hne, _⟩)
          · exact Finset.univ_nonempty
          · exact hne
      have hnotmem : (Finset.univ : Finset (Fin (n + 2))) ∉ (bdrySimplex n).faces := by
        simp [bdrySimplex]
      have hstd1 : eulerChar (OMA.S_mo_290115.stdSimplex (n + 1)) = 1 := hstd_aux (n + 1)
      dsimp only [eulerChar] at hstd1 ⊢
      rw [huniv, Finset.sum_insert hnotmem] at hstd1
      have hcard : (-1 : ℚ) ^ ((Finset.univ : Finset (Fin (n + 2))).card - 1) = -(-1 : ℚ) ^ n := by
        rw [Finset.card_univ, Fintype.card_fin, show n + 2 - 1 = n + 1 by omega, pow_succ]; ring
      linarith
    exact ⟨hstd, hbdry⟩
