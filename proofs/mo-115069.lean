import OMAStatements.S_mo_115069

/-!
The Erdős–Rado sunflower lemma, using the maximal disjoint subfamily argument
recalled in §1.1 of Alweiss, Lovett, Wu, and Zhang, *Improved bounds for the
sunflower lemma* (https://eccc.weizmann.ac.il/report/2019/028/revision/1/).
The maximal-cardinality construction follows the prime-cover argument in
`proofs/Erdos535.erdos_535.variants.sunflower_erdos_rado.lean`.
-/

/-- The union of a maximal pairwise disjoint subfamily meets every nonempty member. -/
private theorem exists_disjoint_cover {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (hne : ∀ A ∈ F, A.Nonempty) :
    ∃ T ⊆ F, (T : Set (Finset α)).Pairwise Disjoint ∧
      ∀ A ∈ F, ∃ x ∈ T.biUnion id, x ∈ A := by
  classical
  let candidates := F.powerset.filter fun T : Finset (Finset α) =>
    (T : Set (Finset α)).Pairwise Disjoint
  have hnonempty : candidates.Nonempty := ⟨∅, by simp [candidates]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image candidates Finset.card hnonempty
  have hTF : T ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hpair : (T : Set (Finset α)).Pairwise Disjoint := (Finset.mem_filter.mp hT).2
  refine ⟨T, hTF, hpair, ?_⟩
  intro A hAF
  by_contra hmiss
  have hAT : A ∉ T := by
    intro hAT
    obtain ⟨x, hx⟩ := hne A hAF
    exact hmiss ⟨x, Finset.mem_biUnion.mpr ⟨A, hAT, hx⟩, hx⟩
  have hdisj (B : Finset α) (hBT : B ∈ T) : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hmiss ⟨x, Finset.mem_biUnion.mpr ⟨B, hBT, hxB⟩, hxA⟩
  have hins : insert A T ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hTF), ?_⟩
    rw [Finset.coe_insert]
    exact hpair.insert fun B hBT _ => ⟨hdisj B hBT, (hdisj B hBT).symm⟩
  have hbound := hmax (insert A T) hins
  rw [Finset.card_insert_of_notMem hAT] at hbound
  omega

theorem OMA.solution : type_of% @OMA.S_mo_115069.main := by
  intro α _ s k F
  classical
  induction s generalizing F with
  | zero =>
      intro huniform hlarge
      have hsub : F ⊆ ({∅} : Finset (Finset α)) := by
        intro A hA
        exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (huniform A hA))
      have hcard : F.card ≤ 1 := by simpa using Finset.card_le_card hsub
      simp at hlarge
      omega
  | succ s ih =>
      intro huniform hlarge
      obtain ⟨T, hTF, hpair, hcover⟩ := exists_disjoint_cover F (by
        intro A hA
        exact Finset.card_pos.mp (by rw [huniform A hA]; exact Nat.succ_pos s))
      by_cases hk : k ≤ T.card
      · obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq hk
        refine ⟨S, hST.trans hTF, hS, ∅, ?_⟩
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mp (hpair (hST hA) (hST hB) hne)
      · let U := T.biUnion id
        let fiber (x : α) := F.filter fun A => x ∈ A
        have hU : U.card ≤ (s + 1) * (k - 1) := by
          calc
            U.card ≤ T.card * (s + 1) :=
              Finset.card_biUnion_le_card_mul T id (s + 1) fun A hA =>
                (huniform A (hTF hA)).le
            _ ≤ (k - 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = (s + 1) * (k - 1) := Nat.mul_comm _ _
        have hsub : F ⊆ U.biUnion fiber := by
          intro A hA
          obtain ⟨x, hxU, hxA⟩ := hcover A hA
          exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have hbig : ∃ x ∈ U, s.factorial * (k - 1) ^ s < (fiber x).card := by
          by_contra! hsmall
          apply (not_le_of_gt hlarge)
          calc
            F.card ≤ (U.biUnion fiber).card := Finset.card_le_card hsub
            _ ≤ U.card * (s.factorial * (k - 1) ^ s) :=
              Finset.card_biUnion_le_card_mul U fiber _ hsmall
            _ ≤ ((s + 1) * (k - 1)) * (s.factorial * (k - 1) ^ s) :=
              Nat.mul_le_mul_right _ hU
            _ = (s + 1).factorial * (k - 1) ^ (s + 1) := by
              rw [Nat.factorial_succ, pow_succ]
              ac_rfl
        obtain ⟨x, -, hx⟩ := hbig
        let reduced := (fiber x).image fun A => A.erase x
        have hreduced : reduced.card = (fiber x).card := by
          apply Finset.card_image_of_injOn
          intro A hA B hB hAB
          exact Finset.erase_injOn' x (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2 hAB
        have huniform' : ∀ A ∈ reduced, A.card = s := by
          intro A hA
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
          rw [Finset.card_erase_of_mem hxB, huniform B hBF, Nat.add_sub_cancel]
        obtain ⟨S, hS, hcard, Y, hcore⟩ := ih reduced huniform' (hreduced ▸ hx)
        have hxnot (A : Finset α) (hA : A ∈ S) : x ∉ A := by
          obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp (hS hA)
          simp
        have hinj : Set.InjOn (insert x) (S : Set (Finset α)) := by
          intro A hA B hB hAB
          exact Finset.insert_erase_invOn.2.injOn (hxnot A hA) (hxnot B hB) hAB
        refine ⟨S.image (insert x), ?_, (Finset.card_image_of_injOn hinj).trans hcard,
          insert x Y, ?_⟩
        · intro A hA
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hS hB)
          obtain ⟨hCF, hxC⟩ := Finset.mem_filter.mp hC
          rwa [Finset.insert_erase hxC]
        · intro A hA B hB hne
          obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
          have hne' : A' ≠ B' := fun h => hne (congrArg (insert x) h)
          rw [← Finset.insert_inter_distrib, hcore A' hA' B' hB' hne']
