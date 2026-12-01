import OMAStatements.S_mo_70357

/-!
Characterization of attainable row-size bounds for two certificates under a union
promise: double-counting paired elements for necessity, and cyclic assignment of
the smaller certificate across `m - t + 1` consecutive rows for sufficiency.
-/

private lemma single_cert_construction {n m t s : ℕ} (hm : 0 < m)
    (ht_pos : 0 < t) (ht_le : t ≤ m) (X : Finset (Fin n))
    (hX : X.card * (m - t + 1) ≤ m * s) :
    ∃ S : Fin m → Finset (Fin n),
      (∀ i, (S i).card ≤ s) ∧ ∀ I : Finset (Fin m), t ≤ I.card → X ⊆ I.biUnion S := by
  let L := m - t + 1
  have hL_pos : 0 < L := by omega
  have hL_le : L ≤ m := by omega
  have hLt : L + t = m + 1 := by omega
  let k := X.card
  let e : Fin k ≃ X := X.equivFin.symm
  let pos : Fin k → Fin L → Fin m := fun q r => ⟨(q.1 * L + r.1) % m, Nat.mod_lt _ hm⟩
  let S : Fin m → Finset (Fin n) := fun i =>
    ((Finset.univ : Finset (Fin k × Fin L)).filter (fun qr => pos qr.1 qr.2 = i)).image
      (fun qr => (e qr.1).1)
  refine ⟨S, ?_, ?_⟩
  · intro i
    let F := (Finset.univ : Finset (Fin k × Fin L)).filter (fun qr => pos qr.1 qr.2 = i)
    have h1 : (S i).card ≤ F.card := Finset.card_image_le
    have h2 : F.card ≤ (Finset.range s).card := by
      refine Finset.card_le_card_of_injOn (fun qr => (qr.1.1 * L + qr.2.1) / m) ?_ ?_
      · intro qr hqr
        simp only [Finset.mem_coe, Finset.mem_range]
        have hq : qr.1.1 < k := qr.1.isLt
        have hr : qr.2.1 < L := qr.2.isLt
        have hlt_kL : qr.1.1 * L + qr.2.1 < k * L := by
          calc
            qr.1.1 * L + qr.2.1 < qr.1.1 * L + L := Nat.add_lt_add_left hr _
            _ = (qr.1.1 + 1) * L := by ring
            _ ≤ k * L := Nat.mul_le_mul_right L hq
        have hlt_ms : qr.1.1 * L + qr.2.1 < m * s := lt_of_lt_of_le hlt_kL hX
        exact Nat.div_lt_of_lt_mul hlt_ms
      · intro qr₁ hqr₁ qr₂ hqr₂ heq
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hqr₁ hqr₂
        have hmod₁ : (qr₁.1.1 * L + qr₁.2.1) % m = i.1 := by
          simpa [pos] using congrArg Fin.val hqr₁
        have hmod₂ : (qr₂.1.1 * L + qr₂.2.1) % m = i.1 := by
          simpa [pos] using congrArg Fin.val hqr₂
        dsimp only at heq
        have hsum : qr₁.1.1 * L + qr₁.2.1 = qr₂.1.1 * L + qr₂.2.1 := by
          have hdm₁ := Nat.div_add_mod (qr₁.1.1 * L + qr₁.2.1) m
          have hdm₂ := Nat.div_add_mod (qr₂.1.1 * L + qr₂.2.1) m
          rw [← hdm₁, ← hdm₂, heq, hmod₁, hmod₂]
        have hr₁ : qr₁.2.1 < L := qr₁.2.isLt
        have hr₂ : qr₂.2.1 < L := qr₂.2.isLt
        have hrem := congrArg (· % L) hsum
        rw [Nat.add_comm (qr₁.1.1 * L) qr₁.2.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁,
          Nat.add_comm (qr₂.1.1 * L) qr₂.2.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂] at hrem
        have hq_mul : qr₁.1.1 * L = qr₂.1.1 * L := by omega
        have hq_eq : qr₁.1.1 = qr₂.1.1 := Nat.eq_of_mul_eq_mul_right hL_pos hq_mul
        exact Prod.ext (Fin.ext hq_eq) (Fin.ext hrem)
    simpa [Finset.card_range] using le_trans h1 h2
  · intro I hI x hx
    let q : Fin k := e.symm ⟨x, hx⟩
    have hqx : (e q).1 = x := by
      have := e.apply_symm_apply ⟨x, hx⟩
      exact congrArg Subtype.val this
    let f : Fin L → Fin m := fun r => pos q r
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      have hmod : (q.1 * L + r₁.1) % m = (q.1 * L + r₂.1) % m := by
        simpa [f, pos] using congrArg Fin.val heq
      rcases le_total r₁.1 r₂.1 with hle | hle
      · have hdvd : m ∣ r₂.1 - r₁.1 := by
          have hmeq : (q.1 * L + r₁.1) ≡ (q.1 * L + r₂.1) [MOD m] := hmod
          have hsub := (Nat.modEq_iff_dvd' (Nat.add_le_add_left hle (q.1 * L))).mp hmeq
          have : q.1 * L + r₂.1 - (q.1 * L + r₁.1) = r₂.1 - r₁.1 := by omega
          rwa [this] at hsub
        have hlt : r₂.1 - r₁.1 < m := by
          have : r₂.1 < L := r₂.2
          omega
        have hzero : r₂.1 - r₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      · have hdvd : m ∣ r₁.1 - r₂.1 := by
          have hmeq : (q.1 * L + r₂.1) ≡ (q.1 * L + r₁.1) [MOD m] := hmod.symm
          have hsub := (Nat.modEq_iff_dvd' (Nat.add_le_add_left hle (q.1 * L))).mp hmeq
          have : q.1 * L + r₁.1 - (q.1 * L + r₂.1) = r₁.1 - r₂.1 := by omega
          rwa [this] at hsub
        have hlt : r₁.1 - r₂.1 < m := by
          have : r₁.1 < L := r₁.2
          omega
        have hzero : r₁.1 - r₂.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
    let J : Finset (Fin m) := Finset.univ.image f
    have hJ_card : J.card = L := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hJI_le : (J ∪ I).card ≤ m := by
      simpa using (J ∪ I).card_le_univ
    have hJI_inter : 0 < (J ∩ I).card := by
      have hcu := Finset.card_union_add_card_inter J I
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hJI_inter
    rcases Finset.mem_inter.mp hi with ⟨hiJ, hiI⟩
    rcases Finset.mem_image.mp hiJ with ⟨r, _, hrf⟩
    refine Finset.mem_biUnion.mpr ⟨i, hiI, ?_⟩
    refine Finset.mem_image.mpr ⟨(q, r), ?_, hqx⟩
    simp [f, hrf]

theorem OMA.solution : type_of% @OMA.S_mo_70357.main := by
  intro n m _ hm ε hε0 hεhalf A B s
  dsimp only
  set t := ⌈ε * (m : ℝ)⌉₊
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht_le_m : t ≤ m := by
    refine Nat.ceil_le.mpr ?_
    nlinarith
  have ht_iff : ∀ I : Finset (Fin m), ε * (m : ℝ) ≤ (I.card : ℝ) ↔ t ≤ I.card :=
    fun I => Nat.ceil_le.symm
  by_cases ht0 : t = 0
  · constructor
    · rintro ⟨S, _, hcov⟩
      have h0 : A ⊆ (∅ : Finset (Fin m)).biUnion S ∨ B ⊆ (∅ : Finset (Fin m)).biUnion S := by
        apply hcov ∅
        rw [ht_iff]
        omega
      simp only [Finset.biUnion_empty, Finset.subset_empty] at h0
      refine ⟨fun _ => h0, ?_⟩
      rcases h0 with rfl | rfl <;> simp
    · rintro ⟨htA, _⟩
      refine ⟨fun _ => ∅, fun _ => by simp, ?_⟩
      intro I _
      rcases htA ht0 with rfl | rfl
      · exact Or.inl (Finset.empty_subset _)
      · exact Or.inr (Finset.empty_subset _)
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    let L := m - t + 1
    have hL_pos : 0 < L := by omega
    constructor
    · rintro ⟨S, hcard, hcov⟩
      refine ⟨fun h => absurd h ht0, ?_⟩
      let c : Fin n → Finset (Fin m) := fun x => Finset.univ.filter (fun i => x ∈ S i)
      have hpair : ∀ a ∈ A, ∀ b ∈ B, L ≤ (c a ∪ c b).card := by
        intro a ha b hb
        by_contra hlt
        let I := (c a ∪ c b)ᶜ
        have hI_card : t ≤ I.card := by
          have hc : I.card + (c a ∪ c b).card = m := by
            simpa [I] using Finset.card_compl_add_card (c a ∪ c b)
          omega
        rcases hcov I ((ht_iff I).mpr hI_card) with hA | hB
        · rcases Finset.mem_biUnion.mp (hA ha) with ⟨i, hiI, hia⟩
          have hic : i ∈ c a ∪ c b := Finset.mem_union_left _ (by simp [c, hia])
          exact (Finset.mem_compl.mp hiI) hic
        · rcases Finset.mem_biUnion.mp (hB hb) with ⟨i, hiI, hib⟩
          have hic : i ∈ c a ∪ c b := Finset.mem_union_right _ (by simp [c, hib])
          exact (Finset.mem_compl.mp hiI) hic
      have hdouble : ∑ x : Fin n, (c x).card = ∑ i : Fin m, (S i).card := by
        have h1 : ∀ x : Fin n, (c x).card = ∑ i : Fin m, if x ∈ S i then 1 else 0 := by
          intro x
          dsimp [c]
          rw [Finset.card_filter]
        have h2 : ∀ i : Fin m, (S i).card = ∑ x : Fin n, if x ∈ S i then 1 else 0 := by
          intro i
          simp
        simp_rw [h1, h2]
        exact Finset.sum_comm
      have hsum_le : ∑ x : Fin n, (c x).card ≤ m * s := by
        rw [hdouble]
        calc
          ∑ i : Fin m, (S i).card ≤ ∑ _i : Fin m, s := Finset.sum_le_sum fun i _ => hcard i
          _ = m * s := by simp
      let D := A ∩ B
      let A' := A \ B
      let B' := B \ A
      let r := min A'.card B'.card
      have hDA' : Disjoint D A' := disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
      have hDB' : Disjoint D B' := disjoint_sdiff_self_right.mono_left Finset.inter_subset_left
      have hA'B' : Disjoint A' B' := disjoint_sdiff_self_left.mono_right Finset.sdiff_subset
      have hA_eq : A.card = D.card + A'.card := (Finset.card_inter_add_card_sdiff A B).symm
      have hB_eq : B.card = D.card + B'.card := by
        dsimp [D, B']
        rw [Finset.inter_comm]
        exact (Finset.card_inter_add_card_sdiff B A).symm
      have hmin_eq : min A.card B.card = D.card + r := by
        dsimp [r]
        omega
      have hD_sum : D.card * L ≤ ∑ x ∈ D, (c x).card := by
        calc
          D.card * L = ∑ _x ∈ D, L := by simp
          _ ≤ ∑ x ∈ D, (c x).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
            simpa using hpair x hxA x hxB
      obtain ⟨A'', hA''_sub, hA''_card⟩ := Finset.exists_subset_card_eq (min_le_left A'.card B'.card)
      obtain ⟨B'', hB''_sub, hB''_card⟩ := Finset.exists_subset_card_eq (min_le_right A'.card B'.card)
      let eA : Fin r ≃ A'' := (A''.equivFinOfCardEq hA''_card).symm
      let eB : Fin r ≃ B'' := (B''.equivFinOfCardEq hB''_card).symm
      have hr_sum : r * L ≤ ∑ x ∈ A', (c x).card + ∑ x ∈ B', (c x).card := by
        have hstep : r * L ≤ ∑ j : Fin r, (c (eA j).1).card + ∑ j : Fin r, (c (eB j).1).card := by
          calc
            r * L = ∑ _j : Fin r, L := by simp
            _ ≤ ∑ j : Fin r, ((c (eA j).1).card + (c (eB j).1).card) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have haA : (eA j).1 ∈ A := (Finset.sdiff_subset (hA''_sub (eA j).2))
              have hbB : (eB j).1 ∈ B := (Finset.sdiff_subset (hB''_sub (eB j).2))
              exact le_trans (hpair _ haA _ hbB) (Finset.card_union_le _ _)
            _ = ∑ j : Fin r, (c (eA j).1).card + ∑ j : Fin r, (c (eB j).1).card :=
              Finset.sum_add_distrib
        have hsumA : ∑ j : Fin r, (c (eA j).1).card = ∑ x ∈ A'', (c x).card := by
          rw [Fintype.sum_equiv eA (fun j => (c (eA j).1).card) (fun x => (c x.1).card) (fun _ => rfl)]
          exact Finset.sum_coe_sort A'' (fun x => (c x).card)
        have hsumB : ∑ j : Fin r, (c (eB j).1).card = ∑ x ∈ B'', (c x).card := by
          rw [Fintype.sum_equiv eB (fun j => (c (eB j).1).card) (fun x => (c x.1).card) (fun _ => rfl)]
          exact Finset.sum_coe_sort B'' (fun x => (c x).card)
        have hleA : ∑ x ∈ A'', (c x).card ≤ ∑ x ∈ A', (c x).card :=
          Finset.sum_le_sum_of_subset hA''_sub
        have hleB : ∑ x ∈ B'', (c x).card ≤ ∑ x ∈ B', (c x).card :=
          Finset.sum_le_sum_of_subset hB''_sub
        omega
      have htotal_sub : ∑ x ∈ D, (c x).card + (∑ x ∈ A', (c x).card + ∑ x ∈ B', (c x).card) ≤
          ∑ x : Fin n, (c x).card := by
        have hdisj : Disjoint D (A' ∪ B') := Finset.disjoint_union_right.mpr ⟨hDA', hDB'⟩
        have h1 : ∑ x ∈ D ∪ (A' ∪ B'), (c x).card =
            ∑ x ∈ D, (c x).card + (∑ x ∈ A', (c x).card + ∑ x ∈ B', (c x).card) := by
          rw [Finset.sum_union hdisj, Finset.sum_union hA'B']
        rw [← h1]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [hmin_eq, Nat.add_mul]
      exact le_trans (Nat.add_le_add hD_sum hr_sum) (le_trans htotal_sub hsum_le)
    · rintro ⟨_, hmin⟩
      rcases le_total A.card B.card with hAB | hBA
      · have hA : A.card * L ≤ m * s := by
          rwa [min_eq_left hAB] at hmin
        obtain ⟨S, hcard, hcov⟩ := single_cert_construction hm ht_pos ht_le_m A hA
        exact ⟨S, hcard, fun I hI => Or.inl (hcov I ((ht_iff I).mp hI))⟩
      · have hB : B.card * L ≤ m * s := by
          rwa [min_eq_right hBA] at hmin
        obtain ⟨S, hcard, hcov⟩ := single_cert_construction hm ht_pos ht_le_m B hB
        exact ⟨S, hcard, fun I hI => Or.inr (hcov I ((ht_iff I).mp hI))⟩
