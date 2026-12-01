import OMAStatements.S_mo_209676

/-!
Proof that D₁ ⋯ Dₙ(f₁ ⋯ fₙ) = 0 for commuting finite-difference operators satisfying
Dᵢ(fᵢ) = 0 and vanishing cyclic products, via shift operators Tᵢ = id + Dᵢ and an
inductive hypercube alternating-sum lemma based on finite-DAG sink peeling.
-/

namespace MO209676

section Combinatorial

variable {α : Type*} [DecidableEq α]

lemma exists_sink_of_no_cycle (W : Finset α) (hW : W.Nonempty) (E : α → α → Prop)
    (hno : ∀ m : ℕ, 0 < m → ∀ s : ℕ → α, s m = s 0 → (∀ k < m, s k ∈ W) →
      ∃ k < m, ¬ E (s k) (s (k + 1))) :
    ∃ x ∈ W, ∀ y ∈ W, ¬ E x y := by
  by_contra h
  push Not at h
  let next : α → α := fun x => if hx : x ∈ W then (h x hx).choose else x
  have hnext_mem : ∀ x ∈ W, next x ∈ W := by
    intro x hx
    simp only [next, dif_pos hx]
    exact (h x hx).choose_spec.1
  have hnext_edge : ∀ x ∈ W, E x (next x) := by
    intro x hx
    simp only [next, dif_pos hx]
    exact (h x hx).choose_spec.2
  obtain ⟨w₀, hw₀⟩ := hW
  let seq : ℕ → α := fun k => next^[k] w₀
  have hseq_mem : ∀ k : ℕ, seq k ∈ W := by
    intro k
    induction k with
    | zero => exact hw₀
    | succ k ih =>
      change next^[k + 1] w₀ ∈ W
      rw [Function.iterate_succ_apply']
      exact hnext_mem _ ih
  have hseq_edge : ∀ k : ℕ, E (seq k) (seq (k + 1)) := by
    intro k
    change E (seq k) (next^[k + 1] w₀)
    rw [Function.iterate_succ_apply']
    exact hnext_edge _ (hseq_mem k)
  let g : Fin (W.card + 1) → W := fun i => ⟨seq i.1, hseq_mem i.1⟩
  have hcard : Fintype.card W < Fintype.card (Fin (W.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨p, q, hpq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hpq_val : p.1 ≠ q.1 := Fin.val_ne_of_ne hpq
  have hseq_eq : seq p.1 = seq q.1 := congrArg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne hpq_val with hlt | hgt
  · let m := q.1 - p.1
    have hm : 0 < m := Nat.sub_pos_of_lt hlt
    let s : ℕ → α := fun k => seq (p.1 + k)
    have hs0 : s m = s 0 := by
      dsimp [s, m]
      rw [Nat.add_sub_cancel' hlt.le, hseq_eq.symm]
    have hsmem : ∀ k < m, s k ∈ W := fun k _ => hseq_mem (p.1 + k)
    obtain ⟨k, _, hk⟩ := hno m hm s hs0 hsmem
    apply hk
    simpa [s, Nat.add_assoc] using hseq_edge (p.1 + k)
  · let m := p.1 - q.1
    have hm : 0 < m := Nat.sub_pos_of_lt hgt
    let s : ℕ → α := fun k => seq (q.1 + k)
    have hs0 : s m = s 0 := by
      dsimp [s, m]
      rw [Nat.add_sub_cancel' hgt.le, hseq_eq]
    have hsmem : ∀ k < m, s k ∈ W := fun k _ => hseq_mem (q.1 + k)
    obtain ⟨k, _, hk⟩ := hno m hm s hs0 hsmem
    apply hk
    simpa [s, Nat.add_assoc] using hseq_edge (q.1 + k)

def SelfInv (a : Finset α → α → ℝ) : Prop :=
  ∀ S j, a (insert j S) j = a S j

def LayerDAG (a : Finset α → α → ℝ) : Prop :=
  ∀ S m, 0 < m → ∀ s : ℕ → α, s m = s 0 → (∀ k < m, s k ∉ S) →
    ∃ k < m, a (insert (s k) S) (s (k + 1)) = a S (s (k + 1))

lemma selfInv_sub {a : Finset α → α → ℝ} (ha : SelfInv a) (c : α → ℝ) :
    SelfInv (fun X j => a X j - c j) := by
  intro S j
  dsimp only
  rw [ha S j]

lemma layerDAG_sub {a : Finset α → α → ℝ} (ha : LayerDAG a) (c : α → ℝ) :
    LayerDAG (fun X j => a X j - c j) := by
  intro S m hm s hs0 hnot
  obtain ⟨k, hkm, hk⟩ := ha S m hm s hs0 hnot
  exact ⟨k, hkm, by dsimp only; rw [hk]⟩

lemma exists_eq_base {a : Finset α → α → ℝ} (hself : SelfInv a) (hdag : LayerDAG a) :
    ∀ k : ℕ, ∀ B S : Finset α, S.card = k → S.Nonempty → Disjoint B S →
      ∃ j ∈ S, a (B ∪ S) j = a B j := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B S hcard hS hdisj
    have hsink : ∃ x ∈ S, ∀ y ∈ S, ¬ (a (insert x B) y ≠ a B y) := by
      apply exists_sink_of_no_cycle S hS (fun x y => a (insert x B) y ≠ a B y)
      intro m hm s hs0 hmem
      have hnotB : ∀ t < m, s t ∉ B := by
        intro t ht
        exact Finset.disjoint_right.mp hdisj (hmem t ht)
      obtain ⟨t, htm, ht⟩ := hdag B m hm s hs0 hnotB
      exact ⟨t, htm, not_not.mpr ht⟩
    obtain ⟨x, hxS, hx⟩ := hsink
    have hxeq : ∀ y ∈ S, a (insert x B) y = a B y := fun y hy => not_not.mp (hx y hy)
    let S' := S.erase x
    by_cases hS' : S'.Nonempty
    · let B' := insert x B
      have hcard' : S'.card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hxS
      have hdisj' : Disjoint B' S' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase x S, hdisj.mono_right (Finset.erase_subset x S)⟩
      obtain ⟨j, hjS', hj⟩ := ih S'.card hcard' B' S' rfl hS' hdisj'
      have hjS : j ∈ S := Finset.mem_of_mem_erase hjS'
      have hunion : B' ∪ S' = B ∪ S := by
        ext z
        simp only [B', S', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hzx : z = x
        · subst hzx
          simp [hxS]
        · simp [hzx]
      rw [hunion] at hj
      exact ⟨j, hjS, hj.trans (hxeq j hjS)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      have hSuniv : S = {x} := by
        ext z
        by_cases hzx : z = x
        · subst hzx; simp [hxS]
        · have : z ∉ S' := by simp [hS']
          simp only [S', Finset.mem_erase, ne_eq, hzx, not_false_eq_true, true_and] at this
          simp [this, hzx]
      refine ⟨x, hxS, ?_⟩
      rw [hSuniv, Finset.union_singleton]
      exact hself B x

lemma prod_sub_base_eq_zero {a : Finset α → α → ℝ} (hself : SelfInv a) (hdag : LayerDAG a)
    {B U S : Finset α} (hU : U.Nonempty) (hdisj : Disjoint B U) (hSU : S ⊆ U) :
    ∏ j ∈ U, (a (B ∪ S) j - a B j) = 0 := by
  by_cases hS : S.Nonempty
  · obtain ⟨j, hjS, hj⟩ :=
      exists_eq_base hself hdag S.card B S rfl hS (hdisj.mono_right hSU)
    refine Finset.prod_eq_zero (hSU hjS) ?_
    rw [hj, sub_self]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    obtain ⟨j, hjU⟩ := hU
    refine Finset.prod_eq_zero hjU ?_
    rw [hS, Finset.union_empty, sub_self]

lemma sum_powerset_neg_one_pow_eq_zero {U : Finset α} (hU : U.Nonempty) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card = 0 := by
  obtain ⟨u, hu⟩ := hU
  let U' := U.erase u
  have hu' : u ∉ U' := Finset.notMem_erase u U
  have hUeq : insert u U' = U := Finset.insert_erase hu
  rw [← hUeq, Finset.powerset_insert]
  have hdisj : Disjoint U'.powerset (U'.powerset.image (insert u)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_powerset] at hS1
    rw [Finset.mem_image] at hS2
    obtain ⟨T, _, rfl⟩ := hS2
    exact hu' (hS1 (Finset.mem_insert_self u T))
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    have huS : u ∉ S := fun h => hu' (hS h)
    rw [Finset.card_insert_of_notMem huS, pow_succ, mul_neg_one]
    ring
  · intro S₁ hS₁ S₂ hS₂ hEq
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    have hu₁ : u ∉ S₁ := fun h => hu' (hS₁ h)
    have hu₂ : u ∉ S₂ := fun h => hu' (hS₂ h)
    have := congrArg (fun X => X.erase u) hEq
    simpa [Finset.erase_insert hu₁, Finset.erase_insert hu₂] using this

lemma prod_add_eq_sum_powerset (U : Finset α) (f g : α → ℝ) :
    ∏ j ∈ U, (f j + g j) = ∑ T ∈ U.powerset, (∏ j ∈ T, f j) * (∏ j ∈ U \ T, g j) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_powerset] at hT1
      rw [Finset.mem_image] at hT2
      obtain ⟨S, _, rfl⟩ := hT2
      exact ha (hT1 (Finset.mem_insert_self a S))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hsum1 : ∑ T ∈ U.powerset, (∏ j ∈ T, f j) * (∏ j ∈ insert a U \ T, g j) =
          ∑ T ∈ U.powerset, g a * ((∏ j ∈ T, f j) * (∏ j ∈ U \ T, g j)) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mem_powerset] at hT
        have haT : a ∉ T := fun h => ha (hT h)
        have hdiff : insert a U \ T = insert a (U \ T) := Finset.insert_sdiff_of_notMem U haT
        have haUT : a ∉ U \ T := fun h => ha (Finset.mem_sdiff.mp h).1
        rw [hdiff, Finset.prod_insert haUT]
        ring
      have hsum2 : ∑ T ∈ U.powerset, (∏ j ∈ insert a T, f j) * (∏ j ∈ insert a U \ insert a T, g j) =
          ∑ T ∈ U.powerset, f a * ((∏ j ∈ T, f j) * (∏ j ∈ U \ T, g j)) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mem_powerset] at hT
        have haT : a ∉ T := fun h => ha (hT h)
        have hsdiff : U \ insert a T = U \ T := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hnx⟩
            exact ⟨hx, fun h => hnx (Or.inr h)⟩
          · rintro ⟨hx, hnx⟩
            exact ⟨hx, fun h => h.elim (fun h => ha (h ▸ hx)) hnx⟩
        rw [Finset.prod_insert haT, Finset.insert_sdiff_insert, hsdiff]
        ring
      rw [hsum1, hsum2, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
      have ha₁ : a ∉ S₁ := fun h => ha (hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (hS₂ h)
      have := congrArg (fun X => X.erase a) hEq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this

lemma sum_powerset_split {U T : Finset α} (hTU : T ⊆ U) (F : Finset α → ℝ) :
    ∑ S ∈ U.powerset, F S =
      ∑ S₂ ∈ (U \ T).powerset, ∑ S₁ ∈ T.powerset, F (S₁ ∪ S₂) := by
  have hprod : ∑ S₂ ∈ (U \ T).powerset, ∑ S₁ ∈ T.powerset, F (S₁ ∪ S₂) =
      ∑ p ∈ T.powerset ×ˢ (U \ T).powerset, F (p.1 ∪ p.2) := by
    rw [Finset.sum_product_right]
  rw [hprod]
  refine (Finset.sum_nbij' (fun p : Finset α × Finset α => p.1 ∪ p.2)
    (fun S => (S ∩ T, S \ T)) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_powerset]
    exact Finset.union_subset (hp.1.trans hTU) (hp.2.trans Finset.sdiff_subset)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hS hx.1, hx.2⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxT⟩
        · exact hx1
        · exact False.elim ((Finset.mem_sdiff.mp (hp.2 hx2)).2 hxT)
      · intro hx1
        exact ⟨Or.inl hx1, hp.1 hx1⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxn⟩
        · exact False.elim (hxn (hp.1 hx1))
        · exact hx2
      · intro hx2
        exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hp.2 hx2)).2⟩
  · intro S _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · intro p _
    rfl

lemma hypercube_alt_sum_eq_zero :
    ∀ k : ℕ, ∀ a : Finset α → α → ℝ, SelfInv a → LayerDAG a →
      ∀ B U : Finset α, U.Nonempty → Disjoint B U → U.card = k →
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * ∏ j ∈ U, a (B ∪ S) j = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hself hdag B U hU hdisj hcard
    let b : Finset α → α → ℝ := fun X j => a X j - a B j
    have hbself : SelfInv b := selfInv_sub hself (a B)
    have hbdag : LayerDAG b := layerDAG_sub hdag (a B)
    have hrewrite : ∀ S : Finset α,
        ∏ j ∈ U, a (B ∪ S) j =
          ∑ T ∈ U.powerset, (∏ j ∈ T, b (B ∪ S) j) * (∏ j ∈ U \ T, a B j) := by
      intro S
      have hadd : (∏ j ∈ U, a (B ∪ S) j) = ∏ j ∈ U, (b (B ∪ S) j + a B j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [b]
      rw [hadd, prod_add_eq_sum_powerset]
    calc
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * ∏ j ∈ U, a (B ∪ S) j
          = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
              (-1 : ℝ) ^ S.card * ((∏ j ∈ T, b (B ∪ S) j) * (∏ j ∈ U \ T, a B j)) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [hrewrite S, Finset.mul_sum]
      _ = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
              (∏ j ∈ U \ T, a B j) * ((-1 : ℝ) ^ S.card * ∏ j ∈ T, b (B ∪ S) j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ T ∈ U.powerset, (∏ j ∈ U \ T, a B j) *
              ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * ∏ j ∈ T, b (B ∪ S) j := by
            refine Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]
      _ = 0 := by
            refine Finset.sum_eq_zero fun T hT => ?_
            rw [Finset.mem_powerset] at hT
            have hinner : ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card * ∏ j ∈ T, b (B ∪ S) j = 0 := by
              by_cases hTU : T = U
              · subst hTU
                refine Finset.sum_eq_zero fun S hS => ?_
                rw [Finset.mem_powerset] at hS
                rw [prod_sub_base_eq_zero hself hdag hU hdisj hS, mul_zero]
              · by_cases hTne : T.Nonempty
                · have hlt : T.card < k := by
                    rw [← hcard]
                    exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hT, hTU⟩)
                  rw [sum_powerset_split hT]
                  refine Finset.sum_eq_zero fun S₂ hS₂ => ?_
                  rw [Finset.mem_powerset] at hS₂
                  have hsub : ∑ S₁ ∈ T.powerset,
                      (-1 : ℝ) ^ (S₁ ∪ S₂).card * ∏ j ∈ T, b (B ∪ (S₁ ∪ S₂)) j =
                      (-1 : ℝ) ^ S₂.card *
                        ∑ S₁ ∈ T.powerset, (-1 : ℝ) ^ S₁.card * ∏ j ∈ T, b ((B ∪ S₂) ∪ S₁) j := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
                    rw [Finset.mem_powerset] at hS₁
                    have hdisj12 : Disjoint S₁ S₂ := by
                      rw [Finset.disjoint_left]
                      intro x hx1 hx2
                      exact (Finset.mem_sdiff.mp (hS₂ hx2)).2 (hS₁ hx1)
                    have hcard12 : (S₁ ∪ S₂).card = S₁.card + S₂.card :=
                      Finset.card_union_of_disjoint hdisj12
                    have hunion : B ∪ (S₁ ∪ S₂) = (B ∪ S₂) ∪ S₁ := by
                      ext x; simp [Finset.mem_union]; tauto
                    rw [hcard12, pow_add, hunion]
                    ring
                  rw [hsub]
                  have hdisjBS2 : Disjoint (B ∪ S₂) T := by
                    rw [Finset.disjoint_union_left]
                    refine ⟨hdisj.mono_right hT, ?_⟩
                    rw [Finset.disjoint_left]
                    intro x hx2 hxT
                    exact (Finset.mem_sdiff.mp (hS₂ hx2)).2 hxT
                  rw [ih T.card hlt b hbself hbdag (B ∪ S₂) T hTne hdisjBS2 rfl, mul_zero]
                · rw [Finset.not_nonempty_iff_eq_empty] at hTne
                  subst hTne
                  simpa using sum_powerset_neg_one_pow_eq_zero hU
            rw [hinner, mul_zero]

end Combinatorial

section Operators

variable {Y : Type*} {n : ℕ}
variable (D : Fin n → Module.End ℝ (Y → ℝ)) (f : Fin n → Y → ℝ)

noncomputable def T (i : Fin n) : Module.End ℝ (Y → ℝ) :=
  LinearMap.id + D i

lemma T_apply (i : Fin n) (g : Y → ℝ) : T D i g = g + D i g := rfl

lemma D_eq_T_sub (i : Fin n) (g : Y → ℝ) : D i g = T D i g - g := by
  rw [T_apply]
  ring

lemma T_mul (hmul : ∀ i (g h : Y → ℝ), D i (g * h) = g * D i h + h * D i g + D i g * D i h)
    (i : Fin n) (g h : Y → ℝ) : T D i (g * h) = T D i g * T D i h := by
  rw [T_apply, T_apply, T_apply, hmul i g h]
  ring

lemma T_comm (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (i j : Fin n) (g : Y → ℝ) : T D i (T D j g) = T D j (T D i g) := by
  simp only [T_apply, map_add, hcomm i j g]
  abel

lemma T_commute (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (i j : Fin n) : Commute (T D i) (T D j) := by
  apply LinearMap.ext
  intro g
  exact T_comm D hcomm i j g

lemma T_self (hself : ∀ i, D i (f i) = 0) (i : Fin n) : T D i (f i) = f i := by
  rw [T_apply, hself i, add_zero]

lemma T_commute_pairwise (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (S : Finset (Fin n)) : (S : Set (Fin n)).Pairwise (Function.onFun Commute (T D)) :=
  fun i _ j _ _ => T_commute D hcomm i j

noncomputable def T_set (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (S : Finset (Fin n)) : Module.End ℝ (Y → ℝ) :=
  S.noncommProd (T D) (T_commute_pairwise D hcomm S)

lemma T_set_empty (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (g : Y → ℝ) : T_set D hcomm ∅ g = g := by
  unfold T_set
  rw [Finset.noncommProd_empty]
  rfl

lemma T_set_insert (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (g : Y → ℝ) :
    T_set D hcomm (insert i S) g = T D i (T_set D hcomm S g) := by
  have h := Finset.noncommProd_insert_of_notMem S i (T D)
    (T_commute_pairwise D hcomm (insert i S)) hi
  change (T_set D hcomm (insert i S)) g = (T D i * T_set D hcomm S) g
  unfold T_set
  rw [h]

lemma T_set_comm_T (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (S : Finset (Fin n)) (i : Fin n) (g : Y → ℝ) :
    T_set D hcomm S (T D i g) = T D i (T_set D hcomm S g) := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [T_set_empty]
  | @insert j S hj ih =>
    rw [T_set_insert D hcomm hj, T_set_insert D hcomm hj, ih, T_comm D hcomm j i]

lemma T_set_insert_right (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (g : Y → ℝ) :
    T_set D hcomm (insert i S) g = T_set D hcomm S (T D i g) := by
  rw [T_set_insert D hcomm hi, T_set_comm_T D hcomm S i g]

lemma T_set_mul (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (hmul : ∀ i (g h : Y → ℝ), D i (g * h) = g * D i h + h * D i g + D i g * D i h)
    (S : Finset (Fin n)) (g h : Y → ℝ) :
    T_set D hcomm S (g * h) = T_set D hcomm S g * T_set D hcomm S h := by
  induction S using Finset.induction_on with
  | empty => simp [T_set_empty]
  | @insert i S hi ih =>
    rw [T_set_insert D hcomm hi, T_set_insert D hcomm hi, T_set_insert D hcomm hi, ih,
      T_mul D hmul]

lemma T_set_prod (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (hmul : ∀ i (g h : Y → ℝ), D i (g * h) = g * D i h + h * D i g + D i g * D i h)
    (S : Finset (Fin n)) {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (g : ι → Y → ℝ) :
    T_set D hcomm S (∏ k ∈ I, g k) = ∏ k ∈ I, T_set D hcomm S (g k) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a I ha hI ih =>
    rw [Finset.prod_cons, Finset.prod_cons, T_set_mul D hcomm hmul, ih]

lemma T_set_self (hself : ∀ i, D i (f i) = 0)
    (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (S : Finset (Fin n)) (j : Fin n) :
    T_set D hcomm (insert j S) (f j) = T_set D hcomm S (f j) := by
  by_cases hj : j ∈ S
  · rw [Finset.insert_eq_of_mem hj]
  · rw [T_set_insert_right D hcomm hj, T_self D f hself j]

lemma T_set_D (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (g : Y → ℝ) :
    T_set D hcomm S (D i g) = T_set D hcomm (insert i S) g - T_set D hcomm S g := by
  rw [D_eq_T_sub D i g, map_sub, T_set_insert_right D hcomm hi]

lemma foldr_D_eq_sum (hcomm : ∀ i j (g : Y → ℝ), D i (D j g) = D j (D i g))
    (l : List (Fin n)) (hl : l.Nodup) (g : Y → ℝ) :
    l.foldr (fun i h => D i h) g =
      ∑ S ∈ l.toFinset.powerset, (-1 : ℝ) ^ (l.length - S.card) • T_set D hcomm S g := by
  induction l with
  | nil => simp [T_set_empty]
  | cons a l' ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha_mem, hl'_nodup⟩ := hl
    have ha : a ∉ l'.toFinset := by simpa using ha_mem
    have hfold : (a :: l').foldr (fun i h => D i h) g = D a (l'.foldr (fun i h => D i h) g) := rfl
    rw [hfold, ih hl'_nodup, D_eq_T_sub D a, List.toFinset_cons, List.length_cons,
      Finset.powerset_insert]
    have hdisj : Disjoint l'.toFinset.powerset (l'.toFinset.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powerset] at hS1
      rw [Finset.mem_image] at hS2
      obtain ⟨T, _, rfl⟩ := hS2
      exact ha (hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hsum1 : ∑ S ∈ l'.toFinset.powerset,
          (-1 : ℝ) ^ (l'.length + 1 - S.card) • T_set D hcomm S g =
          - ∑ S ∈ l'.toFinset.powerset, (-1 : ℝ) ^ (l'.length - S.card) • T_set D hcomm S g := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_powerset] at hS
        have hle : S.card ≤ l'.length :=
          (Finset.card_le_card hS).trans (List.toFinset_card_le l')
        have hexp : l'.length + 1 - S.card = (l'.length - S.card) + 1 := by omega
        rw [hexp, pow_succ, mul_neg_one, neg_smul]
      have hsum2 : ∑ S ∈ l'.toFinset.powerset,
          (-1 : ℝ) ^ (l'.length + 1 - (insert a S).card) • T_set D hcomm (insert a S) g =
          T D a (∑ S ∈ l'.toFinset.powerset, (-1 : ℝ) ^ (l'.length - S.card) • T_set D hcomm S g) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_powerset] at hS
        have haS : a ∉ S := fun h => ha (hS h)
        rw [Finset.card_insert_of_notMem haS, Nat.add_sub_add_right,
          T_set_insert D hcomm haS, map_smul]
      rw [hsum1, hsum2]
      abel
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
      have ha₁ : a ∉ S₁ := fun h => ha (hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (hS₂ h)
      have := congrArg (fun X => X.erase a) hEq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this

end Operators

lemma neg_one_pow_sub {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
  have h1 : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ (n - k) = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by
      rw [mul_assoc, h2, mul_one]
    _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by rw [h1]

end MO209676

theorem OMA.solution : type_of% @OMA.S_mo_209676.main := by
  intro Y n hn D f hself hcomm hmul hcycle
  let l : List (Fin n) := List.ofFn (fun i : Fin n => i)
  have hl_nodup : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hl_len : l.length = n := List.length_ofFn
  have hl_finset : l.toFinset = Finset.univ := by
    ext i
    simp [l]
  rw [MO209676.foldr_D_eq_sum D hcomm l hl_nodup (∏ i, f i), hl_finset, hl_len]
  funext y
  rw [Finset.sum_apply]
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let a : Finset (Fin n) → Fin n → ℝ := fun S j => MO209676.T_set D hcomm S (f j) y
  have hself_a : MO209676.SelfInv a := by
    intro S j
    dsimp [a]
    rw [MO209676.T_set_self D f hself hcomm S j]
  have hdag_a : MO209676.LayerDAG a := by
    intro S m hm s hs0 hnot
    have hcyc := congrArg (fun g : Y → ℝ => MO209676.T_set D hcomm S g y) (hcycle m hm s hs0)
    rw [map_zero] at hcyc
    have hrange : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
    rw [MO209676.T_set_prod D hcomm hmul S (Finset.range m) hrange] at hcyc
    change (∏ k ∈ Finset.range m, MO209676.T_set D hcomm S (D (s k) (f (s (k + 1))))) y = 0 at hcyc
    rw [Finset.prod_apply, Finset.prod_eq_zero_iff] at hcyc
    obtain ⟨k, hk, hkz⟩ := hcyc
    rw [Finset.mem_range] at hk
    rw [MO209676.T_set_D D hcomm (hnot k hk), Pi.sub_apply, sub_eq_zero] at hkz
    exact ⟨k, hk, hkz⟩
  have hrewrite :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((-1 : ℝ) ^ (n - S.card) • MO209676.T_set D hcomm S (∏ i, f i)) y =
      (-1 : ℝ) ^ n *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (-1 : ℝ) ^ S.card * ∏ j ∈ Finset.univ, a (∅ ∪ S) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, MO209676.T_set_prod D hcomm hmul S Finset.univ huniv f,
      Finset.prod_apply, MO209676.neg_one_pow_sub (by simpa using S.card_le_univ),
      Finset.empty_union]
    dsimp [a]
    ring
  rw [hrewrite, MO209676.hypercube_alt_sum_eq_zero n a hself_a hdag_a ∅ Finset.univ huniv
    (Finset.disjoint_empty_left _) (by simp), mul_zero]
  rfl
