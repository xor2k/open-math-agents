import OMAStatements.S_mo_76461

open OMA.S_mo_76461

open Cardinal

namespace OMA.P76461

variable {Λ : Type}

lemma tail_symm {z w : ℕ → Λ} (h : Tail z w) : Tail w z := by
  unfold Tail at *
  simpa only [ne_comm] using h

lemma tail_trans {z w v : ℕ → Λ} (h : Tail z w) (h' : Tail w v) : Tail z v := by
  refine (h.union h').subset fun n hn => ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  exact hn (hcon.1.trans hcon.2)

lemma matches_eq {k : Key Λ} {z z' : ℕ → Λ} (h : Matches k z) (h' : Matches k z') :
    ∀ n ∈ k.1.pos, z n = z' n := by
  intro n hn
  have h1 : (n, z n) ∈ k.1.pos.val.map fun n => (n, z' n) := by
    rw [← h', h]
    exact Multiset.mem_map_of_mem (fun n => (n, z n)) hn
  obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 h1
  simp only [Prod.mk.injEq] at hm
  obtain ⟨rfl, hm⟩ := hm
  exact hm.symm

lemma yields_unique {Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop} (hD : IsName Dec) {z w w' : ℕ → Λ}
    {k : Key Λ} (h : Yields Dec z k w) (h' : Yields Dec z k w') : w = w' := by
  obtain ⟨y, hy, hm, hd⟩ := h
  obtain ⟨y', hy', hm', hd'⟩ := h'
  have ht : Tail y y' := tail_trans (tail_symm hy) hy'
  have heq := matches_eq hm hm'
  let q : Cond := ⟨k.1.pos, k.1.neg ∪ ht.toFinset, by
    rw [Finset.disjoint_union_right]
    refine ⟨k.1.disj, Finset.disjoint_left.2 fun n hn hn' => ?_⟩
    exact ht.mem_toFinset.1 hn' (heq n hn)⟩
  have hq : Stronger q k.1 := ⟨Finset.Subset.refl _, Finset.subset_union_left⟩
  have hag : Agree q y y' := by
    intro n hn
    by_contra hne
    exact hn (Finset.mem_union_right _ (ht.mem_toFinset.2 hne))
  exact hD.unique q y' w w' (hD.congr q y y' w hag (hD.mono _ _ _ _ hq hd))
    (hD.mono _ _ _ _ hq hd')

lemma yields_tail {Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop} (hD : IsName Dec) {z w : ℕ → Λ}
    {k : Key Λ} (h : Yields Dec z k w) : Tail z w := by
  obtain ⟨y, hy, -, hd⟩ := h
  refine tail_trans hy (k.1.neg.finite_toSet.subset fun n hn => ?_)
  by_contra hcon
  exact hn (hD.uniformizes _ _ _ hd n hcon)

lemma yields_congr {Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop} {z z' : ℕ → Λ} (h : Tail z z')
    (k : Key Λ) (w : ℕ → Λ) : Yields Dec z k w ↔ Yields Dec z' k w := by
  constructor
  · rintro ⟨y, hy, h1⟩
    exact ⟨y, tail_trans (tail_symm h) hy, h1⟩
  · rintro ⟨y, hy, h1⟩
    exact ⟨y, tail_trans h hy, h1⟩

lemma yields_exists {Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop} (hD : IsName Dec) (z : ℕ → Λ) :
    ∃ k w, Yields Dec z k w := by
  obtain ⟨q, -, w, hw⟩ := hD.dense ⟨∅, ∅, Finset.disjoint_empty_left _⟩ z
  exact ⟨(q, q.pos.val.map fun n => (n, z n)), w, z, by simp [Tail], rfl, hw⟩

lemma sel_spec (Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop) (lt : Key Λ → Key Λ → Prop)
    (hD : IsName Dec) (hlt : IsWellOrder (Key Λ) lt) :
    (∀ z, ∃! w, Sel Dec lt z w) ∧ (∀ z w, Sel Dec lt z w → Tail z w) ∧
      ∀ z z' w, Tail z z' → (Sel Dec lt z w ↔ Sel Dec lt z' w) := by
  refine ⟨fun z => ?_, ?_, ?_⟩
  · have hwf : WellFounded lt := hlt.toIsWellFounded.wf
    obtain ⟨k, ⟨w, hw⟩, hmin⟩ := hwf.has_min {k | ∃ w, Yields Dec z k w} (yields_exists hD z)
    refine ⟨w, ⟨k, hw, fun k' w' h' => hmin k' ⟨w', h'⟩⟩, ?_⟩
    rintro w' ⟨k', hw', hmin'⟩
    have hk : k' = k := by
      rcases Std.Trichotomous.trichotomous (r := lt) k' k (hmin k' ⟨w', hw'⟩) (hmin' k w hw) with h
      exact h
    subst hk
    exact yields_unique hD hw' hw
  · rintro z w ⟨k, hk, -⟩
    exact yields_tail hD hk
  · intro z z' w h
    unfold Sel
    simp only [yields_congr h]

lemma jonsson_eq (S : (ℕ → Λ) → ℕ → Λ) (z : ℕ → Λ) (n : ℕ) (h1 : z n ≠ S z n)
    (h2 : ∀ m, n < m → z m = S z m) : jonsson S z = S z n := by
  have h : ∃ n, z n ≠ S z n ∧ ∀ m, n < m → z m = S z m := ⟨n, h1, h2⟩
  unfold jonsson
  rw [dif_pos h]
  obtain ⟨a, b⟩ := h.choose_spec
  congr 1
  rcases lt_trichotomy h.choose n with hlt | heq | hgt
  · exact absurd (b n hlt) h1
  · exact heq
  · exact absurd (h2 _ hgt) a

lemma erdos_hajnal [Infinite Λ] (S : (ℕ → Λ) → ℕ → Λ) (hS : ∀ z, Tail z (S z))
    (hS' : ∀ z z', Tail z z' → S z = S z') :
    ∃ A : Set Λ, #A = #Λ ∧ ∀ Y ⊆ A, #Y = #Λ →
      ∀ a ∈ A, ∃ z : ℕ → Λ, (∀ n, z n ∈ Y) ∧ jonsson S z = a := by
  by_contra hcon
  push Not at hcon
  -- each large `A` has a point `a` and a large `Y ⊆ A \ {a}` such that `a` is not a value on `Y`
  have step : ∀ A : {A : Set Λ // #A = #Λ}, ∃ B : {A : Set Λ // #A = #Λ}, ∃ a ∈ A.1,
      B.1 ⊆ A.1 ∧ a ∉ B.1 ∧ ∀ z : ℕ → Λ, (∀ n, z n ∈ B.1) → jonsson S z ≠ a := by
    rintro ⟨A, hA⟩
    obtain ⟨Y, hYA, hY, a, ha, hno⟩ := hcon A hA
    have hinf : Set.Infinite Y := by
      rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hY]
      exact Cardinal.aleph0_le_mk Λ
    refine ⟨⟨Y \ {a}, ?_⟩, a, ha, Set.sdiff_subset.trans hYA, fun h => h.2 rfl,
      fun z hz => hno z fun n => (hz n).1⟩
    have : Infinite Y := hinf.to_subtype
    by_cases haY : a ∈ Y
    · have h1 := Cardinal.mk_sdiff_add_mk (Set.singleton_subset_iff.2 haY)
      rw [add_comm] at h1
      rw [← hY]
      refine Cardinal.eq_of_add_eq_of_aleph0_le h1 ?_ (Cardinal.aleph0_le_mk Y)
      rw [Cardinal.mk_singleton]
      exact lt_of_lt_of_le Cardinal.one_lt_aleph0 (Cardinal.aleph0_le_mk Y)
    · rw [← hY, Set.sdiff_singleton_eq_self haY]
  choose next pt hpt hsub hnot hval using step
  let A : ℕ → {A : Set Λ // #A = #Λ} := fun n => Nat.rec ⟨Set.univ, Cardinal.mk_univ⟩ (fun _ B => next B) n
  have hA : ∀ n, A (n + 1) = next (A n) := fun n => rfl
  have hanti : ∀ m n, m ≤ n → (A n).1 ⊆ (A m).1 := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact subset_rfl
    | succ n _ ih => rw [hA]; exact (hsub _).trans ih
  set b : ℕ → Λ := fun n => pt (A n) with hb
  have hbA : ∀ m n, m ≤ n → b n ∈ (A m).1 := fun m n h => hanti m n h (hpt (A n))
  -- `S b` agrees with `b` from `N` on
  obtain ⟨N, hN⟩ := (hS b).bddAbove
  have hN' : ∀ m, N < m → S b m = b m := by
    intro m hm
    by_contra hne
    exact absurd (hN (show b m ≠ S b m from fun h => hne h.symm)) (not_le.2 hm)
  set n := N + 1 with hn
  let y : ℕ → Λ := fun i => b (max i (n + 1))
  have hyb : Tail b y := by
    refine (Set.finite_Iio (n + 1)).subset fun i hi => ?_
    by_contra hcon
    simp only [Set.mem_Iio, not_lt] at hcon
    exact hi (by show b i = b (max i (n + 1)); rw [max_eq_left hcon])
  have hSy : S y = S b := (hS' _ _ hyb).symm
  have hyA : ∀ i, y i ∈ (next (A n)).1 := fun i => hbA (n + 1) _ (le_max_right _ _)
  have h1 : y n ≠ S y n := by
    rw [hSy, hN' n (Nat.lt_succ_self N)]
    intro h
    have := hyA n
    rw [h] at this
    exact hnot (A n) this
  have h2 : ∀ m, n < m → y m = S y m := by
    intro m hm
    rw [hSy, hN' m (by omega)]
    show b (max m (n + 1)) = b m
    rw [max_eq_left hm]
  refine hval (A n) y hyA ?_
  rw [jonsson_eq S y n h1 h2, hSy, hN' n (Nat.lt_succ_self N)]

end OMA.P76461

open OMA.P76461

theorem OMA.solution : type_of% @OMA.S_mo_76461.main := by
  intro Λ _
  refine ⟨sel_spec, erdos_hajnal, ?_⟩
  intro F F' j hj hF hJ a
  obtain ⟨z, hz, ha⟩ := hJ (Set.range j) (Cardinal.mk_range_eq j hj) a
  choose y hy using hz
  refine ⟨F y, ?_⟩
  rw [← hF, ← ha]
  congr 1
  exact funext hy
