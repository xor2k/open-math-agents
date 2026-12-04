import OMAStatements.S_mo_296623

open OMA.S_mo_296623

lemma ks_card_le {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) ≤ Fintype.card α := by
  exact_mod_cast (Finset.card_filter_le (s := Finset.univ) (p := p)).trans_eq Finset.card_univ

lemma ks_rank_le (a b : ℕ) (π : Equiv.Perm (Fin (a+b))) : rankKS a b π ≤ 1 := by
  unfold rankKS
  apply Finset.sup'_le
  intro k hk
  let A := ((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ)
  let B := ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ)
  change |A / a - B / b| ≤ 1
  have ha : A ≤ a := by
    simpa [A] using ks_card_le (fun i : Fin a => (π (i.castAdd b)).val < k.val)
  have hb : B ≤ b := by
    simpa [B] using ks_card_le (fun j : Fin b => (π (j.natAdd a)).val < k.val)
  have hA : A / a ≤ 1 := div_le_one_of_le₀ ha (by positivity)
  have hB : B / b ≤ 1 := div_le_one_of_le₀ hb (by positivity)
  have hA' : 0 ≤ A / a := by dsimp [A]; positivity
  have hB' : 0 ≤ B / b := by dsimp [B]; positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma ks_rank_nonneg (a b : ℕ) (π : Equiv.Perm (Fin (a+b))) : 0 ≤ rankKS a b π := by
  unfold rankKS
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (a+b+1))))
  exact abs_nonneg _

lemma ks_rank_refl (a b : ℕ) (ha : 0 < a) :
    1 ≤ rankKS a b (Equiv.refl _) := by
  let k : Fin (a+b+1) := ⟨a, by omega⟩
  have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin (a+b+1))))
    (fun l =>
      |((Finset.univ.filter fun i : Fin a => ((Equiv.refl (Fin (a+b))) (i.castAdd b)).val < l.val).card : ℝ) / a -
        ((Finset.univ.filter fun j : Fin b => ((Equiv.refl (Fin (a+b))) (j.natAdd a)).val < l.val).card : ℝ) / b|)
    (Finset.mem_univ k)
  change _ ≤ rankKS a b (Equiv.refl _) at h
  have h₁ : (Finset.univ.filter fun i : Fin a => (i.castAdd b).val < k.val) = Finset.univ := by
    ext i
    simp [k]
  have h₂ : (Finset.univ.filter fun j : Fin b => (j.natAdd a).val < k.val) = ∅ := by
    ext j
    simp [k, Fin.val_natAdd]
  change |((Finset.univ.filter fun i : Fin a => (i.castAdd b).val < k.val).card : ℝ) / a -
    ((Finset.univ.filter fun j : Fin b => (j.natAdd a).val < k.val).card : ℝ) / b| ≤ _ at h
  simpa only [h₁, h₂, Finset.card_univ, Fintype.card_fin, Finset.card_empty, Nat.cast_zero,
    zero_div, sub_zero, div_self (by exact_mod_cast ha.ne' : (a : ℝ) ≠ 0), abs_one] using h

lemma ks_max_iff (a b n : ℕ) (hn : 0 < n) (x : ℝ)
    (ω : Fin n → Equiv.Perm (Fin (a+b))) :
    maxKS a b n ω ≤ x ↔ ∀ i, rankKS a b (ω i) ≤ x := by
  unfold maxKS
  constructor
  · intro h i
    have hi := Finset.le_sup' (s := (Finset.univ : Finset (Fin (n+1))))
      (fun j => if hj : j.val < n then rankKS a b (ω ⟨j.val, hj⟩) else 0)
      (Finset.mem_univ (i.castSucc))
    exact (by simpa [i.isLt] using hi.trans h)
  · intro h
    have hx : 0 ≤ x := (ks_rank_nonneg a b (ω ⟨0, hn⟩)).trans (h ⟨0, hn⟩)
    apply Finset.sup'_le
    intro j hj
    split
    · exact h _
    · exact hx

lemma ks_card_all {α : Type*} [Fintype α] (n : ℕ) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun ω : Fin n → α => ∀ i, p (ω i)).card =
      (Finset.univ.filter p).card ^ n := by
  classical
  let s : Finset α := Finset.univ.filter p
  let t : Finset (Fin n → α) := Finset.univ.filter fun ω => ∀ i, p (ω i)
  let e : (↥t) ≃ (Fin n → ↥s) :=
    { toFun := fun ω i => ⟨ω.val i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ω.property).2 i⟩⟩
      invFun := fun f => ⟨fun i => (f i).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (Finset.mem_filter.mp (f i).property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  simpa [Fintype.card_fun] using hc

lemma ks_count (a b n : ℕ) (hn : 0 < n) (x : ℝ) :
    ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x).card : ℝ) /
      Fintype.card (Fin n → Equiv.Perm (Fin (a+b))) =
    (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin (a+b)))) ^ n := by
  classical
  have he : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x) =
      (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => ∀ i, rankKS a b (ω i) ≤ x) := by
    ext ω
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ks_max_iff a b n hn x ω
  rw [he, ks_card_all n (fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x),
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, div_pow]

theorem OMA.solution : type_of% @OMA.S_mo_296623.main := by
  classical
  intro a b ha hb
  refine ⟨fun n hn x => ks_count a b n hn x, ?_⟩
  intro x
  let s : Finset (Equiv.Perm (Fin (a+b))) := Finset.univ.filter fun π => rankKS a b π ≤ x
  let q : ℝ := (s.card : ℝ) / Fintype.card (Equiv.Perm (Fin (a+b)))
  have hD : 0 < (Fintype.card (Equiv.Perm (Fin (a+b))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have he : (fun n : ℕ =>
    ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x).card : ℝ) /
      Fintype.card (Fin n → Equiv.Perm (Fin (a+b)))) =ᶠ[Filter.atTop] (fun n : ℕ => q ^ n) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact ks_count a b n (by omega) x
  refine Filter.Tendsto.congr' he.symm ?_
  by_cases hx : x < 1
  · rw [if_pos hx]
    have hs : s ⊂ (Finset.univ : Finset (Equiv.Perm (Fin (a+b)))) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro h
      have hm : Equiv.refl (Fin (a+b)) ∈ s := h.symm ▸ Finset.mem_univ _
      exact (not_le_of_gt hx) ((ks_rank_refl a b ha).trans (Finset.mem_filter.mp hm).2)
    have hq : q < 1 := by
      apply (div_lt_one hD).mpr
      exact_mod_cast (Finset.card_lt_card hs).trans_eq Finset.card_univ
    have hq₀ : 0 ≤ q := div_nonneg (by positivity) hD.le
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq
  · rw [if_neg hx]
    have hs : s = Finset.univ := by
      ext π
      simp [s, (ks_rank_le a b π).trans (le_of_not_gt hx)]
    have hq : q = 1 := by
      simp [q, hs, hD.ne']
    simpa [hq] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1))
