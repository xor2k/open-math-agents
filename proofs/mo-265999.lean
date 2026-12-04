import OMAStatements.S_mo_265999
import Mathlib

namespace P265999
open OMA.S_mo_265999

def IsMatch {a b : ℕ} (A : Fin a → Fin b → Bool) (M : Finset (Fin a × Fin b)) : Prop :=
  (∀ e ∈ M, A e.1 e.2 = true) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

open Classical in
noncomputable def Mset {a b q : ℕ} (c : Fin a ⊕ Fin b → Fin q) : Finset (Fin a × Fin b) :=
  Finset.univ.filter (fun e => c (Sum.inl e.1) = c (Sum.inr e.2))

lemma mem_Mset {a b q : ℕ} (c : Fin a ⊕ Fin b → Fin q) (e : Fin a × Fin b) :
    e ∈ Mset c ↔ c (Sum.inl e.1) = c (Sum.inr e.2) := by
  simp [Mset]

lemma mem_of_eq {a b q : ℕ} {c : Fin a ⊕ Fin b → Fin q} {M : Finset (Fin a × Fin b)}
    (hc : Mset c = M) (e : Fin a × Fin b) : e ∈ M ↔ c (Sum.inl e.1) = c (Sum.inr e.2) := by
  rw [← hc, mem_Mset]

def Matched {a b : ℕ} (M : Finset (Fin a × Fin b)) (j : Fin b) : Prop := ∃ i, (i, j) ∈ M

lemma uniq1 {a b : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)} (hM : IsMatch A M)
    {i i' : Fin a} {j : Fin b} (h1 : (i, j) ∈ M) (h2 : (i', j) ∈ M) : i = i' := by
  by_contra hne
  have := (hM.2 _ h1 _ h2 (by simp [hne])).2
  exact this rfl

lemma uniq2 {a b : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)} (hM : IsMatch A M)
    {i : Fin a} {j j' : Fin b} (h1 : (i, j) ∈ M) (h2 : (i, j') ∈ M) : j = j' := by
  by_contra hne
  have := (hM.2 _ h1 _ h2 (by simp [hne])).1
  exact this rfl

lemma Mset_match {a b q : ℕ} (A : Fin a → Fin b → Bool) (c : Fin a ⊕ Fin b → Fin q)
    (hc : Proper A c) : IsMatch A (Mset c) := by
  refine ⟨fun e he => hc.2.2 _ _ ((mem_Mset c e).1 he), ?_⟩
  rintro ⟨i, j⟩ he ⟨i', j'⟩ hf hne
  rw [mem_Mset] at he hf
  simp only at he hf ⊢
  constructor
  · rintro rfl
    have : j = j' := hc.2.1 (he.symm.trans hf)
    exact hne (by rw [this])
  · rintro rfl
    have : i = i' := hc.1 (he.trans hf.symm)
    exact hne (by rw [this])

open Classical in
noncomputable def invC {a b q : ℕ} (M : Finset (Fin a × Fin b))
    (d : (Fin a ⊕ {j // ¬ Matched M j}) ↪ Fin q) : Fin a ⊕ Fin b → Fin q :=
  Sum.elim (fun i => d (Sum.inl i))
    (fun j => if h : Matched M j then d (Sum.inl h.choose) else d (Sum.inr ⟨j, h⟩))

lemma invC_proper {a b q : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (hM : IsMatch A M) (d : (Fin a ⊕ {j // ¬ Matched M j}) ↪ Fin q) :
    Proper A (invC M d) ∧ Mset (invC M d) = M := by
  have key : ∀ i j, invC M d (Sum.inl i) = invC M d (Sum.inr j) ↔ (i, j) ∈ M := by
    intro i j
    simp only [invC, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro h
      split_ifs at h with hm
      · have := d.injective h
        simp only [Sum.inl.injEq] at this
        rw [this]; exact hm.choose_spec
      · exact absurd (d.injective h) (by simp)
    · intro h
      have hm : Matched M j := ⟨i, h⟩
      rw [dif_pos hm, uniq1 hM h hm.choose_spec]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i i' h
    simpa [invC] using d.injective h
  · intro j j' h
    simp only [invC, Sum.elim_inr] at h
    split_ifs at h with h1 h2 h2
    · have := d.injective h
      simp only [Sum.inl.injEq] at this
      have e1 := h1.choose_spec
      rw [this] at e1
      exact uniq2 hM e1 h2.choose_spec
    · exact absurd (d.injective h) (by simp)
    · exact absurd (d.injective h) (by simp)
    · have := d.injective h
      simpa using this
  · intro i j h
    exact hM.1 _ ((key i j).1 h)
  · ext ⟨i, j⟩
    rw [mem_Mset]
    exact key i j

lemma toEmb_inj {a b q : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (c : Fin a ⊕ Fin b → Fin q) (hc : Proper A c ∧ Mset c = M) :
    Function.Injective (Sum.elim (fun i => c (Sum.inl i))
      (fun j : {j // ¬ Matched M j} => c (Sum.inr j.1))) := by
  apply Function.Injective.sumElim hc.1.1
  · intro j j' h
    exact Subtype.ext (hc.1.2.1 h)
  · intro i j h
    apply j.2
    refine ⟨i, ?_⟩
    exact (mem_of_eq hc.2 (i, j.1)).2 h

noncomputable def fiberEquiv {a b q : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (hM : IsMatch A M) :
    {c : Fin a ⊕ Fin b → Fin q // Proper A c ∧ Mset c = M} ≃
      ((Fin a ⊕ {j // ¬ Matched M j}) ↪ Fin q) where
  toFun c := ⟨_, toEmb_inj c.1 c.2⟩
  invFun d := ⟨invC M d, invC_proper hM d⟩
  left_inv := by
    rintro ⟨c, hc⟩
    apply Subtype.ext
    funext x
    rcases x with i | j
    · rfl
    · simp only [invC, Sum.elim_inr, Function.Embedding.coeFn_mk]
      split_ifs with h
      · exact (mem_of_eq hc.2 _).1 h.choose_spec
      · rfl
  right_inv := by
    intro d
    ext x
    rcases x with i | ⟨j, hj⟩
    · rfl
    · simp [invC, hj]

lemma card_snd {a b : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (hM : IsMatch A M) : (M.image Prod.snd).card = M.card := by
  apply Finset.card_image_of_injOn
  rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 h
  simp only at h
  subst h
  rw [uniq1 hM h1 h2]

lemma card_fst {a b : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (hM : IsMatch A M) : (M.image Prod.fst).card = M.card := by
  apply Finset.card_image_of_injOn
  rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 h
  simp only at h
  subst h
  rw [uniq2 hM h1 h2]

lemma card_le_b {a b : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (hM : IsMatch A M) : M.card ≤ b := by
  rw [← card_snd hM]
  simpa using Finset.card_le_univ (M.image Prod.snd)

lemma card_le_a {a b : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (hM : IsMatch A M) : M.card ≤ a := by
  rw [← card_fst hM]
  simpa using Finset.card_le_univ (M.image Prod.fst)

open Classical in
lemma fiber_card {a b q : ℕ} {A : Fin a → Fin b → Bool} {M : Finset (Fin a × Fin b)}
    (hM : IsMatch A M) :
    Fintype.card {c : Fin a ⊕ Fin b → Fin q // Proper A c ∧ Mset c = M} =
      q.descFactorial (a + b - M.card) := by
  classical
  rw [Fintype.card_congr (fiberEquiv hM), Fintype.card_embedding_eq, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
  have h : Fintype.card {j // Matched M j} = M.card := by
    rw [Fintype.card_subtype, ← card_snd hM]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, h⟩ => ⟨(i, j), h, rfl⟩, fun ⟨e, he, h⟩ => ⟨e.1, by rw [← h]; exact he⟩⟩
  rw [h]
  have := card_le_b hM
  congr 1
  omega

end P265999

open OMA.S_mo_265999 P265999 in
theorem OMA.solution : type_of% @OMA.S_mo_265999.main := by
  classical
  have part1 : ∀ (a b q : ℕ) (A : Fin a → Fin b → Bool),
      coloringCount A q =
        ∑ k ∈ Finset.range (min a b + 1),
          matchingCount A k * q.descFactorial (a + b - k) := by
    intro a b q A
    let T := (Finset.univ : Finset (Fin a × Fin b)).powerset.filter (IsMatch A)
    have hL : coloringCount A q = ∑ M ∈ T, q.descFactorial (a + b - M.card) := by
      unfold coloringCount
      rw [Finset.card_eq_sum_card_fiberwise (f := Mset) (t := T)]
      · apply Finset.sum_congr rfl
        intro M hM
        have hM' : IsMatch A M := (Finset.mem_filter.1 hM).2
        rw [← fiber_card (q := q) hM', Fintype.card_subtype, Finset.filter_filter]
      · intro c hc
        rw [Finset.mem_coe]
        simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        exact Mset_match A c (Finset.mem_filter.1 hc).2
    rw [hL]
    have hk : ∀ k, matchingCount A k = (T.filter (fun M => M.card = k)).card := by
      intro k
      unfold matchingCount
      congr 1
      ext M
      simp only [T, IsMatch, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      tauto
    simp_rw [hk]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (min a b + 1))]
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_const_nat]
      intro M hM
      rw [(Finset.mem_filter.1 hM).2]
    · intro M hM
      have hM' : IsMatch A M := (Finset.mem_filter.1 hM).2
      have := card_le_a hM'
      have := card_le_b hM'
      simp only [Finset.mem_range]
      omega
  refine ⟨part1, ?_⟩
  intro n A
  rw [part1, min_self, Finset.sum_range_succ, Finset.sum_eq_zero]
  · have e : n + n - n = n := by omega
    rw [e, Nat.descFactorial_self, zero_add, mul_comm]
    congr 1
    unfold matchingCount permanent
    symm
    apply Finset.card_bij (fun σ _ => (Finset.univ.image (fun i => (i, σ i))))
    · intro σ hσ
      have hσ' := (Finset.mem_filter.1 hσ).2
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h)]
        simp
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
        exact hσ' i
      · intro e he f hf hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hf
        have hij : i ≠ j := fun h => hne (by rw [h])
        exact ⟨hij, fun h => hij (σ.injective h)⟩
    · intro σ _ τ _ h
      ext i
      have : (i, σ i) ∈ Finset.univ.image (fun i => (i, τ i)) := by
        rw [← h]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.1 this
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, h2⟩ := hj
      rw [h2]
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hM
      obtain ⟨hc, hA, hm⟩ := hM
      have hM' : IsMatch A M := ⟨hA, hm⟩
      have himg : M.image Prod.fst = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [card_fst hM', hc, Fintype.card_fin]
      have hex : ∀ i, ∃ e ∈ M, e.1 = i := by
        intro i
        have : i ∈ M.image Prod.fst := by rw [himg]; exact Finset.mem_univ _
        simpa using this
      let f : Fin n → Fin n := fun i => (hex i).choose.2
      have hfm : ∀ i, (i, f i) ∈ M := by
        intro i
        have h1 := (hex i).choose_spec
        have : (hex i).choose = (i, f i) := Prod.ext h1.2 rfl
        rw [← this]; exact h1.1
      have finj : Function.Injective f := by
        intro i j h
        exact uniq1 hM' (hfm i) (h ▸ hfm j)
      let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
      have hsub : Finset.univ.image (fun i => (i, σ i)) ⊆ M := by
        intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
        exact hfm i
      have hcard : M.card ≤ (Finset.univ.image (fun i => (i, σ i))).card := by
        rw [Finset.card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h), hc]
        simp
      refine ⟨σ, ?_, Finset.eq_of_subset_of_card_le hsub hcard⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      exact hA _ (hfm i)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega), mul_zero]
