import OMAStatements.S_mo_111568

open OMA.S_mo_111568

private lemma hist_cons {n : ℕ} (w : Word n) (l : List (Word n))
    (f : Word n → Level n) :
    hist (w :: l) f = bump w (f w) + hist l f := rfl

private lemma mem_table_iff {n : ℕ} (l : List (Word n)) (hl : l.Nodup)
    (s : Signature n) :
    s ∈ table l ↔ ∃ f : Word n → Level n, hist l f = s := by
  classical
  induction l generalizing s with
  | nil =>
      simp only [table, Finset.mem_singleton, hist, List.map_nil, List.sum_nil]
      exact ⟨fun h => ⟨fun _ => 0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | cons w l ih =>
      obtain ⟨hw, hl⟩ := List.nodup_cons.mp hl
      simp only [table, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨e, t, ht, rfl⟩
        obtain ⟨f, rfl⟩ := (ih hl t).mp ht
        refine ⟨Function.update f w e, ?_⟩
        rw [hist_cons, Function.update_self]
        congr 1
        unfold hist
        rw [List.map_congr_left (fun v hv => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hw)])]
      · rintro ⟨f, rfl⟩
        exact ⟨f w, hist l f, (ih hl _).mpr ⟨f, rfl⟩, (hist_cons w l f).symm⟩

private lemma hist_words_apply {n : ℕ} (f : Word n → Level n) (i : Option (Fin n))
    (e : Level n) :
    hist (words n) f i e = ∑ w : Word n, bump w (f w) i e := by
  rw [hist, words, Finset.sum_map_toList]
  simp only [Finset.sum_apply]

private lemma hist_none_card {n : ℕ} (f : Word n → Level n) (e : Level n) :
    hist (words n) f none e = Fintype.card {w // f w = e} := by
  classical
  rw [hist_words_apply, Fintype.card_subtype]
  simp [bump, flag, eq_comm]

/-- Equal level counts identify the fibers and hence determine a matching permutation. -/
private lemma candidate_iff {n : ℕ} (s : Signature n) :
    s ∈ candidates n ↔ ∃ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d) = s := by
  classical
  have hw : (words n).Nodup := Finset.nodup_toList _
  rw [candidates, Finset.mem_filter, mem_table_iff _ hw]
  constructor
  · rintro ⟨⟨f, rfl⟩, hf⟩
    have hcard (e : Level n) :
        Fintype.card {w // f w = e} = Fintype.card {w // edgeCount w = e} := by
      simpa only [hist_none_card] using congrFun hf e
    let matchFiber (e : Level n) := Fintype.equivOfCardEq (hcard e)
    refine ⟨Equiv.ofFiberEquiv matchFiber, ?_⟩
    have he : edgeCount ∘ Equiv.ofFiberEquiv matchFiber = f :=
      funext (Equiv.ofFiberEquiv_map matchFiber)
    rw [he]
  · rintro ⟨d, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    funext e
    rw [hist_none_card, hist_none_card]
    exact Fintype.card_congr (d.subtypeEquivOfSubtype (p := fun w => edgeCount w = e))

private lemma levelsum_hist {n : ℕ} (T : ℝ) (f : Word n → Level n) (i : Option (Fin n)) :
    levelsum T (hist (words n) f) i =
      ∑ w : Word n, if flag w i then mass T (f w) else 0 := by
  classical
  simp only [levelsum, hist_words_apply, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : flag w i = true <;>
    simp [bump, h, ite_mul]

private lemma cost_decode {n : ℕ} (T : ℝ) (d : Equiv.Perm (Word n)) :
    cost T (hist (words n) (edgeCount ∘ d)) = gibbsEntropy T d := by
  unfold cost gibbsEntropy
  apply Finset.sum_congr rfl
  intro i _
  rw [levelsum_hist, levelsum_hist]
  rfl

private lemma candidate_minimum (n : ℕ) (T : ℝ) :
    ∃ s ∈ candidates n, (∀ t ∈ candidates n, cost T s ≤ cost T t) ∧
      (∃ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d) = s) ∧
      ∀ d : Equiv.Perm (Word n), hist (words n) (edgeCount ∘ d) = s →
        ∀ c : Equiv.Perm (Word n), gibbsEntropy T d ≤ gibbsEntropy T c := by
  have hn : (candidates n).Nonempty :=
    ⟨_, (candidate_iff _).mpr ⟨Equiv.refl _, rfl⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (candidates n) (cost T) hn
  refine ⟨s, hs, hmin, (candidate_iff s).mp hs, ?_⟩
  intro d hd c
  rw [← cost_decode T d, ← cost_decode T c, hd]
  exact hmin _ ((candidate_iff _).mpr ⟨c, rfl⟩)

private lemma hist_apply_le {n : ℕ} (l : List (Word n)) (f : Word n → Level n)
    (i : Option (Fin n)) (e : Level n) :
    hist l f i e ≤ l.length := by
  induction l with
  | nil => simp [hist]
  | cons w l ih =>
      rw [hist_cons, Pi.add_apply, Pi.add_apply, List.length_cons]
      have hb : bump w (f w) i e ≤ 1 := by unfold bump; split <;> omega
      omega

private lemma table_card_le {n : ℕ} (l : List (Word n)) (hl : l.Nodup) :
    (table l).card ≤ (l.length + 1) ^ ((n + 1) ^ 2) := by
  classical
  let encode (s : (table l : Finset (Signature n))) :
      Option (Fin n) → Level n → Fin (l.length + 1) := fun i e =>
    ⟨s.val i e, Nat.lt_succ_of_le (by
      obtain ⟨f, hf⟩ := (mem_table_iff l hl s.val).mp s.property
      rw [← hf]
      exact hist_apply_le l f i e)⟩
  have hinj : Function.Injective encode := by
    intro s t h
    apply Subtype.ext
    funext i e
    exact congrArg Fin.val (congrFun (congrFun h i) e)
  simpa [Fintype.card_pi, Finset.prod_const, ← pow_mul, pow_two] using
    Fintype.card_le_of_injective encode hinj

theorem OMA.solution : type_of% @OMA.S_mo_111568.main := by
  exact ⟨fun _ s => candidate_iff s, fun n T _ => candidate_minimum n T,
    fun _ l hl => table_card_le l hl⟩
