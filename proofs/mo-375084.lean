import OMAStatements.S_mo_375084

open OMA.S_mo_375084 Cardinal

namespace OMA.P375084

variable {P : Type} [Preorder P]

lemma exists_antichain (h : CCC P) (D : Set P) (hD : IsDense D) :
    ∃ A ⊆ D, A.Countable ∧ ∀ r, ∃ d ∈ A, Compat r d := by
  let S : Set (Set P) := {A | A ⊆ D ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q}
  obtain ⟨A, hA⟩ := zorn_subset S (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩ hpq
    rcases hchain.total hs ht with h | h
    · exact (hc ht).2 p (h hp) q hq hpq
    · exact (hc hs).2 p hp q (h hq) hpq)
  have hAS : A ∈ S := hA.prop
  refine ⟨A, hAS.1, h A hAS.2, fun r => ?_⟩
  obtain ⟨e, her, heD⟩ := hD r
  by_contra hcon
  have hno : ∀ d ∈ A, ¬ Compat e d := fun d hd ⟨x, hx1, hx2⟩ => hcon ⟨d, hd, x, hx1.trans her, hx2⟩
  have hins : insert e A ∈ S := by
    refine ⟨Set.insert_subset heD hAS.1, ?_⟩
    rintro p (rfl | hp) q (rfl | hq) hpq
    · exact absurd rfl hpq
    · exact hno q hq
    · exact fun ⟨x, h1, h2⟩ => hno p hp ⟨x, h2, h1⟩
    · exact hAS.2 p hp q hq hpq
  have heA : e ∈ A := hA.le_of_ge hins (Set.subset_insert e A) (Set.mem_insert e A)
  exact hno e heA ⟨e, le_rfl, le_rfl⟩

lemma proper_of_ccc (h : CCC P) : IsProper P := by
  choose A hAD hAc hA using exists_antichain h
  refine ⟨{N | N.Countable ∧ ∀ D (hD : IsDense D), Sum.inr D ∈ N → ∀ d ∈ A D hD, Sum.inl d ∈ N},
    ⟨fun N hN => hN.1, fun B hB => ?_, fun s _ hs => ⟨Set.countable_iUnion fun n => (hs n).1, ?_⟩⟩, ?_⟩
  · let E : Set {D : Set P // IsDense D} := {D | Sum.inr D.1 ∈ B}
    have hE : E.Countable := by
      refine Set.Countable.preimage_of_injOn (f := fun D : {D : Set P // IsDense D} =>
        (Sum.inr D.1 : P ⊕ Set P)) hB ?_
      intro x _ y _ hxy
      exact Subtype.ext (Sum.inr_injective hxy)
    refine ⟨B ∪ ⋃ D ∈ E, Sum.inl '' A D.1 D.2, ⟨hB.union (hE.biUnion fun D _ => (hAc D.1 D.2).image _), ?_⟩,
      Set.subset_union_left⟩
    rintro D hD (hDB | hDB) d hd
    · refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨⟨D, hD⟩, hDB, d, hd, rfl⟩
    · simp at hDB
  · intro D hD hDs d hd
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hDs
    exact Set.mem_iUnion.2 ⟨n, (hs n).2 D hD hn d hd⟩
  · rintro N ⟨-, hN⟩ p -
    refine ⟨p, le_rfl, fun D hD hDN r _ => ?_⟩
    obtain ⟨d, hd, hrd⟩ := hA D hD r
    exact ⟨d, hAD D hD hd, hN D hD hDN d hd, hrd⟩

lemma preserves_of_ccc (h : CCC P) : PreservesCardinals P := by
  rintro K L hK hKL ⟨p, R, h1, h2, h3, h4⟩
  have hV : ∀ a : K, {b : L | ∃ q ≤ p, R q a b}.Countable := by
    intro a
    have : Nonempty P := ⟨p⟩
    choose! f hf using fun (b : L) (hb : b ∈ {b : L | ∃ q ≤ p, R q a b}) => hb
    have hinj : ∀ b ∈ {b : L | ∃ q ≤ p, R q a b}, ∀ b' ∈ {b : L | ∃ q ≤ p, R q a b},
        Compat (f b) (f b') → b = b' := by
      rintro b hb b' hb' ⟨r, hr, hr'⟩
      exact h2 r (hr.trans (hf b hb).1) a b b' (h1 _ _ _ _ hr (hf b hb).2) (h1 _ _ _ _ hr' (hf b' hb').2)
    have hc : (f '' {b : L | ∃ q ≤ p, R q a b}).Countable := by
      refine h _ ?_
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ hne hcomp
      exact hne (by rw [hinj b hb b' hb' hcomp])
    refine Set.countable_of_injective_of_countable_image ?_ hc
    intro b hb b' hb' hbb
    refine hinj b hb b' hb' ⟨f b, le_rfl, ?_⟩
    rw [hbb]
  have hU : (⋃ a : K, {b : L | ∃ q ≤ p, R q a b}) = Set.univ := by
    refine Set.eq_univ_of_forall fun b => ?_
    obtain ⟨r, hr, a, hab⟩ := h4 b p le_rfl
    exact Set.mem_iUnion.2 ⟨a, r, hr, hab⟩
  have hle : #L ≤ #K := by
    rw [← Cardinal.mk_univ, ← hU]
    refine (Cardinal.mk_iUnion_le _).trans ?_
    refine (mul_le_mul_right (ciSup_le' fun a => (hV a).le_aleph0) _).trans ?_
    rw [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk K)]
  exact absurd hKL (not_lt.2 hle)

/-- Cohen forcing: finite binary sequences ordered by extension. -/
structure Cohen where
  l : List Bool

instance : Preorder Cohen where
  le p q := q.l <+: p.l
  le_refl p := List.prefix_refl _
  le_trans p q r h h' := List.IsPrefix.trans h' h

lemma cohen_ccc : CCC Cohen := by
  intro A _
  have : Function.Injective Cohen.l := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg _ h
  have : Countable Cohen := this.countable
  exact A.to_countable

lemma cohen_get {p r : Cohen} (h : r ≤ p) {n : ℕ} {b : Bool} (hb : p.l[n]? = some b) :
    r.l[n]? = some b := by
  obtain ⟨t, ht⟩ : p.l <+: r.l := h
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hb
  rw [← ht, List.getElem?_append_left hn, hb]

lemma not_ch (h : FAfor Cohen) : (ℵ₁ : Cardinal.{0}) < 2 ^ (ℵ₀ : Cardinal.{0}) := by
  classical
  by_contra hcon
  have hle : #(ℕ → Bool) ≤ #((ℵ₁ : Cardinal.{0}).ord.ToType) := by
    rw [Cardinal.mk_ord_toType]
    have : #(ℕ → Bool) = 2 ^ (ℵ₀ : Cardinal.{0}) := by simp
    rw [this]
    exact not_lt.1 hcon
  obtain ⟨e⟩ := hle
  let D : (ℵ₁ : Cardinal.{0}).ord.ToType → Set Cohen := fun x =>
    {p | ∃ n b, p.l[n]? = some b ∧ b ≠ Function.invFun e x n}
  obtain ⟨G, hG⟩ := h D (by
    rintro x ⟨l⟩
    refine ⟨⟨l ++ [!(Function.invFun e x l.length)]⟩, List.prefix_append _ _, l.length,
      !(Function.invFun e x l.length), ?_, ?_⟩
    · simp
    · simp)
  let y : ℕ → Bool := fun n => if ∃ p ∈ G, p.l[n]? = some true then true else false
  obtain ⟨p, hp, n, b, hb, hne⟩ := hG (e y)
  rw [Function.leftInverse_invFun e.injective y] at hne
  apply hne
  by_cases hy : ∃ q ∈ G, q.l[n]? = some true
  · obtain ⟨q, hq, hqn⟩ := hy
    obtain ⟨r, -, hrp, hrq⟩ := G.directed p hp q hq
    have h1 := cohen_get hrp hb
    have h2 := cohen_get hrq hqn
    have h3 : y n = true := if_pos ⟨q, hq, hqn⟩
    rw [h3]
    rw [h1] at h2
    exact Option.some_injective _ h2
  · have h3 : y n = false := if_neg hy
    rw [h3]
    cases b
    · rfl
    · exact absurd ⟨p, hp, hb⟩ hy

end OMA.P375084

theorem OMA.solution : type_of% @OMA.S_mo_375084.main := by
  have hMA : FA → ∀ (P : Type) [Preorder P] [Nonempty P], CCC P → FAfor P := fun h P _ _ hP =>
    h P (OMA.P375084.proper_of_ccc hP) (OMA.P375084.preserves_of_ccc hP)
  refine ⟨fun P _ hP => ⟨OMA.P375084.proper_of_ccc hP, OMA.P375084.preserves_of_ccc hP⟩, hMA, fun h => ?_⟩
  have : Nonempty OMA.P375084.Cohen := ⟨⟨[]⟩⟩
  exact OMA.P375084.not_ch (hMA h _ OMA.P375084.cohen_ccc)
