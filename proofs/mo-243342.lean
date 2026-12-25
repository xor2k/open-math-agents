import OMAStatements.S_mo_243342
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_243342

lemma mem_lim (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ) (A : Set (ℕ × ℕ)) :
    A ∈ OMA.S_mo_243342.lim U V ↔ {i | {n | (i, n) ∈ A} ∈ V i} ∈ U := Iff.rfl

lemma pres_map (P : Type) [PartialOrder P] (X Y : Type) (f : X → Y) (U : Ultrafilter X)
    (h : Preserves P U) : Preserves P (U.map f) := by
  intro y p
  obtain ⟨q, hq, A, hA, h1 | h1⟩ := h (fun n => y (f n)) p
  · refine ⟨q, hq, {m | Forces q (y m)}, ?_, Or.inl fun n hn => hn⟩
    exact Ultrafilter.mem_map.2 (Filter.mem_of_superset hA h1)
  · refine ⟨q, hq, {m | ForcesNot q (y m)}, ?_, Or.inr fun n hn => hn⟩
    exact Ultrafilter.mem_map.2 (Filter.mem_of_superset hA h1)

lemma exists_antichain {P : Type} [PartialOrder P] (D : Set P) (hD : ∀ p, ∃ q ≤ p, q ∈ D) :
    ∃ W ⊆ D, (∀ a ∈ W, ∀ b ∈ W, ∀ r, r ≤ a → r ≤ b → a = b) ∧
      ∀ p, ∃ q ≤ p, ∃ w ∈ W, q ≤ w := by
  obtain ⟨W, hW⟩ := zorn_subset
    {W : Set P | W ⊆ D ∧ ∀ a ∈ W, ∀ b ∈ W, ∀ r, r ≤ a → r ≤ b → a = b} (by
      intro c hc hch
      refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩,
        fun s hs => Set.subset_sUnion_of_mem hs⟩
      rintro a ⟨s, hs, has⟩ b ⟨t, ht, hbt⟩ r hra hrb
      rcases hch.total hs ht with h | h
      · exact (hc ht).2 a (h has) b hbt r hra hrb
      · exact (hc hs).2 a has b (h hbt) r hra hrb)
  refine ⟨W, hW.prop.1, hW.prop.2, fun p => ?_⟩
  obtain ⟨q, hqp, hqD⟩ := hD p
  by_contra hcon
  push Not at hcon
  have key : ∀ w ∈ W, ∀ r, r ≤ q → ¬ r ≤ w := fun w hw r hr hrw =>
    hcon r (hr.trans hqp) w hw hrw
  have hins : insert q W ⊆ W := by
    refine hW.le_of_ge ⟨Set.insert_subset hqD hW.prop.1, ?_⟩ (Set.subset_insert _ _)
    rintro a (rfl | ha) b (rfl | hb) r hra hrb
    · rfl
    · exact (key b hb r hra hrb).elim
    · exact (key a ha r hrb hra).elim
    · exact hW.prop.2 a ha b hb r hra hrb
  exact key q (hins (Set.mem_insert _ _)) q le_rfl le_rfl

lemma pres_lim (P : Type) [PartialOrder P] (hF : FiniteCovering P)
    (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ) (hU : Preserves P U)
    (hV : ∀ i, Preserves P (V i)) : Preserves P (OMA.S_mo_243342.lim U V) := by
  classical
  intro x p
  have h0 : ∀ i, ∃ W : Set P, (∀ w ∈ W, ∃ A ∈ V i,
      (∀ n ∈ A, Forces w (x (i, n))) ∨ (∀ n ∈ A, ForcesNot w (x (i, n)))) ∧
      (∀ a ∈ W, ∀ b ∈ W, ∀ r, r ≤ a → r ≤ b → a = b) ∧
      ∀ p, ∃ q ≤ p, ∃ w ∈ W, q ≤ w := by
    intro i
    obtain ⟨W, h1, h2, h3⟩ := exists_antichain {w : P | ∃ A ∈ V i,
      (∀ n ∈ A, Forces w (x (i, n))) ∨ (∀ n ∈ A, ForcesNot w (x (i, n)))}
      (fun p => hV i (fun n => x (i, n)) p)
    exact ⟨W, fun w hw => h1 hw, h2, h3⟩
  choose W hW1 hW2 hW3 using h0
  choose! A hA hA2 using hW1
  let g : ℕ → P → LowerSet P := fun i y =>
    ⟨{r | y ∈ W i ∧ r ≤ y}, fun a b hba ha => ⟨ha.1, hba.trans ha.2⟩⟩
  obtain ⟨q, hqp, F, hFq⟩ := hF P g
    (fun i y y' r h h' => hW2 i y h.1 y' h'.1 r h.2 h'.2)
    (fun i p => by
      obtain ⟨q, hq, w, hw, hqw⟩ := hW3 i p
      exact ⟨q, hq, w, hw, hqw⟩) p
  let z : ℕ → LowerSet P := fun i =>
    ⟨{r | ∃ w ∈ W i, r ≤ w ∧ ∀ n ∈ A i w, Forces w (x (i, n))},
      fun a b hba ⟨w, hw, h1, h2⟩ => ⟨w, hw, hba.trans h1, h2⟩⟩
  obtain ⟨q', hq', B, hB, hz⟩ := hU z q
  let C : ℕ → Set ℕ := fun i => {n | ∀ w ∈ F i, w ∈ W i → n ∈ A i w}
  have hC : ∀ i, C i ∈ V i := by
    intro i
    have : C i = ⋂ w ∈ F i, {n | w ∈ W i → n ∈ A i w} := by
      ext n; simp [C]
    rw [this]
    refine (Filter.biInter_finset_mem (F i)).2 fun w _ => ?_
    by_cases hw : w ∈ W i
    · exact Filter.mem_of_superset (hA i w hw) fun n hn _ => hn
    · exact Filter.mem_of_superset Filter.univ_mem fun n _ h => (hw h).elim
  refine ⟨q', hq'.trans hqp, {a | a.1 ∈ B ∧ a.2 ∈ C a.1}, ?_, ?_⟩
  · rw [mem_lim]
    refine Filter.mem_of_superset hB fun i hi => ?_
    exact Filter.mem_of_superset (hC i) fun n hn => ⟨hi, hn⟩
  · rcases hz with hz | hz
    · left
      rintro ⟨i, n⟩ ⟨hi, hn⟩ r hr
      obtain ⟨s, hsr, w, hw, hsw, hwf⟩ := hz i hi r hr
      obtain ⟨t, hts, y, hy, hyW, hty⟩ := hFq i s (hsr.trans (hr.trans hq'))
      have hyw : y = w := hW2 i y hyW w hw t hty (hts.trans hsw)
      subst hyw
      obtain ⟨u, hu, hux⟩ := hwf n (hn y hy hyW) t hty
      exact ⟨u, hu.trans (hts.trans hsr), hux⟩
    · right
      rintro ⟨i, n⟩ ⟨hi, hn⟩ r hr hrx
      obtain ⟨t, htr, y, hy, hyW, hty⟩ := hFq i r (hr.trans hq')
      rcases hA2 i y hyW with h | h
      · exact hz i hi t (htr.trans hr) ⟨y, hyW, hty, h⟩
      · exact h n (hn y hy hyW) t hty ((x (i, n)).lower htr hrx)

lemma map_fst (U V : Ultrafilter ℕ) :
    (OMA.S_mo_243342.lim U fun _ => V).map Prod.fst = U := by
  ext s
  rw [Ultrafilter.mem_map, mem_lim]
  have : {i | {n | (i, n) ∈ (Prod.fst ⁻¹' s : Set (ℕ × ℕ))} ∈ V} = s := by
    ext i
    by_cases h : i ∈ s
    · simp only [Set.mem_preimage, Set.mem_setOf_eq, h, iff_true, Set.setOf_true]
      exact Filter.univ_mem (f := (V : Filter ℕ))
    · simp [h]
  rw [this]

lemma map_snd (U V : Ultrafilter ℕ) :
    (OMA.S_mo_243342.lim U fun _ => V).map Prod.snd = V := by
  ext s
  rw [Ultrafilter.mem_map, mem_lim]
  by_cases h : s ∈ V
  · refine iff_of_true ?_ h
    exact Filter.mem_of_superset (Filter.univ_mem (f := (U : Filter ℕ))) fun i _ => h
  · simp [h]

lemma np_inf {U : Ultrafilter ℕ} (hU : Nonprincipal U) {A : Set ℕ} (hA : A ∈ U) :
    A.Infinite := by
  intro hf
  obtain ⟨a, _, ha⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := U) (s := fun a => {a}) hf).1
    (by simpa using hA)
  exact hU a ha

lemma lim_np (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ) (hU : Nonprincipal U)
    (hV : ∀ i, Nonprincipal (V i)) :
    Nonprincipal (OMA.S_mo_243342.lim U V) ∧ ¬ IsPPoint (OMA.S_mo_243342.lim U V) := by
  constructor
  · rintro ⟨a, b⟩ h
    rw [mem_lim] at h
    obtain ⟨i, hi⟩ := (np_inf hU h).nonempty
    exact np_inf (hV i) hi ((Set.finite_singleton b).subset fun n hn => (Prod.mk.inj hn).2)
  · intro h
    obtain ⟨A, hA, ⟨c, hc⟩ | hc⟩ := h Prod.fst
    · rw [mem_lim] at hA
      refine np_inf hU hA ((Set.finite_singleton c).subset fun i hi => ?_)
      obtain ⟨n, hn⟩ := (np_inf (hV i) hi).nonempty
      exact hc _ hn
    · rw [mem_lim] at hA
      obtain ⟨i, hi⟩ := (np_inf hU hA).nonempty
      refine np_inf (hV i) hi (((hc i).image Prod.snd).subset fun n hn => ?_)
      exact ⟨(i, n), ⟨hn, rfl⟩, rfl⟩

lemma cohen_ext (q : Cohen) (n : ℕ) (hn : n ∉ (OrderDual.ofDual q.1).image Prod.fst) (b : Bool) :
    ∃ r : Cohen, r ≤ q ∧ (n, b) ∈ OrderDual.ofDual r.1 := by
  have hn' : ∀ c, (n, c) ∉ OrderDual.ofDual q.1 := fun c hc =>
    hn (Finset.mem_image.2 ⟨_, hc, rfl⟩)
  refine ⟨⟨OrderDual.toDual (insert (n, b) (OrderDual.ofDual q.1)), ?_⟩, ?_, ?_⟩
  · rintro m ⟨h1, h2⟩
    simp only [OrderDual.ofDual_toDual, Finset.mem_insert, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, h1⟩ | h1
    · rcases h2 with ⟨_, h2⟩ | h2
      · rw [← h1] at h2; cases h2
      · exact hn' _ h2
    · rcases h2 with ⟨rfl, h2⟩ | h2
      · exact hn' _ h1
      · exact q.2 m ⟨h1, h2⟩
  · exact Finset.subset_insert (n, b) (OrderDual.ofDual q.1)
  · exact Finset.mem_insert_self _ _

lemma cohen_not (U : Ultrafilter ℕ) (hU : Nonprincipal U) : ¬ Preserves Cohen U := by
  intro h
  obtain ⟨q, -, A, hA, h⟩ := h
    (fun n => ⟨{r | (n, true) ∈ OrderDual.ofDual r.1}, fun a b hba ha => hba ha⟩)
    ⟨OrderDual.toDual ∅, by simp⟩
  obtain ⟨n, hnA, hn⟩ := (np_inf hU hA).exists_notMem_finset
    ((OrderDual.ofDual q.1).image Prod.fst)
  rcases h with h | h
  · obtain ⟨r, hr, hb⟩ := cohen_ext q n hn false
    obtain ⟨s, hs, hs'⟩ := h n hnA r hr
    exact s.2 n ⟨hs', hs hb⟩
  · obtain ⟨r, hr, hb⟩ := cohen_ext q n hn true
    exact h n hnA r hr hb

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_243342.main := by
  refine ⟨OMA_Helpers.pres_map, OMA_Helpers.pres_lim,
    fun P _ hF U V => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩,
    OMA_Helpers.lim_np, OMA_Helpers.cohen_not⟩
  · have := OMA_Helpers.pres_map P _ _ Prod.fst _ h
    rwa [OMA_Helpers.map_fst] at this
  · have := OMA_Helpers.pres_map P _ _ Prod.snd _ h
    rwa [OMA_Helpers.map_snd] at this
  · exact OMA_Helpers.pres_lim P hF U _ h.1 fun _ => h.2
