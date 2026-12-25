import OMAStatements.S_mo_76280

open OMA.S_mo_76280

namespace OMA.P_mo_76280

def tail (C : Set ℕ) (b : ℕ) : Set ℕ := {x ∈ C | b < x}

theorem tail_inf {C : Set ℕ} (hC : C.Infinite) (b : ℕ) : (tail C b).Infinite := by
  exact (hC.sdiff (Set.finite_le_nat b)).mono (fun _ hx => ⟨hx.1, lt_of_not_ge hx.2⟩)

def Accept (U : Set (Set ℕ)) (s : Finset ℕ) (C : Set ℕ) : Prop :=
  ∀ Y ∈ EllentuckSet s C, Y ∈ U

def Reject (U : Set (Set ℕ)) (s : Finset ℕ) (C : Set ℕ) : Prop :=
  ∀ D ⊆ C, D.Infinite → ¬ Accept U s D

def Settled (U : Set (Set ℕ)) (s : Finset ℕ) (C : Set ℕ) : Prop :=
  Accept U s C ∨ Reject U s C

theorem reject_mono {U s C D} (h : Reject U s C) (hDC : D ⊆ C) : Reject U s D :=
  fun E hED => h E (hED.trans hDC)

theorem settled_mono {U s C D} (h : Settled U s C) (hDC : D ⊆ C) : Settled U s D :=
  h.imp (fun ha Y hY => ha Y ⟨hY.1, hY.2.1, hY.2.2.trans (Set.union_subset_union_right _ hDC)⟩)
    (fun hr => reject_mono hr hDC)

theorem settle_many (U : Set (Set ℕ)) (s : Finset ℕ) (F : Finset (Finset ℕ))
    (C : Set ℕ) (hC : C.Infinite) :
    ∃ D ⊆ C, D.Infinite ∧ ∀ t ∈ F, Settled U (s ∪ t) D := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨C, Set.Subset.rfl, hC, by simp⟩
  | @insert t F ht ih =>
    obtain ⟨D, hDC, hD, hF⟩ := ih
    by_cases hr : Reject U (s ∪ t) D
    · exact ⟨D, hDC, hD, fun u hu => (Finset.mem_insert.mp hu).elim
        (fun e => e ▸ Or.inr hr) (hF u)⟩
    · simp only [Reject, not_forall, Classical.not_imp, not_not] at hr
      obtain ⟨E, hED, hE, ha⟩ := hr
      exact ⟨E, hED.trans hDC, hE, fun u hu => (Finset.mem_insert.mp hu).elim
        (fun e => e ▸ Or.inl ha) (fun huF => settled_mono (hF u huF) hED)⟩

theorem fusion (A : Set ℕ) (P : Finset ℕ → Set ℕ → Prop)
    (hA : A.Infinite) (h0 : P ∅ A)
    (step : ∀ (p : Finset ℕ) (C : Set ℕ), (p : Set ℕ) ⊆ A → C ⊆ A → C.Infinite → P p C →
      ∃ b ∈ C, ∃ D ⊆ tail C b, D.Infinite ∧ P (insert b p) D) :
    ∃ B ⊆ A, B.Infinite ∧ ∀ b ∈ B, ∃ (p : Finset ℕ) (C : Set ℕ), tail B b ⊆ C ∧
      (∀ x ∈ B, x ≤ b → x ∈ p) ∧ P p C := by
  classical
  let S := {q : Finset ℕ × Set ℕ // (q.1 : Set ℕ) ⊆ A ∧ q.2 ⊆ A ∧ q.2.Infinite ∧ P q.1 q.2}
  let next (q : S) := step q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  let pick (q : S) := (next q).choose
  let rest (q : S) := (next q).choose_spec.2.choose
  have hmem (q : S) : pick q ∈ q.1.2 := (next q).choose_spec.1
  have hrest (q : S) : rest q ⊆ tail q.1.2 (pick q) := (next q).choose_spec.2.choose_spec.1
  let advance (q : S) : S := ⟨(insert (pick q) q.1.1, rest q),
    by simpa only [Finset.coe_insert] using Set.insert_subset (q.2.2.1 (hmem q)) q.2.1,
    fun _ hx => q.2.2.1 (hrest q hx).1, (next q).choose_spec.2.choose_spec.2⟩
  let seq : ℕ → S := fun n => Nat.rec ⟨(∅, A), by simp, Set.Subset.rfl, hA, h0⟩
    (fun _ q => advance q) n
  let a (n : ℕ) := pick (seq n)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n =>
    (hrest (seq n) (hmem (seq (n + 1)))).2
  have hanti : Antitone (fun n => (seq n).1.2) :=
    antitone_nat_of_succ_le fun n _ hx => (hrest (seq n) hx).1
  have hp : ∀ n i : ℕ, i < n → a i ∈ (seq n).1.1 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro i hi
      change a i ∈ insert (a n) (seq n).1.1
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih i h)
  refine ⟨Set.range a, ?_, Set.infinite_range_of_injective ha.injective, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (seq n).2.2.1 (hmem (seq n))
  · rintro _ ⟨n, rfl⟩
    refine ⟨(seq (n + 1)).1.1, (seq (n + 1)).1.2, ?_, ?_, (seq (n + 1)).2.2.2.2⟩
    · rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact hanti (ha.lt_iff_lt.mp hi) (hmem (seq i))
    · rintro _ ⟨i, rfl⟩ hi
      exact hp _ _ (Nat.lt_succ_of_le (ha.le_iff_le.mp hi))

theorem finite_accepts {U : Set (Set ℕ)} {s : Finset ℕ} {B C : Set ℕ}
    (hCB : C ⊆ B) (hr : Reject U s C) :
    {b ∈ C | Accept U (insert b s) (tail B b)}.Finite := by
  classical
  let D := {b ∈ C | Accept U (insert b s) (tail B b)}
  by_contra hd
  apply hr D (fun _ hb => hb.1) hd
  intro Y hY
  have hex : ∃ b, b ∈ Y \ (s : Set ℕ) := (hY.1.sdiff s.finite_toSet).nonempty
  let b := Nat.find hex
  have hb : b ∈ Y \ (s : Set ℕ) := Nat.find_spec hex
  have hbD : b ∈ D := (hY.2.2 hb.1).resolve_left hb.2
  apply hbD.2 Y
  refine ⟨hY.1, ?_, ?_⟩
  · simpa only [Finset.coe_insert] using Set.insert_subset hb.1 hY.2.1
  · intro x hx
    by_cases hxs : x ∈ insert b s
    · exact Or.inl hxs
    · right
      have hxn : x ∉ s := fun h => hxs (Finset.mem_insert_of_mem h)
      refine ⟨hCB ((hY.2.2 hx).resolve_left hxn).1, ?_⟩
      have hle := Nat.find_min' hex (show x ∈ Y \ (s : Set ℕ) from ⟨hx, hxn⟩)
      exact lt_of_le_of_ne hle (fun e => hxs (e ▸ Finset.mem_insert_self b s))

end OMA.P_mo_76280

open OMA.P_mo_76280

theorem OMA.solution : type_of% @OMA.S_mo_76280.main := by
  classical
  intro U hU s A hA _
  obtain ⟨A₀, hA₀A, hA₀, h⟩ := settle_many U s {∅} A hA
  have hs : Settled U s A₀ := by simpa using h ∅ (Finset.mem_singleton_self ∅)
  rcases hs with ha | hr
  · exact ⟨A₀, hA₀, hA₀A, Or.inl ha⟩
  let P (p : Finset ℕ) (C : Set ℕ) := ∀ t ⊆ p, Settled U (s ∪ t) C
  have hP : P ∅ A₀ := by
    intro t ht
    have : t = ∅ := Finset.subset_empty.mp ht
    rw [this, Finset.union_empty]
    exact Or.inr hr
  obtain ⟨B, hBA₀, hB, hdec⟩ := fusion A₀ P hA₀ hP (by
    intro p C _ _ hC _
    obtain ⟨b, hb⟩ := hC.nonempty
    obtain ⟨D, hD, hi, hd⟩ := settle_many U s (insert b p).powerset (tail C b) (tail_inf hC b)
    exact ⟨b, hb, D, hD, hi, fun t ht => hd t (Finset.mem_powerset.mpr ht)⟩)
  let Q (p : Finset ℕ) (C : Set ℕ) := ∀ t ⊆ p, Reject U (s ∪ t) C
  have hQ : Q ∅ B := by
    intro t ht
    have : t = ∅ := Finset.subset_empty.mp ht
    simpa [this] using reject_mono hr hBA₀
  obtain ⟨E, hEB, hE, hre⟩ := fusion B Q hB hQ (by
    intro p C hp hCB hC hq
    let bad (t : Finset ℕ) := {b ∈ C | Accept U (insert b (s ∪ t)) (tail B b)}
    let badAll := ⋃ t ∈ (p.powerset : Set (Finset ℕ)), bad t
    have hfin : badAll.Finite := p.powerset.finite_toSet.biUnion fun t ht =>
      finite_accepts hCB (hq t (Finset.mem_powerset.mp ht))
    obtain ⟨b, hb, hbig⟩ := ((hC.sdiff hfin).not_bddAbove |> not_bddAbove_iff.mp) (p.sup id)
    obtain ⟨p', D, htail, hpre, hdp⟩ := hdec b (hCB hb.1)
    refine ⟨b, hb.1, tail C b, Set.Subset.rfl, tail_inf hC b, ?_⟩
    intro t ht
    by_cases hbt : b ∈ t
    · have hte : t.erase b ⊆ p := Finset.subset_insert_iff.mp ht
      have ht' : t ⊆ p' := by
        intro x hx
        rcases Finset.mem_insert.mp (ht hx) with heq | hxp
        · rw [heq]
          exact hpre b (hCB hb.1) le_rfl
        · exact hpre x (hp hxp) (le_trans (Finset.le_sup (f := id) hxp) hbig.le)
      have hd := settled_mono (hdp t ht') htail
      rcases hd with ha | hr'
      · exfalso
        apply hb.2
        refine Set.mem_iUnion₂.mpr ⟨t.erase b, Finset.mem_powerset.mpr hte, hb.1, ?_⟩
        simpa only [← Finset.union_insert, Finset.insert_erase hbt] using ha
      · exact reject_mono hr' (fun _ hx => ⟨hCB hx.1, hx.2⟩)
    · exact reject_mono (hq t (by
        intro x hx
        exact (Finset.mem_insert.mp (ht hx)).resolve_left (fun e => hbt (e ▸ hx)))) (fun _ hx => hx.1))
  refine ⟨E, hE, hEB.trans (hBA₀.trans hA₀A), Or.inr ?_⟩
  intro Y hY hyU
  obtain ⟨N, hN⟩ := hU Y hY.1 hyU
  obtain ⟨b, hb, hNb⟩ := (not_bddAbove_iff.mp hE.not_bddAbove) N
  obtain ⟨p, C, htail, hpre, hq⟩ := hre b hb
  let t := (Finset.range N).filter (fun x => x ∈ Y ∧ x ∈ E)
  have htp : t ⊆ p := by
    intro x hx
    obtain ⟨hxN, _, hxE⟩ := Finset.mem_filter.mp hx
    exact hpre x hxE (le_trans (Finset.mem_range.mp hxN).le hNb.le)
  apply hq t htp (tail E b) htail (tail_inf hE b)
  intro Z hZ
  apply hN Z hZ.1
  intro x hxN
  have heq : x ∈ s ∪ t ↔ x ∈ Y := by
    rw [Finset.mem_union]
    refine ⟨fun h => h.elim (fun hs' => hY.2.1 hs') (fun ht' => (Finset.mem_filter.mp ht').2.1),
      fun hy => (hY.2.2 hy).imp_right (fun he => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxN, hy, he⟩)⟩
  exact ⟨fun hz => heq.mp ((hZ.2.2 hz).resolve_right (fun ht' => (not_lt_of_ge (hxN.le.trans hNb.le)) ht'.2)),
    fun hy => hZ.2.1 (heq.mpr hy)⟩
