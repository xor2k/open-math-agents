import OMAStatements.S_arxiv_2301_08858

namespace OMA.P_arxiv_2301_08858

open OMA.S_arxiv_2301_08858

variable {n : ℕ}

lemma shrink_fst (L : Interval) (f : Map n) (p : ℝ × Disc n) :
    (shrink L f p).1 = L.r * (f ((p.1 - L.c) / L.r, p.2)).1 + L.c := rfl

lemma out_iff (L : Interval) (t : ℝ) : 1 ≤ |(t - L.c) / L.r| ↔ L.r ≤ |t - L.c| := by
  rw [abs_div, abs_of_pos L.pos, le_div_iff₀ L.pos, one_mul]

lemma back (L : Interval) (t : ℝ) : L.r * ((t - L.c) / L.r) + L.c = t := by
  have h := L.pos.ne'
  field_simp
  ring

lemma forth (L : Interval) (t : ℝ) : (L.r * t + L.c - L.c) / L.r = t := by
  have h := L.pos.ne'
  field_simp
  ring

/-- Outside the interval the conjugated knot is the identity. -/
lemma fix (L : Interval) {f : Map n} (hf : IsFramedLongKnot f) (p : ℝ × Disc n) (hp : L.r ≤ |p.1 - L.c|) : shrink L f p = p := by
  have h := hf.2.2 ((p.1 - L.c) / L.r) p.2 ((out_iff L p.1).2 hp)
  unfold shrink
  rw [h]
  apply Prod.ext
  · exact back L p.1
  · rfl

lemma stay0 {f : Map n} (hf : IsFramedLongKnot f) (p : ℝ × Disc n) (hp : |p.1| < 1) : |(f p).1| < 1 := by
  by_contra h
  have h1 : f (f p) = f p := hf.2.2 (f p).1 (f p).2 (not_lt.1 h)
  have h2 := hf.2.1 h1
  rw [h2] at h
  exact h hp

/-- The interval is mapped to itself. -/
lemma stay (L : Interval) {f : Map n} (hf : IsFramedLongKnot f) (p : ℝ × Disc n) (hp : |p.1 - L.c| < L.r) :
    |(shrink L f p).1 - L.c| < L.r := by
  have h1 : |(p.1 - L.c) / L.r| < 1 := by
    by_contra h
    exact absurd ((out_iff L p.1).1 (not_lt.1 h)) (not_le.2 hp)
  have h2 := stay0 hf ((p.1 - L.c) / L.r, p.2) h1
  rw [shrink_fst, add_sub_cancel_right, abs_mul, abs_of_pos L.pos]
  calc L.r * |(f ((p.1 - L.c) / L.r, p.2)).1| < L.r * 1 := mul_lt_mul_of_pos_left h2 L.pos
    _ = L.r := mul_one _

lemma disj_out {L M : Interval} (h : L.Disj M) (t : ℝ) (ht : |t - L.c| < L.r) : M.r ≤ |t - M.c| := by
  rw [abs_lt] at ht
  rcases h with h | h
  · rw [le_abs]
    right
    linarith [ht.2]
  · rw [le_abs]
    left
    linarith [ht.1]

lemma disj_symm {L M : Interval} (h : L.Disj M) : M.Disj L := h.symm

lemma commute {L M : Interval} (h : L.Disj M) {f g : Map n} (hf : IsFramedLongKnot f) (hg : IsFramedLongKnot g) :
    shrink L f ∘ shrink M g = shrink M g ∘ shrink L f := by
  funext p
  change shrink L f (shrink M g p) = shrink M g (shrink L f p)
  by_cases h1 : |p.1 - L.c| < L.r
  · rw [fix M hg p (disj_out h _ h1), fix M hg _ (disj_out h _ (stay L hf p h1))]
  · by_cases h2 : |p.1 - M.c| < M.r
    · rw [fix L hf p (not_lt.1 h1), fix L hf _ (disj_out (disj_symm h) _ (stay M hg p h2))]
    · rw [fix L hf p (not_lt.1 h1), fix M hg p (not_lt.1 h2), fix L hf p (not_lt.1 h1)]

lemma cont_family {Z : Type} [TopologicalSpace Z] (L : Z → Interval) (f : Z → Map n) (hr : Continuous fun z => (L z).r)
    (hc : Continuous fun z => (L z).c) (hf : Continuous fun q : Z × (ℝ × Disc n) => f q.1 q.2) :
    Continuous fun q : Z × (ℝ × Disc n) => shrink (L q.1) (f q.1) q.2 := by
  have hr' : Continuous fun q : Z × (ℝ × Disc n) => (L q.1).r := hr.comp continuous_fst
  have hc' : Continuous fun q : Z × (ℝ × Disc n) => (L q.1).c := hc.comp continuous_fst
  have h1 : Continuous fun q : Z × (ℝ × Disc n) => ((q.2.1 - (L q.1).c) / (L q.1).r, q.2.2) := by
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
    exact ((continuous_fst.comp continuous_snd).sub hc').div hr' fun q => (L q.1).pos.ne'
  have h2 : Continuous fun q : Z × (ℝ × Disc n) => f q.1 ((q.2.1 - (L q.1).c) / (L q.1).r, q.2.2) :=
    hf.comp (continuous_fst.prodMk h1)
  exact ((hr'.mul (continuous_fst.comp h2)).add hc').prodMk (continuous_snd.comp h2)

lemma framed_shrink (L : Interval) {f : Map n} (hf : IsFramedLongKnot f) : IsFramedLongKnot (shrink L f) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := cont_family (Z := Unit) (fun _ => L) (fun _ => f) continuous_const continuous_const (hf.1.comp continuous_snd)
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun p : ℝ × Disc n => ((), p))
  · intro p q h
    have h1 : L.r * (f ((p.1 - L.c) / L.r, p.2)).1 + L.c = L.r * (f ((q.1 - L.c) / L.r, q.2)).1 + L.c :=
      congrArg (fun z : ℝ × Disc n => z.1) h
    have h2 : (f ((p.1 - L.c) / L.r, p.2)).2 = (f ((q.1 - L.c) / L.r, q.2)).2 :=
      (Prod.ext_iff.1 h).2
    have h3 : f ((p.1 - L.c) / L.r, p.2) = f ((q.1 - L.c) / L.r, q.2) :=
      Prod.ext (mul_left_cancel₀ L.pos.ne' (add_right_cancel h1)) h2
    have h4 := hf.2.1 h3
    apply Prod.ext
    · have h5 : (p.1 - L.c) / L.r = (q.1 - L.c) / L.r := congrArg Prod.fst h4
      rw [← back L p.1, ← back L q.1, h5]
    · exact (Prod.mk.inj h4).2
  · intro t x ht
    apply fix L hf
    change L.r ≤ |t - L.c|
    have h1 := L.lo
    have h2 := L.hi
    rw [le_abs] at ht ⊢
    rcases ht with ht | ht
    · left
      linarith
    · right
      linarith

lemma framed_id : IsFramedLongKnot (id : Map n) := ⟨continuous_id, Function.injective_id, fun _ _ _ => rfl⟩

lemma framed_comp {f g : Map n} (hf : IsFramedLongKnot f) (hg : IsFramedLongKnot g) : IsFramedLongKnot (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, ?_⟩
  intro t x ht
  change f (g (t, x)) = (t, x)
  rw [hg.2.2 t x ht, hf.2.2 t x ht]

lemma kappa_nil {I : Type} (L : I → Interval) (f : I → Map n) : kappa L [] f = id := rfl

lemma kappa_cons {I : Type} (L : I → Interval) (f : I → Map n) (a : I) (o : List I) :
    kappa L (a :: o) f = shrink (L a) (f a) ∘ kappa L o f := rfl

lemma kappa_append {I : Type} (L : I → Interval) (f : I → Map n) (o o' : List I) :
    kappa L (o ++ o') f = kappa L o f ∘ kappa L o' f := by
  induction o with
  | nil => rfl
  | cons a o ih => rw [List.cons_append, kappa_cons, kappa_cons, ih, Function.comp_assoc]

lemma framed_kappa {I : Type} (L : I → Interval) (o : List I) (f : I → Map n) (hf : ∀ i, IsFramedLongKnot (f i)) :
    IsFramedLongKnot (kappa L o f) := by
  induction o with
  | nil => exact framed_id
  | cons a o ih =>
    rw [kappa_cons]
    exact framed_comp (framed_shrink _ (hf a)) ih

lemma pull {I : Type} (L : I → Interval) (f : I → Map n) (a : I) (v : List I) : ∀ u : List I,
    (∀ b ∈ u, shrink (L b) (f b) ∘ shrink (L a) (f a) = shrink (L a) (f a) ∘ shrink (L b) (f b)) →
      kappa L (u ++ a :: v) f = shrink (L a) (f a) ∘ kappa L (u ++ v) f := by
  intro u
  induction u with
  | nil => intro _; rfl
  | cons b u ih =>
    intro h
    rw [List.cons_append, List.cons_append, kappa_cons, kappa_cons, ih fun c hc => h c (List.mem_cons_of_mem _ hc),
      ← Function.comp_assoc, h b List.mem_cons_self, Function.comp_assoc]

lemma well_defined {I : Type} (L : I → Interval) (f : I → Map n) (hf : ∀ i, IsFramedLongKnot (f i)) :
    ∀ o o' : List I, o.Nodup → o'.Nodup → (∀ i, i ∈ o ↔ i ∈ o') → SameClass L o o' → kappa L o f = kappa L o' f := by
  classical
  intro o
  induction o with
  | nil =>
    intro o' _ _ hm _
    have : o' = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => absurd ((hm i).2 hi) List.not_mem_nil
    rw [this]
  | cons a t ih =>
    intro o' hn hn' hm hs
    have hat : a ∉ t := (List.nodup_cons.1 hn).1
    obtain ⟨u, v, huv⟩ := List.append_of_mem ((hm a).1 List.mem_cons_self)
    subst huv
    have hau : a ∉ u := by
      intro h
      have := (List.nodup_append.1 hn').2.2 a h a List.mem_cons_self
      exact this rfl
    have he : (u ++ a :: v).erase a = u ++ v := by
      rw [List.erase_append_right _ hau, List.erase_cons_head]
    have hp := pull L f a v u (by
      intro b hb
      have hba : b ≠ a := by
        rintro rfl
        exact hau hb
      by_cases hd : (L b).Disj (L a)
      · exact commute hd (hf b) (hf a)
      · exfalso
        have h1 : List.Sublist [b, a] (u ++ a :: v) := by
          have h2 : List.Sublist [b] u := List.singleton_sublist.2 hb
          have h3 : List.Sublist [a] (a :: v) := List.singleton_sublist.2 List.mem_cons_self
          exact h2.append h3
        have h2 := (hs b a hba hd).2 h1
        cases h2 with
        | cons _ h3 => exact hat (h3.subset (by simp))
        | cons_cons _ h3 => exact hba rfl)
    rw [kappa_cons, hp]
    congr 1
    have hn2 : (u ++ v).Nodup := by
      rw [← he]
      exact hn'.erase a
    apply ih _ (List.nodup_cons.1 hn).2 hn2
    · intro i
      have h := hm i
      by_cases hi : i = a
      · subst hi
        constructor
        · intro h1
          exact absurd h1 hat
        · intro h1
          rw [← he] at h1
          exact absurd h1 hn'.not_mem_erase
      · simp only [List.mem_cons, List.mem_append, hi, false_or] at h ⊢
        exact h
    · intro i j hij hd
      have key : ∀ w : List I, i ≠ a → j ≠ a → (List.Sublist [i, j] w ↔ List.Sublist [i, j] (w.erase a)) := by
        intro w hi hj
        constructor
        · intro h
          have h1 := h.erase a
          rwa [List.erase_of_not_mem (by simp [hi.symm, hj.symm])] at h1
        · intro h
          exact h.trans List.erase_sublist
      by_cases hi : i = a
      · subst hi
        constructor
        · intro h
          exact absurd (h.subset (by simp)) hat
        · intro h
          rw [← he] at h
          exact absurd (h.subset (by simp)) hn'.not_mem_erase
      · by_cases hj : j = a
        · subst hj
          constructor
          · intro h
            exact absurd (h.subset (by simp)) hat
          · intro h
            rw [← he] at h
            exact absurd (h.subset (by simp)) hn'.not_mem_erase
        · have h1 := key (a :: t) hi hj
          have h2 := key (u ++ a :: v) hi hj
          rw [List.erase_cons_head] at h1
          rw [he] at h2
          rw [← h1, ← h2]
          exact hs i j hij hd

lemma shrink_one (f : Map n) : shrink Interval.one f = f := by
  funext p
  have h : ((p.1 - Interval.one.c) / Interval.one.r, p.2) = p := by
    apply Prod.ext
    · change (p.1 - 0) / 1 = p.1
      ring
    · rfl
  unfold shrink
  rw [h]
  apply Prod.ext
  · change 1 * (f p).1 + 0 = (f p).1
    ring
  · rfl

lemma shrink_id (L : Interval) : shrink L (id : Map n) = id := by
  funext p
  apply Prod.ext
  · exact back L p.1
  · rfl

lemma shrink_comp (L : Interval) (f g : Map n) : shrink L (f ∘ g) = shrink L f ∘ shrink L g := by
  funext p
  have h : (((shrink L g p).1 - L.c) / L.r, (shrink L g p).2) = g ((p.1 - L.c) / L.r, p.2) := by
    apply Prod.ext
    · exact forth L _
    · rfl
  change shrink L (f ∘ g) p = (L.r * (f (((shrink L g p).1 - L.c) / L.r, (shrink L g p).2)).1 + L.c,
    (f (((shrink L g p).1 - L.c) / L.r, (shrink L g p).2)).2)
  rw [h]
  rfl

lemma shrink_shrink (L M : Interval) (f : Map n) : shrink (L.comp M) f = shrink L (shrink M f) := by
  funext p
  have h : (p.1 - (L.comp M).c) / (L.comp M).r = ((p.1 - L.c) / L.r - M.c) / M.r := by
    change (p.1 - (L.r * M.c + L.c)) / (L.r * M.r) = _
    have h1 := L.pos.ne'
    have h2 := M.pos.ne'
    field_simp
    ring
  unfold shrink
  rw [h]
  apply Prod.ext
  · change L.r * M.r * _ + (L.r * M.c + L.c) = L.r * (M.r * _ + M.c) + L.c
    ring
  · rfl

lemma shrink_kappa {J : Type} (L : Interval) (M : J → Interval) (u : List J) (f : J → Map n) :
    shrink L (kappa M u f) = kappa (fun j => L.comp (M j)) u f := by
  induction u with
  | nil => exact shrink_id L
  | cons a u ih => rw [kappa_cons, kappa_cons, shrink_comp, ih, shrink_shrink]

lemma kappa_map {I J : Type} (e : J → I) (L : I → Interval) (u : List J) (f : I → Map n) :
    kappa L (u.map e) f = kappa (fun j => L (e j)) u (fun j => f (e j)) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons, kappa_cons, kappa_cons, ih]

lemma operad {I : Type} {J : I → Type} (L : I → Interval) (M : ∀ i, J i → Interval) (o : List I) (u : ∀ i, List (J i))
    (f : ∀ i, J i → Map n) :
    kappa (fun p : Sigma J => (L p.1).comp (M p.1 p.2)) (o.flatMap fun i => (u i).map (Sigma.mk i)) (fun p => f p.1 p.2) =
      kappa L o (fun i => kappa (M i) (u i) (f i)) := by
  induction o with
  | nil => rfl
  | cons a o ih => rw [List.flatMap_cons, kappa_append, kappa_cons, ih, kappa_map, shrink_kappa]

lemma cont_kappa {Z : Type} [TopologicalSpace Z] {I : Type} (L : Z → I → Interval) (o : List I) (f : Z → I → Map n)
    (hr : ∀ i, Continuous fun z => (L z i).r) (hc : ∀ i, Continuous fun z => (L z i).c)
    (hf : ∀ i, Continuous fun q : Z × (ℝ × Disc n) => f q.1 i q.2) :
    Continuous fun q : Z × (ℝ × Disc n) => kappa (L q.1) o (f q.1) q.2 := by
  induction o with
  | nil => exact continuous_snd
  | cons a o ih =>
    have h := cont_family (fun z => L z a) (fun z => f z a) (hr a) (hc a) (hf a)
    exact h.comp (continuous_fst.prodMk ih)

/-- The size of the deformation at time s. -/
noncomputable def dm (s : unitInterval) : ℝ := min s.val (1 - s.val)

lemma dm_nonneg (s : unitInterval) : 0 ≤ dm s := le_min s.2.1 (by linarith [s.2.2])

lemma dm_half (s : unitInterval) : dm s ≤ 1 / 2 := by
  unfold dm
  rcases le_total s.val (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- The left interval and the right interval at time s. -/
noncomputable def lft (s : unitInterval) : Interval :=
  ⟨1 - dm s, -dm s, by linarith [dm_half s], by linarith, by linarith [dm_nonneg s]⟩

noncomputable def rgt (s : unitInterval) : Interval :=
  ⟨1 - dm s, dm s, by linarith [dm_half s], by linarith [dm_nonneg s], by linarith⟩

lemma dm_cont : Continuous dm := continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)

lemma shrink_eq_one (L : Interval) (f : Map n) (h1 : L.r = 1) (h2 : L.c = 0) : shrink L f = f := by
  have h : L = Interval.one := by
    cases L
    simp only at h1 h2
    subst h1
    subst h2
    rfl
  rw [h, shrink_one]

lemma hcomm (f g : Map n) (hf : IsFramedLongKnot f) (hg : IsFramedLongKnot g) :
    ∃ H : unitInterval → Map n, (Continuous fun q : unitInterval × (ℝ × Disc n) => H q.1 q.2) ∧
      (∀ s, IsFramedLongKnot (H s)) ∧ H 0 = f ∘ g ∧ H 1 = g ∘ f := by
  have cf := cont_family lft (fun _ => f) (continuous_const.sub dm_cont) dm_cont.neg (hf.1.comp continuous_snd)
  have cg := cont_family rgt (fun _ => g) (continuous_const.sub dm_cont) dm_cont (hg.1.comp continuous_snd)
  have c1 : Continuous fun q : unitInterval × (ℝ × Disc n) => shrink (lft q.1) f (shrink (rgt q.1) g q.2) :=
    cf.comp (continuous_fst.prodMk cg)
  have c2 : Continuous fun q : unitInterval × (ℝ × Disc n) => shrink (rgt q.1) g (shrink (lft q.1) f q.2) :=
    cg.comp (continuous_fst.prodMk cf)
  refine ⟨fun s p => if s.val ≤ 1 / 2 then shrink (lft s) f (shrink (rgt s) g p) else shrink (rgt s) g (shrink (lft s) f p),
    ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le c1 c2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro q hq
    have hd : dm q.1 = 1 / 2 := by
      unfold dm
      rw [hq]
      norm_num
    have hdis : (lft q.1).Disj (rgt q.1) := by
      left
      change -dm q.1 + (1 - dm q.1) ≤ dm q.1 - (1 - dm q.1)
      rw [hd]
      norm_num
    exact congrFun (commute hdis hf hg) q.2
  · intro s
    by_cases hs : s.val ≤ 1 / 2
    · simp only [if_pos hs]
      exact framed_comp (framed_shrink _ hf) (framed_shrink _ hg)
    · simp only [if_neg hs]
      exact framed_comp (framed_shrink _ hg) (framed_shrink _ hf)
  · have hd : dm 0 = 0 := by simp [dm]
    have h1 : shrink (lft 0) f = f := shrink_eq_one _ _ (by change 1 - dm 0 = 1; rw [hd]; ring) (by change -dm 0 = 0; rw [hd]; ring)
    have h2 : shrink (rgt 0) g = g := shrink_eq_one _ _ (by change 1 - dm 0 = 1; rw [hd]; ring) (by change dm 0 = 0; rw [hd])
    funext p
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by simp
    simp only [if_pos h0]
    rw [h1, h2]
    rfl
  · have hd : dm 1 = 0 := by simp [dm]
    have h1 : shrink (lft 1) f = f := shrink_eq_one _ _ (by change 1 - dm 1 = 1; rw [hd]; ring) (by change -dm 1 = 0; rw [hd]; ring)
    have h2 : shrink (rgt 1) g = g := shrink_eq_one _ _ (by change 1 - dm 1 = 1; rw [hd]; ring) (by change dm 1 = 0; rw [hd])
    funext p
    have h0 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1]
      norm_num
    simp only [if_neg h0]
    rw [h1, h2]
    rfl

end OMA.P_arxiv_2301_08858

open OMA.P_arxiv_2301_08858 OMA.S_arxiv_2301_08858 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08858.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I L o f hf
    exact framed_kappa L o f hf
  · intro I L o o' f hf ho ho' hs
    exact well_defined L f hf o o' ho.1 ho'.1 (fun i => ⟨fun _ => ho'.2 i, fun _ => ho.2 i⟩) hs
  · intro f
    exact shrink_one f
  · intro I J e L o f
    rw [← kappa_map (fun j => e j) L (o.map e.symm) f, List.map_map]
    have h : ((fun j => e j) ∘ e.symm) = id := by
      funext i
      exact e.apply_symm_apply i
    rw [h, List.map_id]
  · intro I J L M o u f
    exact operad L M o u f
  · intro Z _ I L o f hr hc hf
    exact cont_kappa L o f hr hc hf
  · intro f g hf hg
    exact hcomm f g hf hg
