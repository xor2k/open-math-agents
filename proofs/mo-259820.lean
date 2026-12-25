import OMAStatements.S_mo_259820
import Mathlib

open OMA.S_mo_259820 Filter

namespace OMA_Helpers

def nd (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

theorem nd_len (x : ℕ → Bool) (n : ℕ) : (nd x n).length = n := by simp [nd]

theorem nd_take (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : (nd x n).take m = nd x m := by
  simp [nd, ← List.map_take, List.take_range, h]

theorem nd_succ (x : ℕ → Bool) (n : ℕ) : nd x (n+1) = nd x n ++ [x n] := by
  simp [nd, List.range_succ]

theorem nd_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ m < n, x m = y m) : nd x n = nd y n :=
  List.map_congr_left fun m hm => h m (List.mem_range.mp hm)

theorem nd_pre {x : ℕ → Bool} {n : ℕ} {s : List Bool} (h : s <+: nd x n) :
    s = nd x s.length := by
  have h1 := h.length_le
  rw [nd_len] at h1
  exact (List.prefix_iff_eq_take.mp h).trans (nd_take x h1)

theorem nd_mono (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : nd x m <+: nd x n := by
  rw [← nd_take x h]; exact List.take_prefix _ _

theorem depseq {X : Type*} (P : ℕ → X → Prop) (R : ℕ → X → X → Prop)
    (h0 : ∃ p, P 0 p) (hs : ∀ k p, P k p → ∃ q, P (k+1) q ∧ R k p q) :
    ∃ g : ℕ → X, (∀ k, P k (g k)) ∧ ∀ k, R k (g k) (g (k+1)) := by
  choose p0 h0 using h0
  choose F hF hR using hs
  let G : ∀ k, {p // P k p} := fun k =>
    Nat.rec ⟨p0, h0⟩ (fun k p => ⟨F k p.1 p.2, hF k p.1 p.2⟩) k
  exact ⟨fun k => (G k).1, fun k => (G k).2, fun k => hR k (G k).1 (G k).2⟩

theorem uncount {T : Set (List Bool)} (hT : IsPerfect T) :
    ¬ {x : ℕ → Bool | ∀ n, nd x n ∈ T}.Countable := by
  intro hc
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_subset_range.mp hc
  obtain ⟨t, ht, hr⟩ := depseq (fun k t => t ∈ T ∧ k ≤ t.length)
    (fun k t u => t <+: u ∧ ∃ m, ∃ h : m < u.length, u[m] ≠ g k m) ⟨[], hT.2.1, by simp⟩ (by
      rintro k t ⟨ht, hk⟩
      obtain ⟨s, hs, hts, h0, h1⟩ := hT.2.2 t ht
      have hl := hts.length_le
      refine ⟨s ++ [!(g k s.length)], ⟨?_, by simp; omega⟩,
        hts.trans (List.prefix_append _ _), s.length, by simp, by simp⟩
      cases g k s.length
      · exact h1
      · exact h0)
  have mono : ∀ i j, i ≤ j → t i <+: t j := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j _ ih => exact ih.trans (hr j).1
  let x : ℕ → Bool := fun i => (t (i+1))[i]'(ht (i+1)).2
  have hx : ∀ k i (h : i < (t k).length), x i = (t k)[i] := by
    intro k i h
    rcases le_total (i+1) k with l | l
    · exact (mono _ _ l).getElem _
    · exact ((mono _ _ l).getElem h).symm
  have hn : ∀ k, nd x (t k).length = t k := by
    intro k
    apply List.ext_getElem (nd_len _ _)
    intro i h1 h2
    simp [nd, hx k i h2]
  have hm : x ∈ {x : ℕ → Bool | ∀ n, nd x n ∈ T} := fun n =>
    hT.1 ((nd_mono x (ht n).2).trans ⟨[], by simp [hn n]⟩) (ht n).1
  obtain ⟨k, hk⟩ := hg hm
  obtain ⟨-, m, h, hne⟩ := hr k
  exact hne (by rw [hk, hx _ _ h])

theorem kernel {C : Set (ℕ → Bool)} (hC : ¬ C.Countable) (c : (ℕ → Bool) → ℕ → Bool) :
    ∃ K ⊆ C, K.Nonempty ∧ ∀ x ∈ K, ∀ N, ∃ y ∈ K, y ≠ x ∧ ∀ i < N, y i = x i ∧ c y i = c x i := by
  let fib : List Bool × List Bool → ℕ → Set (ℕ → Bool) :=
    fun p N => {y ∈ C | nd y N = p.1 ∧ nd (c y) N = p.2}
  let B : Set (ℕ → Bool) := ⋃ p, ⋃ N, ⋃ _ : (fib p N).Countable, fib p N
  have hB : B.Countable := Set.countable_iUnion fun p => Set.countable_iUnion fun N =>
    Set.countable_iUnion fun h => h
  have key : ∀ D ⊆ C, ¬ D.Countable → ∀ x, ∃ y ∈ D, y ∉ B ∧ y ≠ x := by
    intro D _ hD x
    by_contra! h
    refine hD ((hB.union (Set.countable_singleton x)).mono fun y hy => ?_)
    by_cases hb : y ∈ B
    · exact Or.inl hb
    · exact Or.inr (h y hy hb)
  refine ⟨C \ B, Set.diff_subset, ?_, ?_⟩
  · obtain ⟨y, h, h', -⟩ := key C subset_rfl hC (fun _ => true)
    exact ⟨y, h, h'⟩
  · rintro x ⟨hx, hxB⟩ N
    have hf : ¬ (fib (nd x N, nd (c x) N) N).Countable := fun h =>
      hxB (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨h, hx, rfl, rfl⟩⟩⟩)
    obtain ⟨y, hy, hyB, hne⟩ := key _ (fun _ h => h.1) hf x
    refine ⟨y, ⟨hy.1, hyB⟩, hne, fun i hi => ?_⟩
    have h1 := hy.2.1
    have h2 := hy.2.2
    simp only [nd, List.map_inj_left, List.mem_range] at h1 h2
    exact ⟨h1 i hi, h2 i hi⟩

theorem general {T : Set (List Bool)} (hT : IsPerfect T) {L : ℕ → ℕ} (hL : StrictMono L)
    (f : ℕ → List Bool → Bool) :
    ∃ (T' : Set (List Bool)) (σ : ℕ → ℕ), T' ⊆ T ∧ IsPerfect T' ∧ StrictMono σ ∧
      ∀ i k, i ≤ k → ∀ t ∈ T', t.length = L (σ k) → f i t = f i (t.take (L (σ i))) := by
  classical
  have hc : ∀ (x : ℕ → Bool) (i : ℕ), ∃ b : Bool,
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f i (nd x (L k)) = b := by
    intro x i
    by_cases h : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), f i (nd x (L k)) = true
    · exact ⟨true, h⟩
    · refine ⟨false, ?_⟩
      simpa using Ultrafilter.eventually_not.mpr h
  choose c hc using hc
  obtain ⟨K, hKC, ⟨x0, hx0⟩, hK⟩ := kernel (uncount hT) c
  have pick : ∀ (S : Set (ℕ → Bool)), S.Finite → ∀ k s : ℕ, ∃ s', s < s' ∧
      ∀ y ∈ S, ∀ i ≤ k, f i (nd y (L s')) = c y i := by
    intro S hS k s
    have h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ y ∈ S, ∀ i ∈ Set.Iic k,
        f i (nd y (L n)) = c y i :=
      (eventually_all_finite hS).mpr fun y _ =>
        (eventually_all_finite (Set.finite_Iic k)).mpr fun i _ => hc y i
    have h2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s < n :=
      Nat.hyperfilter_le_atTop (eventually_gt_atTop s)
    obtain ⟨n, h, h'⟩ := (h2.and h1).exists
    exact ⟨n, h, h'⟩
  obtain ⟨g, hP, hR⟩ := depseq (X := Set (ℕ → Bool) × ℕ)
    (fun k p => p.1.Finite ∧ p.1 ⊆ K ∧ p.1.Nonempty ∧
      ∀ y ∈ p.1, ∀ i ≤ k, f i (nd y (L p.2)) = c y i)
    (fun k p q => p.1 ⊆ q.1 ∧ p.2 < q.2 ∧
      (∀ y ∈ q.1, ∃ x ∈ p.1, (∀ i < L p.2, y i = x i) ∧ ∀ i ≤ k, c y i = c x i) ∧
      ∀ x ∈ p.1, ∃ y ∈ q.1, y ≠ x ∧ ∀ i < L p.2, y i = x i)
    (by
      obtain ⟨s, -, hs⟩ := pick {x0} (Set.finite_singleton _) 0 0
      exact ⟨({x0}, s), Set.finite_singleton _, by simpa using hx0, by simp, hs⟩)
    (by
      rintro k ⟨S, s⟩ ⟨hS, hSK, hne, -⟩
      choose! G hG hG' hG'' using fun x (hx : x ∈ K) => hK x hx (max (L s) (k+1))
      obtain ⟨s', hs, hs'⟩ := pick (S ∪ G '' S) (hS.union (hS.image G)) (k+1) s
      refine ⟨(S ∪ G '' S, s'), ⟨hS.union (hS.image G), ?_, hne.mono Set.subset_union_left, hs'⟩,
        Set.subset_union_left, hs, ?_, ?_⟩
      · rintro y (hy | ⟨x, hx, rfl⟩)
        · exact hSK hy
        · exact hG x (hSK hx)
      · rintro y (hy | ⟨x, hx, rfl⟩)
        · exact ⟨y, hy, fun _ _ => rfl, fun _ _ => rfl⟩
        · exact ⟨x, hx, fun i hi => (hG'' x (hSK hx) i (lt_max_of_lt_left hi)).1,
            fun i hi => (hG'' x (hSK hx) i (lt_max_of_lt_right (Nat.lt_succ_of_le hi))).2⟩
      · intro x hx
        exact ⟨G x, Or.inr ⟨x, hx, rfl⟩, hG' x (hSK hx),
          fun i hi => (hG'' x (hSK hx) i (lt_max_of_lt_left hi)).1⟩)
  have hσ : StrictMono fun k => (g k).2 := strictMono_nat_of_lt_succ fun k => (hR k).2.1
  have hS : Monotone fun k => (g k).1 := monotone_nat_of_le_succ fun k => (hR k).1
  have anc : ∀ k j, k ≤ j → ∀ y ∈ (g j).1, ∃ x ∈ (g k).1,
      (∀ i < L (g k).2, y i = x i) ∧ ∀ i ≤ k, c y i = c x i := by
    intro k j h
    induction j, h using Nat.le_induction with
    | base => exact fun y hy => ⟨y, hy, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ j h ih =>
      intro y hy
      obtain ⟨z, hz, h1, h2⟩ := (hR j).2.2.1 y hy
      obtain ⟨x, hx, h3, h4⟩ := ih z hz
      have hl : L (g k).2 ≤ L (g j).2 := hL.monotone (hσ.monotone h)
      exact ⟨x, hx, fun i hi => (h1 i (hi.trans_le hl)).trans (h3 i hi),
        fun i hi => (h2 i (hi.trans h)).trans (h4 i hi)⟩
  have good : ∀ j, ∀ y ∈ (g j).1, ∀ i k, i ≤ k → f i (nd y (L (g k).2)) = c y i := by
    intro j y hy i k hik
    obtain ⟨x, hx, h1, h2⟩ := anc k (max j k) (le_max_right _ _) y (hS (le_max_left j k) hy)
    rw [nd_congr h1, h2 i hik]
    exact (hP k).2.2.2 x hx i hik
  refine ⟨{t | ∃ k, ∃ x ∈ (g k).1, ∃ n, t = nd x n}, fun k => (g k).2, ?_, ⟨?_, ?_, ?_⟩, hσ, ?_⟩
  · rintro t ⟨k, x, hx, n, rfl⟩
    exact hKC ((hP k).2.1 hx) n
  · rintro s t hst ⟨k, x, hx, n, rfl⟩
    exact ⟨k, x, hx, _, nd_pre hst⟩
  · obtain ⟨x, hx⟩ := (hP 0).2.2.1
    exact ⟨0, x, hx, 0, rfl⟩
  · rintro t ⟨k, x, hx, n, rfl⟩
    have hx' : x ∈ (g (max k n)).1 := hS (le_max_left k n) hx
    obtain ⟨y, hy, hne, hag⟩ := (hR (max k n)).2.2.2 x hx'
    have hex : ∃ m, y m ≠ x m := Function.ne_iff.mp hne
    let m := Nat.find hex
    have hm : y m ≠ x m := Nat.find_spec hex
    have hlt : ∀ i < m, y i = x i := fun i hi => not_not.mp (Nat.find_min hex hi)
    have hnm : n ≤ m := by
      by_contra! h
      have h1 : max k n ≤ (g (max k n)).2 := hσ.id_le _
      have h2 : (g (max k n)).2 ≤ L (g (max k n)).2 := hL.id_le _
      exact hm (hag m (by omega))
    have e1 := nd_succ x m
    have e2 := nd_succ y m
    rw [nd_congr hlt] at e2
    have m1 : nd x m ++ [x m] ∈ {t | ∃ k, ∃ x ∈ (g k).1, ∃ n, t = nd x n} :=
      ⟨k, x, hx, m+1, e1.symm⟩
    have m2 : nd x m ++ [y m] ∈ {t | ∃ k, ∃ x ∈ (g k).1, ∃ n, t = nd x n} :=
      ⟨_, y, hy, m+1, e2.symm⟩
    refine ⟨nd x m, ⟨k, x, hx, m, rfl⟩, nd_mono x hnm, ?_⟩
    cases h1 : x m <;> cases h2 : y m <;> rw [h1] at m1 <;> rw [h2] at m2
    · exact absurd (h2.trans h1.symm) hm
    · exact ⟨m1, m2⟩
    · exact ⟨m2, m1⟩
    · exact absurd (h2.trans h1.symm) hm
  · rintro i k hik t ⟨j, x, hx, n, rfl⟩ hl
    rw [nd_len] at hl
    subst hl
    rw [nd_take x (hL.monotone (hσ.monotone hik)), good j x hx i k hik, good j x hx i i le_rfl]

theorem finite_case {T : Set (List Bool)} (hT : IsPerfect T) {L : ℕ → ℕ} (hL : StrictMono L)
    (m : ℕ) (f : Fin m → List Bool → Bool) :
    ∃ (c : Fin m → Bool) (T' : Set (List Bool)) (σ : ℕ → ℕ),
      T' ⊆ T ∧ IsPerfect T' ∧ StrictMono σ ∧
      ∀ (j : Fin m) (t : List Bool), t ∈ T' → t.length ∈ Set.range (L ∘ σ) → f j t = c j := by
  obtain ⟨T', σ, hsub, hT', hσ, h⟩ := general hT hL
    (fun i t => if h : i < m then f ⟨i, h⟩ t else false)
  have long : ∀ n, ∃ t ∈ T', n ≤ t.length := by
    intro n
    induction n with
    | zero => exact ⟨[], hT'.2.1, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, hn⟩ := ih
      obtain ⟨s, -, hts, hs, -⟩ := hT'.2.2 t ht
      have := hts.length_le
      exact ⟨_, hs, by simp; omega⟩
  obtain ⟨p, hp, hpl⟩ := long (L (σ m))
  refine ⟨fun j => f j (p.take (L (σ j))), {t ∈ T' | t <+: p ∨ p <+: t},
    fun k => σ (k + p.length), fun t ht => hsub ht.1, ⟨?_, ⟨hT'.2.1, Or.inl List.nil_prefix⟩, ?_⟩,
    fun a b hab => hσ (by omega), ?_⟩
  · rintro s t hst ⟨ht, h | h⟩
    · exact ⟨hT'.1 hst ht, Or.inl (hst.trans h)⟩
    · exact ⟨hT'.1 hst ht, List.prefix_or_prefix_of_prefix hst h⟩
  · have aux : ∀ t ∈ T', p <+: t → ∃ s ∈ {t ∈ T' | t <+: p ∨ p <+: t}, t <+: s ∧
        s ++ [false] ∈ {t ∈ T' | t <+: p ∨ p <+: t} ∧
        s ++ [true] ∈ {t ∈ T' | t <+: p ∨ p <+: t} := by
      intro t ht hpt
      obtain ⟨s, hs, hts, h0, h1⟩ := hT'.2.2 t ht
      have hps := hpt.trans hts
      exact ⟨s, ⟨hs, Or.inr hps⟩, hts, ⟨h0, Or.inr (hps.trans (List.prefix_append _ _))⟩,
        ⟨h1, Or.inr (hps.trans (List.prefix_append _ _))⟩⟩
    rintro t ⟨ht, h | h⟩
    · obtain ⟨s, hs, hps, h'⟩ := aux p hp List.prefix_rfl
      exact ⟨s, hs, h.trans hps, h'⟩
    · exact aux t ht h
  · rintro j t ⟨ht, hpt⟩ ⟨k, hk⟩
    have hk' : t.length = L (σ (k + p.length)) := hk.symm
    have h1 : k + p.length ≤ σ (k + p.length) := hσ.id_le _
    have h2 : σ (k + p.length) ≤ L (σ (k + p.length)) := hL.id_le _
    have h3 : m ≤ σ m := hσ.id_le _
    have h4 : σ m ≤ L (σ m) := hL.id_le _
    have hj := j.2
    have hpt' : p <+: t := by
      rcases hpt with h | h
      · have := h.length_le
        rw [h.eq_of_length (by omega)]
      · exact h
    have hh := h j (k + p.length) (by omega) t ht hk'
    simp only [hj, dif_pos] at hh
    have hl : L (σ j) ≤ p.length := (hL.monotone (hσ.monotone hj.le)).trans hpl
    obtain ⟨u, rfl⟩ := hpt'
    rw [List.take_append_of_le_length hl] at hh
    exact hh

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_259820.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T L f hT hL
    obtain ⟨c, T', σ, h1, h2, h3, h4⟩ := finite_case hT hL 1 (fun _ => f)
    exact ⟨c 0, T', σ, h1, h2, h3, h4 0⟩
  · intro T m f hT
    obtain ⟨c, T', σ, h1, h2, h3, h4⟩ := finite_case hT strictMono_id m f
    exact ⟨c, T', σ, h1, h2, h3, h4⟩
  · intro T f hT
    obtain ⟨T', σ, h1, h2, h3, h4⟩ := general hT strictMono_id f
    refine ⟨T', σ, h1, h2, h3, fun i => ⟨σ i, ⟨i, rfl⟩, ?_⟩⟩
    rintro t ht ⟨k, hk⟩ hlt
    rw [← hk] at hlt
    exact h4 i k (h3.lt_iff_lt.mp hlt).le t ht hk.symm
