import OMAStatements.S_arxiv_1912_07733

/-!
Zhang's Lemma 2.1 (arXiv:1912.07733) follows from uniqueness of the geodesic between
the first and last common vertices. A segment of a geodesic inherits optimality and
uniqueness by replacing that segment with a competitor with the same endpoints.
-/

namespace OMA.P_arxiv_1912_07733

open OMA.S_arxiv_1912_07733

private lemma score_congr {w : ℤ × ℤ → ℝ} {a b : ℤ} {p q : ℤ → ℤ}
    (h : Set.EqOn p q (Set.Ico a b)) : score w a b p = score w a b q := by
  unfold score
  apply Finset.sum_congr rfl
  intro t ht
  rw [vertex, vertex, h (Finset.mem_Ico.mp ht)]

private lemma score_append {w : ℤ × ℤ → ℝ} {a m b : ℤ} {p : ℤ → ℤ}
    (ham : a ≤ m) (hmb : m ≤ b) : score w a m p + score w m b p = score w a b p := by
  unfold score
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a m b),
    Finset.Ico_union_Ico_eq_Ico ham hmb]

/-- Restricting a geodesic to any closed subinterval preserves its geodesic property. -/
private lemma geodesic_restrict {w : ℤ × ℤ → ℝ} {a b m n : ℤ} {p : ℤ → ℤ}
    (hp : IsGeodesic w a b (p a) (p b) p) (ham : a ≤ m) (hmn : m ≤ n) (hnb : n ≤ b) :
    IsGeodesic w m n (p m) (p n) p := by
  classical
  refine ⟨⟨rfl, rfl, fun t ht => hp.1.2.2 t (Set.Ico_subset_Ico ham hnb ht)⟩, ?_⟩
  intro q hq
  let r := (Set.Icc m n).piecewise q p
  have hr_inside : Set.EqOn r q (Set.Icc m n) :=
    fun _ ht => Set.piecewise_eq_of_mem _ _ _ ht
  have hr_outside {t : ℤ} (ht : t ≤ m ∨ n ≤ t) : r t = p t := by
    by_cases h : t ∈ Set.Icc m n
    · rw [hr_inside h]
      rcases ht with ht | ht
      · simpa only [le_antisymm ht h.1] using hq.1
      · simpa only [le_antisymm h.2 ht] using hq.2.1
    · exact Set.piecewise_eq_of_notMem _ _ _ h
  have hr_path : IsPath a b (p a) (p b) r := by
    refine ⟨hr_outside (Or.inl ham), hr_outside (Or.inr hnb), ?_⟩
    intro t ht
    by_cases htm : t < m
    · rw [hr_outside (Or.inl (show t + 1 ≤ m by omega)), hr_outside (Or.inl htm.le)]
      exact hp.1.2.2 t ht
    · by_cases hnt : n ≤ t
      · rw [hr_outside (Or.inr (show n ≤ t + 1 by omega)), hr_outside (Or.inr hnt)]
        exact hp.1.2.2 t ht
      · have ht' : t ∈ Set.Ico m n := ⟨le_of_not_gt htm, lt_of_not_ge hnt⟩
        have hnext : t + 1 ∈ Set.Icc m n := ⟨by omega, by omega⟩
        rw [hr_inside hnext, hr_inside ⟨ht'.1, ht'.2.le⟩]
        exact hq.2.2 t ht'
  have hsplit (s : ℤ → ℤ) :
      score w a b s = score w a m s + score w m n s + score w n b s := by
    rw [score_append ham hmn, score_append (ham.trans hmn) hnb]
  have hleft : score w a m r = score w a m p :=
    score_congr fun _ ht => hr_outside (Or.inl ht.2.le)
  have hmiddle : score w m n r = score w m n q :=
    score_congr fun _ ht => hr_inside ⟨ht.1, ht.2.le⟩
  have hright : score w n b r = score w n b p :=
    score_congr fun _ ht => hr_outside (Or.inr ht.1)
  have hsplice : score w a b r = score w a m p + score w m n q + score w n b p := by
    rw [hsplit r, hleft, hmiddle, hright]
  obtain ⟨hle, huniq⟩ := hp.2 r hr_path
  constructor
  · rw [hsplice, hsplit p] at hle
    exact le_of_add_le_add_left (le_of_add_le_add_right hle)
  · intro heq t ht
    have hfull : score w a b r = score w a b p := by
      rw [hsplice, heq, hsplit p]
    exact (hr_inside ht).symm.trans (huniq hfull (Set.Icc_subset_Icc ham hnb ht))

end OMA.P_arxiv_1912_07733

open OMA.S_arxiv_1912_07733 OMA.P_arxiv_1912_07733 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07733.main := by
  intro w a b c d p q _ _ hp hq
  let common := (Finset.Icc a b ∩ Finset.Icc c d).filter fun t => p t = q t
  have mem_common (t : ℤ) :
      t ∈ common ↔ t ∈ Set.Icc a b ∧ t ∈ Set.Icc c d ∧ p t = q t := by
    simp only [common, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc, Set.mem_Icc, and_assoc]
  have mem_inter (z : ℤ × ℤ) : z ∈ trace a b p ∩ trace c d q ↔
      z.1 + z.2 ∈ common ∧ p (z.1 + z.2) = z.1 := by
    constructor
    · rintro ⟨⟨hpz, hpx⟩, ⟨hqz, hqx⟩⟩
      exact ⟨(mem_common _).2 ⟨hpz, hqz, hpx.trans hqx.symm⟩, hpx⟩
    · rintro ⟨ht, hpx⟩
      obtain ⟨hpz, hqz, heq⟩ := (mem_common _).1 ht
      exact ⟨⟨hpz, hpx⟩, ⟨hqz, heq.symm.trans hpx⟩⟩
  by_cases h : common.Nonempty
  · let m := common.min' h
    let n := common.max' h
    have hm : m ∈ common := common.min'_mem h
    have hn : n ∈ common := common.max'_mem h
    have hmn : m ≤ n := common.le_max' m hm
    obtain ⟨hmab, hmcd, hmpq⟩ := (mem_common m).1 hm
    obtain ⟨hnab, hncd, hnpq⟩ := (mem_common n).1 hn
    have hp' := geodesic_restrict hp hmab.1 hmn hnab.2
    have hq' : IsGeodesic w m n (p m) (p n) q := by
      rw [hmpq, hnpq]
      exact geodesic_restrict hq hmcd.1 hmn hncd.2
    obtain ⟨hle, huniq⟩ := hp'.2 q hq'.1
    have hagree := huniq (le_antisymm hle (hq'.2 p hp'.1).1)
    have common_eq (t : ℤ) : t ∈ common ↔ t ∈ Set.Icc m n := by
      constructor
      · intro ht
        exact ⟨common.min'_le t ht, common.le_max' t ht⟩
      · intro ht
        exact (mem_common t).2
          ⟨Set.Icc_subset_Icc hmab.1 hnab.2 ht, Set.Icc_subset_Icc hmcd.1 hncd.2 ht,
            (hagree ht).symm⟩
    right
    refine ⟨m, n, p, hmn, hp', ?_⟩
    ext z
    change z ∈ trace a b p ∩ trace c d q ↔
      z.1 + z.2 ∈ Set.Icc m n ∧ p (z.1 + z.2) = z.1
    rw [mem_inter, common_eq]
  · left
    exact Set.eq_empty_iff_forall_notMem.2 fun z hz => h ⟨_, ((mem_inter z).1 hz).1⟩
