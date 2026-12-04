import OMAStatements.S_oeis_a147300

open OMA.S_oeis_a147300

lemma a147300_prod_pos (s : Finset ℕ) (h : ∀ p ∈ s, 1 < p) :
    0 < s.prod id ∧ (s.Nonempty → 1 < s.prod id) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hps : 1 < p := h p (Finset.mem_insert_self p s)
    have hs : 0 < s.prod id :=
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq))).1
    have hle : p ≤ p * s.prod id := by
      simpa using Nat.mul_le_mul_left p (show 1 ≤ s.prod id by omega)
    rw [Finset.prod_insert hp]
    exact ⟨Nat.mul_pos (show 0 < p by omega) hs, fun _ => lt_of_lt_of_le hps hle⟩

lemma a147300_prod_subset (s t : Finset ℕ) (h : s ⊆ t) (ht : ∀ p ∈ t, 1 < p) :
    s.prod id ≤ t.prod id ∧ (t.prod id = s.prod id ↔ t = s) := by
  classical
  have hd : Disjoint s (t \ s) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hpd
    exact (Finset.mem_sdiff.mp hpd).2 hp
  have hu : s ∪ (t \ s) = t := by
    ext p
    by_cases hp : p ∈ s
    · simp [hp, h hp]
    · simp [hp]
  have hprod : t.prod id = s.prod id * (t \ s).prod id := by
    rw [← Finset.prod_union hd, hu]
  have hspos := (a147300_prod_pos s (fun p hp => ht p (h hp))).1
  have hdiff := a147300_prod_pos (t \ s) (fun p hp => ht p (Finset.mem_sdiff.mp hp).1)
  constructor
  · rw [hprod]
    simpa using Nat.mul_le_mul_left (s.prod id) (show 1 ≤ (t \ s).prod id by omega)
  · constructor
    · intro he
      apply Finset.Subset.antisymm ?_ h
      intro p hp
      by_contra hps
      have hh := hdiff.2 ⟨p, Finset.mem_sdiff.mpr ⟨hp, hps⟩⟩
      have hlt : s.prod id < s.prod id * (t \ s).prod id := by
        simpa using Nat.mul_lt_mul_of_pos_left hh hspos
      omega
    · intro he
      rw [he]

lemma a147300_primeFactors (n m : ℕ) (hm : 0 < m) (hmn : m < n) :
    (m * n * (n - m)).primeFactors =
      m.primeFactors ∪ n.primeFactors ∪ (n - m).primeFactors := by
  rw [Nat.primeFactors_mul (Nat.ne_of_gt (Nat.mul_pos hm (by omega))) (by omega : n - m ≠ 0),
    Nat.primeFactors_mul (by omega : m ≠ 0) (by omega : n ≠ 0)]

lemma a147300_rad_subset (n m : ℕ) (hm : 0 < m) (hmn : m < n) :
    rad n ≤ rad (m * n * (n - m)) ∧
    (rad (m * n * (n - m)) = rad n ↔
      m.primeFactors ⊆ n.primeFactors ∧ (n - m).primeFactors ⊆ n.primeFactors) := by
  unfold rad
  have hp := a147300_primeFactors n m hm hmn
  have hsub : n.primeFactors ⊆ (m * n * (n - m)).primeFactors := by
    rw [hp]
    intro p h
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
  obtain ⟨hle, heq⟩ :=
    a147300_prod_subset n.primeFactors _ hsub
      (fun p h => (Nat.prime_of_mem_primeFactors h).one_lt)
  refine ⟨hle, heq.trans ?_⟩
  rw [hp]
  constructor
  · intro h
    constructor
    · intro p hpm
      rw [← h]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hpm)))
    · intro p hpm
      rw [← h]
      exact Finset.mem_union.mpr (Or.inr hpm)
  · rintro ⟨hl, hr⟩
    rw [hp] at hsub
    apply Finset.Subset.antisymm ?_ hsub
    intro p h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hl h
      · exact h
    · exact hr h

theorem OMA.solution : type_of% @OMA.S_oeis_a147300.main := by
  intro n hn
  let s := Finset.Icc 1 (n - 1)
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨b, hb, hbkey⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (s.image (key n)) (hs.image (key n)))
  have hb₀ : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb₁ : b < n := by
    have h := (Finset.mem_Icc.mp hb).2
    omega
  have hab : a n = b := by
    unfold a
    rw [dif_pos hn]
    change ((s.image (key n)).min' (hs.image (key n))) % n = b
    rw [← hbkey]
    simp [key, Nat.add_mod, Nat.mod_eq_of_lt hb₁]
  have ha₀ : 0 < a n := by simpa [hab] using hb₀
  have ha₁ : a n < n := by simpa [hab] using hb₁
  have hkey : ∀ m : ℕ, 0 < m → m < n → key n (a n) ≤ key n m := by
    intro m hm hmn
    have hms : m ∈ s := Finset.mem_Icc.mpr ⟨hm, by omega⟩
    rw [hab, hbkey]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m, hms, rfl⟩)
  have hmin : ∀ m : ℕ, 0 < m → m < n →
      rad (a n * n * (n - a n)) ≤ rad (m * n * (n - m)) := by
    intro m hm hmn
    have h := hkey m hm hmn
    unfold key at h
    by_contra hnle
    have hlt : rad (m * n * (n - m)) + 1 ≤ rad (a n * n * (n - a n)) := by omega
    have hmul := Nat.mul_le_mul_right n hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have htie : ∀ m : ℕ, 0 < m → m < n →
      rad (m * n * (n - m)) = rad (a n * n * (n - a n)) → a n ≤ m := by
    intro m hm hmn hr
    have h := hkey m hm hmn
    unfold key at h
    rw [hr] at h
    omega
  refine ⟨ha₀, ha₁, hmin, htie, ?_, ?_⟩
  · have hh : n - (n - a n) = a n := by omega
    have hr : rad ((n - a n) * n * (n - (n - a n))) =
        rad (a n * n * (n - a n)) := by
      rw [hh]
      congr 1
      ac_rfl
    have h := htie (n - a n) (by omega) (by omega) hr
    omega
  · rintro ⟨k, hk⟩
    have hk₀ : 0 < k := by omega
    have hk₁ : k < n := by omega
    have hnk : n - k = k := by omega
    have hkn : k ∣ n := ⟨2, by omega⟩
    have hsupp : k.primeFactors ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans hdvd hkn, by omega⟩
    have hrad := (a147300_rad_subset n k hk₀ hk₁).2.mpr ⟨hsupp, by simpa [hnk]⟩
    have heq : rad (a n * n * (n - a n)) = rad n :=
      le_antisymm (hrad ▸ hmin k hk₀ hk₁) (a147300_rad_subset n (a n) ha₀ ha₁).1
    refine ⟨heq, ?_⟩
    intro m hm hmn
    rw [heq]
    exact (a147300_rad_subset n m hm hmn).2
