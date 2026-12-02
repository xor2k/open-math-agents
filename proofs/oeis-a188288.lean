import OMAStatements.S_oeis_a188288

namespace OMA.S_oeis_a188288

open Finset PowerSeries

private theorem mem_mask_iff {m k : ℕ} : k ∈ mask m ↔ k ≤ m ∧ k ≠ 1 := by
  simp [mask, and_comm]

private theorem mem_sumset_iff {A B : Finset ℕ} {k : ℕ} :
    k ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = k := by
  simp [sumset]

private theorem zero_factors {A B : Finset ℕ} {m : ℕ} (h : sumset A B = mask m) :
    0 ∈ A ∧ 0 ∈ B := by
  have hz : 0 ∈ sumset A B := by rw [h]; simp [mem_mask_iff]
  obtain ⟨a, ha, b, hb, hab⟩ := mem_sumset_iff.mp hz
  convert And.intro ha hb <;> omega

private theorem sum_mem_mask {A B : Finset ℕ} {m a b : ℕ}
    (h : sumset A B = mask m) (ha : a ∈ A) (hb : b ∈ B) :
    a + b ∈ mask m := h ▸ mem_sumset_iff.mpr ⟨a, ha, b, hb, rfl⟩

private theorem max_add_max {A B : Finset ℕ} {m : ℕ}
    (hm : 2 ≤ m) (h : sumset A B = mask m)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    A.max' hA + B.max' hB = m := by
  apply le_antisymm
  · exact (mem_mask_iff.mp (sum_mem_mask h (max'_mem A hA) (max'_mem B hB))).1
  · have hk : m ∈ sumset A B := by rw [h]; exact mem_mask_iff.mpr ⟨le_rfl, by omega⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset_iff.mp hk
    exact Nat.add_le_add (le_max' A a ha) (le_max' B b hb)

private theorem canonical_cofactor {A : Finset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hA : A.Nonempty) :
    (∃ B, sumset A B = mask m) ↔ sumset A (mask (m - A.max' hA)) = mask m := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨B, h⟩
  have ⟨h0A, h0B⟩ := zero_factors h
  have hB : B.Nonempty := ⟨0, h0B⟩
  have hmax := max_add_max hm h hA hB
  have hBsub : B ⊆ mask (m - A.max' hA) := by
    intro b hb
    have hbmax := le_max' B b hb
    have hbmask : b ∈ mask m := by simpa using sum_mem_mask h h0A hb
    exact mem_mask_iff.mpr ⟨by omega, (mem_mask_iff.mp hbmask).2⟩
  ext k
  simp only [mem_sumset_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hamask : a ∈ mask m := by simpa using sum_mem_mask h ha h0B
    obtain ⟨hbmax, hb1⟩ := mem_mask_iff.mp hb
    have hamax := le_max' A a ha
    exact mem_mask_iff.mpr ⟨by omega, by have := (mem_mask_iff.mp hamask).2; omega⟩
  · intro hk
    rw [← h, mem_sumset_iff] at hk
    obtain ⟨a, ha, b, hb, rfl⟩ := hk
    exact ⟨a, ha, b, hBsub hb, rfl⟩

/-- The positions contributed by a single one-bit with a cofactor of maximum position e. -/
private def covers (e : ℕ) (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ a ∈ A, a = k ∨ a + 2 ≤ k ∧ k ≤ a + e

private theorem mem_sumset_mask {e k : ℕ} {A : Finset ℕ} :
    k ∈ sumset A (mask e) ↔ covers e A k := by
  simp only [mem_sumset_iff, covers, mem_mask_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨hbe, hb1⟩, hab⟩
    exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, hk⟩
    exact ⟨a, ha, k - a, by omega⟩

/-- Coverage up through the position immediately after the highest one-bit. -/
private def Valid (e m : ℕ) (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ m ∈ A ∧ (∀ a ∈ A, a ≤ m) ∧
    ∀ k, 2 ≤ k → k ≤ m + 1 → covers e A k

private theorem valid_iff_sumset {e m : ℕ} (he : 2 ≤ e) {A : Finset ℕ} :
    (Valid e m A ∧ 1 ∉ A) ↔
      (sumset A (mask e) = mask (m + e) ∧ m ∈ A ∧ ∀ a ∈ A, a ≤ m) := by
  constructor
  · rintro ⟨⟨h0, hm, hmax, hcov⟩, h1⟩
    refine ⟨?_, hm, hmax⟩
    ext k
    rw [mem_sumset_mask, mem_mask_iff]
    constructor
    · rintro ⟨a, ha, hak⟩
      have := hmax a ha
      have ha1 : a ≠ 1 := fun h => h1 (h ▸ ha)
      omega
    · rintro ⟨hk, hk1⟩
      by_cases hz : k = 0
      · exact ⟨0, h0, Or.inl hz.symm⟩
      by_cases hl : k ≤ m + 1
      · exact hcov k (by omega) hl
      exact ⟨m, hm, Or.inr ⟨by omega, hk⟩⟩
  · rintro ⟨h, hm, hmax⟩
    have h0 := (zero_factors h).1
    refine ⟨⟨h0, hm, hmax, ?_⟩, ?_⟩
    · intro k h2 hk
      rw [← mem_sumset_mask, h, mem_mask_iff]
      omega
    · intro h1
      have hb : 0 ∈ mask e := by simp [mem_mask_iff]
      have hs : 1 ∈ mask (m + e) := by simpa using sum_mem_mask h h1 hb
      exact (mem_mask_iff.mp hs).2 rfl

/-- A gap of length e or e+1 must be paired with a subsequent gap of length one. -/
private def parts (e : ℕ) : Finset ℕ := Icc 1 (e - 1) ∪ {e + 1, e + 2}

private theorem mem_parts_iff {e p : ℕ} :
    p ∈ parts e ↔ (1 ≤ p ∧ p < e) ∨ p = e + 1 ∨ p = e + 2 := by
  simp only [parts, mem_union, mem_Icc, mem_insert, mem_singleton]
  omega

private def prepend (e p : ℕ) (A : Finset ℕ) : Finset ℕ :=
  insert 0 (if e < p then insert (p - 1) (A.image (p + ·)) else A.image (p + ·))

private theorem mem_prepend {e p a : ℕ} {A : Finset ℕ} :
    a ∈ prepend e p A ↔ a = 0 ∨ (e < p ∧ a = p - 1) ∨ ∃ b ∈ A, p + b = a := by
  by_cases h : e < p <;> simp [prepend, h]

private theorem covers_prepend {e p k : ℕ} {A : Finset ℕ}
    (h0 : 0 ∈ A) (hk : 2 ≤ k) :
    covers e (prepend e p A) (p + k) ↔ covers e A k := by
  constructor
  · rintro ⟨a, ha, hac⟩
    rcases mem_prepend.mp ha with rfl | ⟨_, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨0, h0, Or.inr ⟨hk, by omega⟩⟩
    · exact ⟨0, h0, Or.inr ⟨hk, by omega⟩⟩
    · exact ⟨b, hb, by omega⟩
  · rintro ⟨b, hb, hbc⟩
    exact ⟨p + b, mem_prepend.mpr (Or.inr (Or.inr ⟨b, hb, rfl⟩)), by omega⟩

private theorem valid_prepend {e p m : ℕ} (he : 2 ≤ e) (hp : p ∈ parts e)
    {A : Finset ℕ} (h0 : 0 ∈ A) :
    Valid e (p + m) (prepend e p A) ↔ Valid e m A := by
  have hp' := mem_parts_iff.mp hp
  have hp0 : 0 < p := by omega
  have hzero : 0 ∈ prepend e p A := mem_prepend.mpr (Or.inl rfl)
  have hstart : p ∈ prepend e p A := mem_prepend.mpr (Or.inr (Or.inr ⟨0, h0, by omega⟩))
  constructor
  · rintro ⟨_, htop, hbound, hcov⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · rcases mem_prepend.mp htop with h | ⟨_, h⟩ | ⟨a, ha, h⟩
      · omega
      · omega
      · rwa [show a = m by omega] at ha
    · intro a ha
      have := hbound (p + a) (mem_prepend.mpr (Or.inr (Or.inr ⟨a, ha, rfl⟩)))
      omega
    · intro k hk hk'
      exact (covers_prepend h0 hk).mp (hcov (p + k) (by omega) (by omega))
  · rintro ⟨_, htop, hbound, hcov⟩
    refine ⟨hzero, mem_prepend.mpr (Or.inr (Or.inr ⟨m, htop, rfl⟩)), ?_, ?_⟩
    · intro a ha
      rcases mem_prepend.mp ha with rfl | ⟨_, rfl⟩ | ⟨b, hb, rfl⟩
      · omega
      · omega
      · have := hbound b hb
        omega
    · intro k hk hk'
      by_cases hlarge : p + 2 ≤ k
      · rw [show k = p + (k - p) by omega]
        exact (covers_prepend h0 (by omega)).mpr (hcov (k - p) (by omega) (by omega))
      by_cases hshort : p < e
      · by_cases hs : k = p
        · exact ⟨p, hstart, Or.inl hs.symm⟩
        · exact ⟨0, hzero, Or.inr ⟨by omega, by omega⟩⟩
      · have hpair : p - 1 ∈ prepend e p A := mem_prepend.mpr (Or.inr (Or.inl ⟨by omega, rfl⟩))
        by_cases hlt : k < p - 1
        · exact ⟨0, hzero, Or.inr ⟨by omega, by omega⟩⟩
        by_cases hs : k = p - 1
        · exact ⟨p - 1, hpair, Or.inl hs.symm⟩
        by_cases hsp : k = p
        · exact ⟨p, hstart, Or.inl hsp.symm⟩
        exact ⟨p - 1, hpair, Or.inr ⟨by omega, by omega⟩⟩

private def firstGap (e p : ℕ) : ℕ := if e < p then p - 1 else p

private theorem firstGap_injective {e p q : ℕ} (hp : p ∈ parts e) (hq : q ∈ parts e)
    (h : firstGap e p = firstGap e q) : p = q := by
  have hp' := mem_parts_iff.mp hp
  have hq' := mem_parts_iff.mp hq
  unfold firstGap at h
  split at h <;> split at h <;> omega

private theorem firstGap_spec {e p : ℕ} (he : 2 ≤ e) (hp : p ∈ parts e)
    {A : Finset ℕ} (h0 : 0 ∈ A) :
    0 < firstGap e p ∧ firstGap e p ∈ prepend e p A ∧
    ∀ a ∈ prepend e p A, 0 < a → firstGap e p ≤ a := by
  have hp' := mem_parts_iff.mp hp
  by_cases h : e < p
  · rw [firstGap, if_pos h]
    refine ⟨by omega, mem_prepend.mpr (Or.inr (Or.inl ⟨h, rfl⟩)), ?_⟩
    intro a ha ha0
    rcases mem_prepend.mp ha with rfl | ⟨_, rfl⟩ | ⟨b, hb, hab⟩ <;> omega
  · rw [firstGap, if_neg h]
    refine ⟨by omega, mem_prepend.mpr (Or.inr (Or.inr ⟨0, h0, by omega⟩)), ?_⟩
    intro a ha ha0
    rcases mem_prepend.mp ha with rfl | ⟨_, rfl⟩ | ⟨b, hb, hab⟩ <;> omega

private theorem prepend_injective {e p q : ℕ} (he : 2 ≤ e)
    (hp : p ∈ parts e) (hq : q ∈ parts e) {A B : Finset ℕ} (hA : 0 ∈ A) (hB : 0 ∈ B)
    (h : prepend e p A = prepend e q B) : p = q ∧ A = B := by
  obtain ⟨hp0, hpm, hpl⟩ := firstGap_spec he hp hA
  obtain ⟨hq0, hqm, hql⟩ := firstGap_spec he hq hB
  have hpq : p = q := firstGap_injective hp hq (le_antisymm
    (hpl _ (h.symm ▸ hqm) hq0) (hql _ (h ▸ hpm) hp0))
  subst q
  refine ⟨rfl, ?_⟩
  have hp' := mem_parts_iff.mp hp
  have recover (C : Finset ℕ) (a : ℕ) : p + a ∈ prepend e p C ↔ a ∈ C := by
    rw [mem_prepend]
    constructor
    · rintro (heq | ⟨_, heq⟩ | ⟨b, hb, heq⟩)
      · omega
      · omega
      · rwa [show b = a by omega] at hb
    · exact fun ha => Or.inr (Or.inr ⟨a, ha, rfl⟩)
  ext a
  rw [← recover A, h, recover]

private theorem valid_split {e m : ℕ} (he : 2 ≤ e) (hm : 0 < m)
    {A : Finset ℕ} (hA : Valid e m A) :
    ∃ p ∈ parts e, p ≤ m ∧ ∃ B, Valid e (m - p) B ∧ A = prepend e p B := by
  obtain ⟨h0, hM, hbound, hcov⟩ := hA
  let H := A.erase 0
  have hH : H.Nonempty := ⟨m, mem_erase.mpr ⟨by omega, hM⟩⟩
  let d := H.min' hH
  obtain ⟨hd0', hdA⟩ := mem_erase.mp (min'_mem H hH)
  have hd0 : 0 < d := by omega
  have hdmin (a : ℕ) (ha : a ∈ A) (ha0 : 0 < a) : d ≤ a :=
    min'_le H a (mem_erase.mpr ⟨by omega, ha⟩)
  have hdmax := hbound d hdA
  have hdle : d ≤ e + 1 := by
    by_contra! h
    obtain ⟨a, ha, hac⟩ := hcov (e + 1) (by omega) (by omega)
    by_cases ha0 : a = 0
    · omega
    · have := hdmin a ha (by omega)
      omega
  have hnext (h : e ≤ d) : d + 1 ∈ A := by
    obtain ⟨a, ha, hac⟩ := hcov (d + 1) (by omega) (by omega)
    by_cases ha0 : a = 0
    · omega
    · have := hdmin a ha (by omega)
      have : a = d + 1 := by omega
      rwa [← this]
  let p := if d < e then d else d + 1
  have hp : p ∈ parts e := by
    rw [mem_parts_iff]
    dsimp [p]
    split <;> omega
  have hpA : p ∈ A := by
    dsimp [p]
    split
    · exact hdA
    · exact hnext (by omega)
  have hpm := hbound p hpA
  let B := (A.filter (p ≤ ·)).image (· - p)
  have hB_iff (a : ℕ) : a ∈ B ↔ p + a ∈ A := by
    simp only [B, mem_image, mem_filter]
    constructor
    · rintro ⟨b, ⟨hb, hb'⟩, hab⟩
      rwa [show p + a = b by omega]
    · intro ha
      exact ⟨p + a, ⟨ha, by omega⟩, by omega⟩
  have hB0 : 0 ∈ B := (hB_iff 0).mpr (by simpa using hpA)
  have heq : A = prepend e p B := by
    ext a
    simp only [mem_prepend, hB_iff]
    constructor
    · intro ha
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      have had := hdmin a ha (by omega)
      by_cases hap : p ≤ a
      · have hab : p + (a - p) = a := by omega
        exact Or.inr (Or.inr ⟨a - p, by rwa [hab], hab⟩)
      · right
        left
        dsimp [p] at hap ⊢
        split at hap
        · omega
        · split <;> omega
    · rintro (rfl | ⟨hl, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact h0
      · have hp' : p - 1 = d := by
          dsimp [p] at hl ⊢
          split at hl <;> split <;> omega
        rwa [hp']
      · exact hb
  refine ⟨p, hp, hpm, B, ?_, heq⟩
  apply (valid_prepend he hp hB0).mp
  rw [← heq, Nat.add_sub_of_le hpm]
  exact ⟨h0, hM, hbound, hcov⟩

private noncomputable def supports (m : ℕ) (P : Finset ℕ → Prop) : Finset (Finset ℕ) := by
  classical
  exact (range (m + 1)).powerset.filter P

private theorem mem_supports {m : ℕ} {A : Finset ℕ} {P : Finset ℕ → Prop} :
    A ∈ supports m P ↔ (∀ a ∈ A, a ≤ m) ∧ P A := by
  simp [supports, subset_iff]

private noncomputable def good (e m : ℕ) : Finset (Finset ℕ) := supports m (Valid e m)

private noncomputable def initial (e m : ℕ) : Finset (Finset ℕ) :=
  supports m (fun A => Valid e m A ∧ 1 ∉ A)

private theorem mem_good {e m : ℕ} {A : Finset ℕ} : A ∈ good e m ↔ Valid e m A := by
  rw [good, mem_supports]
  exact ⟨And.right, fun h => ⟨h.2.2.1, h⟩⟩

private theorem mem_initial {e m : ℕ} {A : Finset ℕ} :
    A ∈ initial e m ↔ Valid e m A ∧ 1 ∉ A := by
  rw [initial, mem_supports]
  exact ⟨And.right, fun h => ⟨h.1.2.2.1, h⟩⟩

private theorem good_zero (e : ℕ) : good e 0 = {{0}} := by
  ext A
  rw [mem_good, mem_singleton]
  constructor
  · intro h
    ext a
    rw [mem_singleton]
    exact ⟨fun ha => by have := h.2.2.1 a ha; omega, fun h' => h' ▸ h.1⟩
  · rintro rfl
    simpa [Valid] using (fun k (h : 2 ≤ k) (h' : k ≤ 1) => (by omega : covers e {0} k))

private theorem initial_zero (e : ℕ) : initial e 0 = {{0}} := by
  ext A
  rw [mem_initial, ← mem_good, good_zero, mem_singleton]
  aesop

private theorem card_good (e m : ℕ) (he : 2 ≤ e) (hm : 0 < m) :
    (good e m).card = ∑ p ∈ (parts e).filter (· ≤ m), (good e (m - p)).card := by
  classical
  rw [← card_sigma]
  symm
  apply Finset.card_nbij (fun z : Σ _ : ℕ, Finset ℕ => prepend e z.1 z.2)
  · rintro ⟨p, B⟩ hz
    obtain ⟨hp, hB⟩ := mem_sigma.mp (show (⟨p, B⟩ : Σ _ : ℕ, Finset ℕ) ∈
      ((parts e).filter (· ≤ m)).sigma (fun p => good e (m - p)) from hz)
    obtain ⟨hp, hpm⟩ := mem_filter.mp hp
    have hv := mem_good.mp hB
    apply mem_good.mpr
    simpa only [Nat.add_sub_of_le hpm] using (valid_prepend he hp hv.1).mpr hv
  · rintro ⟨p, A⟩ hp ⟨q, B⟩ hq hEq
    obtain ⟨hp, hA⟩ := mem_sigma.mp (show (⟨p, A⟩ : Σ _ : ℕ, Finset ℕ) ∈
      ((parts e).filter (· ≤ m)).sigma (fun p => good e (m - p)) from hp)
    obtain ⟨hq, hB⟩ := mem_sigma.mp (show (⟨q, B⟩ : Σ _ : ℕ, Finset ℕ) ∈
      ((parts e).filter (· ≤ m)).sigma (fun p => good e (m - p)) from hq)
    obtain ⟨rfl, rfl⟩ := prepend_injective he (mem_filter.mp hp).1 (mem_filter.mp hq).1
      (mem_good.mp hA).1 (mem_good.mp hB).1 hEq
    rfl
  · intro A hA
    obtain ⟨p, hp, hpm, B, hB, hEq⟩ := valid_split he hm (mem_good.mp hA)
    exact ⟨⟨p, B⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hp, hpm⟩, mem_good.mpr hB⟩, hEq.symm⟩

private theorem card_initial (e m : ℕ) (he : 2 ≤ e) (hm : 0 < m) :
    (initial e m).card + (good e (m - 1)).card = (good e m).card := by
  classical
  have hn : (good e m).filter (fun A => 1 ∉ A) = initial e m := by
    ext A
    simp [mem_initial, mem_good]
  have hp : (good e (m - 1)).card = ((good e m).filter (fun A => 1 ∈ A)).card := by
    apply card_nbij (prepend e 1)
    · intro B hB
      have hv := mem_good.mp hB
      have hpart : 1 ∈ parts e := mem_parts_iff.mpr (Or.inl ⟨le_rfl, by omega⟩)
      apply mem_filter.mpr
      refine ⟨mem_good.mpr ?_, mem_prepend.mpr (Or.inr (Or.inr ⟨0, hv.1, by simp⟩))⟩
      simpa only [Nat.add_sub_of_le (show 1 ≤ m by omega)] using
        (valid_prepend he hpart hv.1).mpr hv
    · intro A hA B hB hEq
      have hpart : 1 ∈ parts e := mem_parts_iff.mpr (Or.inl ⟨le_rfl, by omega⟩)
      exact (prepend_injective he hpart hpart (mem_good.mp hA).1 (mem_good.mp hB).1 hEq).2
    · intro A hA
      obtain ⟨hA, h1⟩ := mem_filter.mp (show A ∈ _ from hA)
      obtain ⟨p, hp, _, B, hB, hEq⟩ := valid_split he hm (mem_good.mp hA)
      have h1' := hEq ▸ h1
      obtain ⟨_, _, hmin⟩ := firstGap_spec he hp hB.1
      have := hmin 1 h1' (by decide)
      have hp' := mem_parts_iff.mp hp
      have : p = 1 := by
        unfold firstGap at this
        split at this <;> omega
      subst p
      exact ⟨B, mem_good.mpr hB, hEq.symm⟩
  rw [← hn, hp, add_comm]
  exact card_filter_add_card_filter_not _

private theorem mem_divisors {m : ℕ} {A : Finset ℕ} :
    A ∈ divisors m ↔ (∀ a ∈ A, a ≤ m) ∧ ∃ B, sumset A B = mask m :=
  mem_supports

private theorem sup_eq_max' {A : Finset ℕ} (hA : A.Nonempty) :
    A.sup id = A.max' hA := by
  apply le_antisymm
  · exact Finset.sup_le fun a ha => le_max' A a ha
  · exact le_sup (f := id) (max'_mem _ _)

private theorem sup_mask {m : ℕ} (hm : 2 ≤ m) : (mask m).sup id = m := by
  apply le_antisymm
  · exact Finset.sup_le fun a ha => (mem_mask_iff.mp ha).1
  · exact le_sup (f := id) (mem_mask_iff.mpr ⟨le_rfl, by omega⟩)

private noncomputable def fiber (m l : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (divisors m).filter (fun A => m - A.sup id + 1 = l)

private theorem mem_fiber {m l : ℕ} {A : Finset ℕ} (hm : 2 ≤ m) (hl : 1 ≤ l)
    (hl' : l ≤ m + 1) :
    A ∈ fiber m l ↔
      sumset A (mask (l - 1)) = mask m ∧
      m - (l - 1) ∈ A ∧ ∀ a ∈ A, a ≤ m - (l - 1) := by
  classical
  simp only [fiber, mem_filter, mem_divisors]
  constructor
  · rintro ⟨⟨hbound, B, h⟩, hidx⟩
    have hA : A.Nonempty := ⟨0, (zero_factors h).1⟩
    rw [sup_eq_max' hA] at hidx
    have hmax := hbound _ (max'_mem A hA)
    refine ⟨?_, ?_, ?_⟩
    · rw [show l - 1 = m - A.max' hA by omega]
      exact (canonical_cofactor hm hA).mp ⟨B, h⟩
    · rw [show m - (l - 1) = A.max' hA by omega]
      exact max'_mem _ _
    · rw [show m - (l - 1) = A.max' hA by omega]
      exact le_max' A
  · rintro ⟨h, htop, hbound⟩
    have hA : A.Nonempty := ⟨_, htop⟩
    have hmax : A.max' hA = m - (l - 1) :=
      (hbound _ (max'_mem _ _)).antisymm (le_max' A _ htop)
    refine ⟨⟨fun a ha => (hbound a ha).trans (Nat.sub_le ..), _, h⟩, ?_⟩
    rw [sup_eq_max' hA, hmax]
    omega

private theorem sumset_zero (A : Finset ℕ) : sumset A {0} = A := by
  ext k
  simp [mem_sumset_iff]

private theorem fiber_one {m : ℕ} (hm : 2 ≤ m) : fiber m 1 = {mask m} := by
  have hz : mask 0 = {0} := by decide
  ext A
  rw [mem_fiber hm (by omega) (by omega), mem_singleton]
  simp only [Nat.sub_self, Nat.sub_zero, hz, sumset_zero]
  exact ⟨And.left, fun h => ⟨h, h ▸ (mem_mask_iff.mpr ⟨le_rfl, by omega⟩),
    fun a ha => (mem_mask_iff.mp (h ▸ ha)).1⟩⟩

private theorem fiber_two {m : ℕ} (hm : 2 ≤ m) : fiber m 2 = ∅ := by
  have hz : mask 1 = {0} := by decide
  ext A
  rw [mem_fiber hm (by omega) (by omega)]
  simp only [show (2 : ℕ) - 1 = 1 by decide, hz, sumset_zero, notMem_empty, iff_false]
  rintro ⟨rfl, _, hbound⟩
  have := hbound m (mem_mask_iff.mpr ⟨le_rfl, by omega⟩)
  omega

private theorem fiber_initial {m l : ℕ} (hm : 2 ≤ m) (hl : 3 ≤ l) (hl' : l ≤ m + 1) :
    fiber m l = initial (l - 1) (m + 1 - l) := by
  ext A
  rw [mem_fiber hm (by omega) hl', mem_initial, valid_iff_sumset (by omega)]
  rw [show m + 1 - l + (l - 1) = m by omega, show m + 1 - l = m - (l - 1) by omega]

private theorem divisor_count (n : ℕ) (hn : 3 ≤ n) :
    count n = 1 + ∑ l ∈ Icc 3 n, (initial (l - 1) (n - l)).card := by
  classical
  let m := n - 1
  have hm : 2 ≤ m := by omega
  have hmn : m + 1 = n := by dsimp [m]; omega
  rw [count, if_neg (by omega : ¬ n < 3)]
  change (divisors m).card = _
  have H : (divisors m : Set (Finset ℕ)).MapsTo (fun A => m - A.sup id + 1) (Icc 1 n) := by
    intro A _
    change m - A.sup id + 1 ∈ Icc 1 n
    rw [mem_Icc]
    omega
  have hsum : (divisors m).card = ∑ l ∈ Icc 1 n, (fiber m l).card :=
    card_eq_sum_card_fiberwise H
  have hi : Icc 1 n = insert 1 (insert 2 (Icc 3 n)) := by
    ext a
    simp only [mem_Icc, mem_insert]
    omega
  have h1 : 1 ∉ insert 2 (Icc 3 n) := by simp
  have h2 : 2 ∉ Icc 3 n := by simp
  rw [hsum, hi, sum_insert h1, sum_insert h2, fiber_one hm, fiber_two hm, card_singleton,
    card_empty, zero_add]
  congr 1
  apply sum_congr rfl
  intro l hl
  obtain ⟨ha, hb⟩ := mem_Icc.mp hl
  rw [fiber_initial hm ha (by omega), hmn]

private noncomputable def partSeries (e : ℕ) : S := ∑ p ∈ parts e, X ^ p

private noncomputable def goodSeries (e : ℕ) : S :=
  PowerSeries.mk fun m => ((good e m).card : ℚ)

private noncomputable def initialSeries (e : ℕ) : S :=
  PowerSeries.mk fun m => ((initial e m).card : ℚ)

private theorem good_series_mul (e : ℕ) (he : 2 ≤ e) :
    (1 - partSeries e) * goodSeries e = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, partSeries, sum_mul, map_sum]
  simp only [goodSeries, coeff_X_pow_mul', coeff_mk, ← sum_filter, coeff_one]
  by_cases hm : m = 0
  · subst m
    have h : (parts e).filter (· ≤ 0) = ∅ := by
      ext p
      simp only [mem_filter, mem_parts_iff, notMem_empty, iff_false]
      omega
    rw [h]
    simp [good_zero]
  · have h := congrArg (fun x : ℕ => (x : ℚ)) (card_good e m he (by omega))
    push_cast at h
    simp [hm, h]

-- adapted from `coeff_X_mul_any` in proofs/oeis-a000698.lean
private theorem coeff_X_mul_any (f : S) (n : ℕ) :
    coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul' f 1 n

private theorem initial_series (e : ℕ) (he : 2 ≤ e) :
    initialSeries e = (1 - X) * goodSeries e := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_mul_any]
  simp only [initialSeries, goodSeries, coeff_mk]
  by_cases hm : m = 0
  · subst m
    simp [initial_zero, good_zero]
  · have h := congrArg (fun x : ℕ => (x : ℚ)) (card_initial e m he (by omega))
    push_cast at h
    rw [if_pos (by omega), eq_sub_iff_add_eq]
    exact h

private theorem denominator_factor (e : ℕ) (he : 2 ≤ e) :
    denominator e = (1 - X) * (1 - partSeries e) := by
  have hdis : Disjoint (Icc 1 (e - 1)) ({e + 1, e + 2} : Finset ℕ) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_Icc] at ha
    simp only [mem_insert, mem_singleton] at hb
    omega
  have hne : e + 1 ∉ ({e + 2} : Finset ℕ) := by simp
  have hr : range e = insert 0 (Icc 1 (e - 1)) := by
    ext a
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h0 : 0 ∉ Icc 1 (e - 1) := by simp
  have hg : (1 - X : S) * (∑ p ∈ Icc 1 (e - 1), X ^ p) = X - X ^ e := by
    have h := geom_sum_mul_neg (X : S) e
    rw [hr, sum_insert h0, pow_zero, mul_comm, mul_add, mul_one] at h
    linear_combination h
  rw [partSeries, parts, sum_union hdis, sum_insert hne, sum_singleton,
    sub_add_eq_sub_sub, mul_sub, mul_sub, mul_one, hg, denominator]
  simp only [pow_add]
  ring

private theorem denominator_nonzero (e : ℕ) (he : 2 ≤ e) :
    constantCoeff (denominator e) ≠ 0 := by
  have hX : constantCoeff (X : S) = 0 := constantCoeff_X
  simp [denominator, hX, zero_pow (show e ≠ 0 by omega)]

private theorem initial_series_formula (e : ℕ) (he : 2 ≤ e) :
    initialSeries e = (1 - X)^2 * (denominator e)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (denominator_nonzero e he)).mpr
  rw [initial_series e he, denominator_factor e he]
  calc
    _ = (1 - X)^2 * ((1 - partSeries e) * goodSeries e) := by ring
    _ = (1 - X)^2 := by rw [good_series_mul e he, mul_one]

private theorem geometric_coeff (n : ℕ) : coeff n ((1 - X : S)⁻¹) = 1 := by
  have h : (PowerSeries.mk 1 : S) = (1 - X)⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ
  rw [← h, coeff_mk, Pi.one_apply]

private theorem generating_function :
    PowerSeries.mk (fun n => (count n : ℚ)) = X + X ^ 3 * (1 - X)⁻¹ + contributions := by
  ext n
  simp only [coeff_mk, map_add, coeff_X, coeff_X_pow_mul', geometric_coeff, contributions]
  by_cases hn : 3 ≤ n
  · rw [if_pos hn, if_neg (by omega : n ≠ 1), zero_add, divisor_count n hn]
    push_cast
    congr 1
    apply sum_congr rfl
    intro l hl
    have he : 2 ≤ l - 1 := by have := (mem_Icc.mp hl).1; omega
    rw [← initial_series_formula (l - 1) he, initialSeries, coeff_mk]
  · have hI : Icc 3 n = ∅ := by
      ext l
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [count, if_pos (by omega : n < 3), if_neg hn, hI, sum_empty, add_zero, add_zero]
    split <;> norm_num

end OMA.S_oeis_a188288

theorem OMA.solution : type_of% @OMA.S_oeis_a188288.main :=
  OMA.S_oeis_a188288.generating_function
