import OMAStatements.S_mo_317024

open Finset OMA.S_mo_317024

private def fiber (N m e : ℕ) : Finset (Finset ℕ) :=
  (motifs m).filter (fun s => energy N s = e)

private theorem mem_fiber {N m e : ℕ} {s : Finset ℕ} :
    s ∈ fiber N m e ↔ s ∈ motifs m ∧ energy N s = e :=
  mem_filter

private theorem mem_motifs_iff {m : ℕ} {s : Finset ℕ} :
    s ∈ motifs m ↔ (∀ j ∈ s, 1 ≤ j ∧ j ≤ m) ∧ (∀ j ∈ s, j + 1 ∉ s) := by
  simp only [motifs, mem_filter, mem_powerset, Finset.subset_iff, mem_Icc]

private theorem absent_of_bound {m j : ℕ} {s : Finset ℕ}
    (hs : s ∈ motifs m) (hj : m < j) : j ∉ s :=
  fun h => (not_le_of_gt hj) ((mem_motifs_iff.mp hs).1 j h).2

private theorem insert_mem_motifs {m : ℕ} {s : Finset ℕ} (hs : s ∈ motifs m) :
    insert (m + 2) s ∈ motifs (m + 2) := by
  obtain ⟨hb, hn⟩ := mem_motifs_iff.mp hs
  apply mem_motifs_iff.mpr
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · omega
    · have := hb j hj
      omega
  · intro j hj hj'
    rcases mem_insert.mp hj with hj | hj <;>
      rcases mem_insert.mp hj' with hj' | hj'
    · omega
    · have := hb (j + 1) hj'
      omega
    · have := hb j hj
      omega
    · exact hn j hj hj'

private theorem erase_mem_motifs {m : ℕ} {s : Finset ℕ}
    (hs : s ∈ motifs (m + 2)) (ht : m + 2 ∈ s) : s.erase (m + 2) ∈ motifs m := by
  obtain ⟨hb, hn⟩ := mem_motifs_iff.mp hs
  have hp : m + 1 ∉ s := fun h => hn (m + 1) h ht
  apply mem_motifs_iff.mpr
  constructor
  · intro j hj
    obtain ⟨hne, hjs⟩ := mem_erase.mp hj
    have hjne : j ≠ m + 1 := fun h => hp (h ▸ hjs)
    have := hb j hjs
    omega
  · intro j hj hj'
    exact hn j (mem_of_mem_erase hj) (mem_of_mem_erase hj')

private theorem energy_insert_of_absent (N : ℕ) {j : ℕ} {s : Finset ℕ} (hj : j ∉ s) :
    energy N (insert j s) = j * (N - j) + energy N s :=
  sum_insert hj

private theorem signature_insert_of_absent (N : ℕ) {j : ℕ} {s : Finset ℕ} (hj : j ∉ s) :
    signature N (insert j s) = min j (N - j) ::ₘ signature N s := by
  simp [signature, insert_val_of_notMem hj]

/-- Splitting by the largest entry gives two disjoint families, with an energy shift
in the family containing that entry. -/
private theorem fiber_step (N m e : ℕ) :
    fiber N (m + 2) e = fiber N (m + 1) e ∪
      if (m + 2) * (N - (m + 2)) ≤ e then
        (fiber N m (e - (m + 2) * (N - (m + 2)))).image (insert (m + 2))
      else ∅ := by
  set w := (m + 2) * (N - (m + 2))
  ext s
  rw [mem_union]
  constructor
  · intro hs
    obtain ⟨hm, he⟩ := mem_fiber.mp hs
    by_cases ht : m + 2 ∈ s
    · right
      have hi : insert (m + 2) (s.erase (m + 2)) = s := insert_erase ht
      have he' : w + energy N (s.erase (m + 2)) = e := calc
        _ = energy N (insert (m + 2) (s.erase (m + 2))) :=
          (energy_insert_of_absent N (notMem_erase _ _)).symm
        _ = e := by rwa [hi]
      rw [if_pos (show w ≤ e by omega)]
      exact mem_image.mpr ⟨_, mem_fiber.mpr ⟨erase_mem_motifs hm ht, by omega⟩, hi⟩
    · left
      obtain ⟨hb, hn⟩ := mem_motifs_iff.mp hm
      refine mem_fiber.mpr ⟨mem_motifs_iff.mpr ⟨?_, hn⟩, he⟩
      intro j hj
      have : j ≠ m + 2 := fun h => ht (h ▸ hj)
      have := hb j hj
      omega
  · rintro (hs | hs)
    · obtain ⟨hm, he⟩ := mem_fiber.mp hs
      obtain ⟨hb, hn⟩ := mem_motifs_iff.mp hm
      refine mem_fiber.mpr ⟨mem_motifs_iff.mpr ⟨?_, hn⟩, he⟩
      intro j hj
      have := hb j hj
      omega
    · split at hs
      next hw =>
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
        obtain ⟨hm, he⟩ := mem_fiber.mp ht
        refine mem_fiber.mpr ⟨insert_mem_motifs hm, ?_⟩
        rw [energy_insert_of_absent N (absent_of_bound hm (by omega)), he]
        change w + (e - w) = e
        omega
      next _ => simp at hs

private theorem recurrences (N : ℕ) : ∀ m e : ℕ,
    counts N m e = (fiber N m e).card ∧
      classes N m e = (fiber N m e).image (signature N) := by
  have h₀ (e : ℕ) : energy N (∅ : Finset ℕ) = e ↔ e = 0 := by
    simp [energy, eq_comm]
  have h₁ (e : ℕ) : energy N ({1} : Finset ℕ) = e ↔ e = N - 1 := by
    simp [energy, eq_comm]
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
      intro e
      have hm : motifs 0 = {∅} := by decide
      simp only [counts, classes, fiber, hm, filter_singleton, h₀]
      split_ifs <;> simp [signature]
  | one =>
      intro e
      have hm : motifs 1 = {(∅ : Finset ℕ), {1}} := by decide
      simp only [counts, classes, fiber, hm, filter_insert, filter_singleton, h₀, h₁]
      split_ifs <;> simp [signature]
  | more m ih₀ ih₁ =>
      intro e
      rw [counts, classes, fiber_step N m e]
      set w := (m + 2) * (N - (m + 2))
      by_cases hw : w ≤ e
      · simp only [if_pos hw, (ih₁ e).1, (ih₁ e).2, (ih₀ (e - w)).1, (ih₀ (e - w)).2]
        have ha {s : Finset ℕ} (hs : s ∈ fiber N m (e - w)) : m + 2 ∉ s :=
          absent_of_bound (mem_fiber.mp hs).1 (by omega)
        -- adapted from `eFinset_insert` in proofs/mo-476077.lean
        have hi : Set.InjOn (fun s : Finset ℕ => insert (m + 2) s)
            (↑(fiber N m (e - w)) : Set (Finset ℕ)) := by
          intro s hs t ht h
          simpa only [erase_insert (ha hs), erase_insert (ha ht)] using
            congrArg (fun u : Finset ℕ => u.erase (m + 2)) h
        have hd : Disjoint (fiber N (m + 1) e)
            ((fiber N m (e - w)).image (insert (m + 2))) := by
          rw [disjoint_left]
          intro s hs ht
          obtain ⟨t, _, rfl⟩ := mem_image.mp ht
          exact absent_of_bound (mem_fiber.mp hs).1 (by omega) (mem_insert_self _ _)
        constructor
        · rw [card_union_of_disjoint hd, card_image_of_injOn hi]
        · rw [image_union, image_image, image_image]
          refine congrArg (fun t => (fiber N (m + 1) e).image (signature N) ∪ t)
            (image_congr ?_)
          intro s hs
          exact (signature_insert_of_absent N (ha hs)).symm
      · simp [hw, (ih₁ e).1, (ih₁ e).2]

private theorem energy_bound (N : ℕ) (s : Finset ℕ) (hs : s ∈ motifs (N - 1)) :
    energy N s ≤ N ^ 3 := by
  have hsub : s ⊆ range N := by
    intro j hj
    rw [mem_range]
    obtain ⟨_, hjN⟩ := (mem_motifs_iff.mp hs).1 j hj
    omega
  have hcard : s.card ≤ N := by simpa using card_le_card hsub
  calc
    energy N s ≤ ∑ j ∈ s, N * N := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul (Nat.le_of_lt (mem_range.mp (hsub hj))) (Nat.sub_le _ _)
    _ = s.card * (N * N) := by simp
    _ ≤ N * (N * N) := Nat.mul_le_mul_right _ hcard
    _ = N ^ 3 := by ring

private theorem filter_supported_energies (N : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ e, P e → (fiber N (N - 1) e).Nonempty) :
    (range (N ^ 3 + 1)).filter P = ((motifs (N - 1)).image (energy N)).filter P := by
  ext e
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨_, hp⟩
    obtain ⟨s, hs⟩ := h e hp
    obtain ⟨hm, he⟩ := mem_fiber.mp hs
    exact ⟨⟨s, hm, he⟩, hp⟩
  · rintro ⟨⟨s, hs, rfl⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le (energy_bound N s hs), hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_317024.main := by
  refine ⟨recurrences, energy_bound, ?_, ?_⟩
  · intro N
    change collisionCounts N =
      ((((motifs (N - 1)).image (energy N)).filter
        (fun e => 2 ≤ (fiber N (N - 1) e).card)).card,
       (((motifs (N - 1)).image (energy N)).filter
        (fun e => 2 ≤ ((fiber N (N - 1) e).image (signature N)).card)).card)
    have hc (e : ℕ) := (recurrences N (N - 1) e).1
    have hs (e : ℕ) := (recurrences N (N - 1) e).2
    unfold collisionCounts
    simp only [hc, hs]
    rw [filter_supported_energies, filter_supported_energies]
    · intro e he
      have hle : ((fiber N (N - 1) e).image (signature N)).card ≤ (fiber N (N - 1) e).card :=
        card_image_le
      exact card_pos.mp (by omega)
    · intro e he
      exact card_pos.mp (by omega)
  · intro N x y hx hy
    simp only [min_def]
    split <;> split <;> omega
